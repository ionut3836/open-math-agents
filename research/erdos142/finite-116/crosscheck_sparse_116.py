"""Exact census of largest 5-AP-free sets in [1,116] having a 3-point residue class mod 5.

Requires Python 3.10+ and NumPy. The two independent choices of the sparse
residue are 0 and 3. Reflection x -> 117-x gives the counts for 2 and 4.
"""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import comb
from time import monotonic

import numpy as np


def row_masks(n, target):
    full = (1 << n) - 1
    masks = []
    for holes in combinations(range(n), n-target):
        mask = full ^ sum(1 << x for x in holes)
        if all(not (mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d)) & (mask >> (4*d)))
               for d in range(1, (n-1)//4+1)):
            masks.append(mask)
    return masks


def fifth_row_index(short):
    # For any forbidden set, index all maximal 23-row masks avoiding it.
    # A maximal row has seven holes, so each contributes to exactly 128 lists.
    choices = {}
    for i, mask in enumerate(short):
        holes = ((1 << 23)-1) ^ mask
        subset = holes
        while True:
            choices.setdefault(subset, []).append(i)
            if not subset:
                break
            subset = (subset-1) & holes
    lengths = np.zeros(1 << 23, dtype=np.uint16)
    offsets = np.zeros(1 << 23, dtype=np.uint32)
    flat = []
    for key, members in choices.items():
        lengths[key] = len(members)
        offsets[key] = len(flat)
        flat.extend(members)
    assert len(flat) == 128*len(short)
    return lengths, offsets, np.array(flat, dtype=np.uint16)


def crossing_edges(sparse):
    dense = [1] + [r for r in (0, 2, 3, 4) if r != sparse]
    edges = []
    for d in range(1, 29):
        if d % 5 == 0:
            continue
        for a in range(1, 117 - 4*d):
            ap = [a + i*d for i in range(5)]
            by_residue = {x % 5: (x - 1)//5 for x in ap}
            low = by_residue[sparse]
            i, j, k, m = [by_residue[r] for r in dense]
            edges.append((low, 1 << i, 1 << j, 1 << k, m))
    return edges


def census(sparse, long_rows, short_rows, index, verbose=False):
    """For each four-row choice, count how many points of the last row are compatible."""
    start_time = monotonic()
    row = np.asarray(short_rows, dtype=np.uint32)
    how_many, start, indices = index
    nr = len(row)
    edges = crossing_edges(sparse)
    histogram = Counter()
    solutions = []
    dense_residues = [1] + [r for r in (0, 2, 3, 4) if r != sparse]
    low_points = [x for x in range(1, 117) if x % 5 == sparse]
    for first_number, first in enumerate(long_rows, 1):
        block = np.zeros((23, 23, nr), dtype=np.uint32)
        for low, a, b, c, last_pos in edges:
            if first & a:
                block[low, last_pos] |= np.where((row & c) != 0, np.uint32(b), np.uint32(0))
        for begin in range(0, nr, 40):
            other = row[begin:begin+40]
            # A tuple has a unique second, third and fourth row. Counts fit in a byte.
            eligible = np.zeros(len(other) * nr * nr, dtype=np.uint8)
            for low in range(23):
                forbidden = np.zeros((len(other), nr), dtype=np.uint32)
                for pos, blockers in enumerate(block[low]):
                    forbidden |= ((other[:, None] & blockers[None, :]) != 0).astype(np.uint32) << pos
                keys = forbidden.ravel()
                counts = how_many[keys]
                pairs = np.flatnonzero(counts)
                if not len(pairs):
                    continue
                # Expand only the fourth-row choices that avoid every forbidden position.
                repeats = counts[pairs].astype(np.int64)
                before = repeats.cumsum() - repeats
                offsets = start[keys[pairs]].astype(np.int64) - before
                packed = np.repeat(offsets, repeats) + np.arange(int(before[-1] + repeats[-1]))
                tuples = np.repeat(pairs, repeats) * nr + indices[packed]
                eligible[tuples] += 1
            qualifying = eligible[eligible >= 3]
            if len(qualifying):
                hist = np.bincount(qualifying)
                histogram.update({i: int(n) for i, n in enumerate(hist) if n})
                for flat in np.flatnonzero(eligible >= 3):
                    bc, di = divmod(int(flat), nr)
                    bi, ci = divmod(bc, nr)
                    four = [first, short_rows[begin+bi], short_rows[ci], short_rows[di]]
                    high = sum(1 << x for x in range(1,117) if x % 5 in dense_residues and
                               (four[dense_residues.index(x % 5)] >> ((x-1)//5)) & 1)
                    valid_lows = []
                    for x in low_points:
                        mask = high | (1 << x)
                        if all(not (mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d)) & (mask >> (4*d)))
                               for d in range(1, 29)):
                            valid_lows.append(x)
                    assert len(valid_lows) == eligible[flat]
                    for triple in combinations(valid_lows, 3):
                        solutions.append(high | sum(1 << x for x in triple))
        if verbose and (first_number%10==0 or first_number==1):
            print(f'residue {sparse}, {first_number}/{len(long_rows)} long rows, '
                  f'{monotonic()-start_time:.1f}s, counts {dict(histogram)}',flush=True)
    return dict(sorted(histogram.items())), solutions


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--residue', type=int, choices=(0, 2, 3, 4), action='append',
                        help='Enumerate this short residue. The default is 0 and 3.')
    parser.add_argument('--verbose', action='store_true')
    args = parser.parse_args()
    assert not row_masks(23, 17) and not row_masks(24, 18)
    short = row_masks(23, 16)
    long = row_masks(24, 17)
    assert (len(short), len(long)) == (619, 40)
    index = fifth_row_index(short)
    found = []
    for sparse in args.residue or [0, 3]:
        hist, solutions = census(sparse, long, short, index, args.verbose)
        found.extend(solutions)
        if args.residue is None:
            found.extend(sum(1 << (117-x) for x in range(1, 117) if (mask >> x) & 1) for mask in solutions)
        print(json.dumps({'sparse_residue': sparse, 'compatible_positions': hist,
                          'sets_with_three': sum(comb(h, 3)*n for h, n in hist.items())}), flush=True)
    assert len(found) == len(set(found))
    from hashlib import sha256
    payload = ''.join(f'{m:x}\n' for m in sorted(found))
    print(sha256(payload.encode()).hexdigest())
    print(payload,end='')
