"""Count 68-subsets of [1,116] with no five-term arithmetic progression
and with exactly three points in some residue class modulo five.

Run with Python 3.10 or later. Pass --list to print the sorted bit masks in
hexadecimal. Bit i represents integer i. The search uses only the standard
library and derives the necessary small-interval bounds from scratch.

The residue classes in [1,116] have lengths 24,23,23,23,23. Each class is a
copy of an ordinary interval. Exhausting one row gives maxima 17 for length
24 and 16 for length 23. A 68-set with a three-point class therefore uses
one long row of size 17 and three other short rows of size 16. The remaining
short row has size three. This row is unique. A class of size at most two
would give at most 67 in total.

A progression whose step is a multiple of five lies in one row. Every other
five-term progression uses one point from each row. For each choice of four
saturated rows, count the compatible points in the fifth. Any three of
these can be taken together. The computation checks that no choice allows
four. Reflection x -> 117-x exchanges residues 0 and 2, and 3 and 4.

The counts for sparse residues 0, 1, 2, 3, 4 are 4, 0, 4, 14, 14. The
36 sets form 18 reflection pairs. The known global maximum at 116 is 68,
by the 68-point construction and Cariboni's bound at 115. MacChan1203's
published witness is the unique one with multiples of five 100,105,115.

Cariboni's table is at https://oeis.org/A003004/b003004.txt .
The earlier witness is at https://github.com/MacChan1203/open-math-agents/blob/90e81c96fdb8fabf0a42d25edca3383c9ceac410/research/erdos142/Erdos142Finite.lean .
"""

from itertools import combinations
from operator import or_
from functools import reduce
from hashlib import sha256
import sys


def progressions(points):
    pool = set(points)
    result = []
    for a, b in combinations(sorted(pool), 2):
        step = b - a
        group = (a, b, b + step, b + 2 * step, b + 3 * step)
        if all(point in pool for point in group):
            result.append(group)
    return result


def free_sets(row, target):
    """Enumerate locally admissible sets of a prescribed size in increasing order."""
    endings = {x: [] for x in row}
    for group in progressions(row):
        endings[group[-1]].append(group[:-1])
    selected = set()

    def visit(index):
        if len(selected) == target:
            yield frozenset(selected)
            return
        if len(selected) + len(row) - index < target:
            return
        point = row[index]
        if not any(all(x in selected for x in earlier) for earlier in endings[point]):
            selected.add(point)
            yield from visit(index + 1)
            selected.remove(point)
        yield from visit(index + 1)

    return list(visit(0))


def get_domains(rows):
    result = []
    for row in rows:
        lower = 17 if len(row) == 24 else 16
        assert not free_sets(row, lower + 1)
        choices = free_sets(row, lower)
        assert len(choices) == (40 if len(row) == 24 else 619)
        result.append(choices)
    return result


def pair_conflicts(c_points, d_points, c_sets, d_sets):
    """Bit (i,j) represents one pair of choices for rows C and D."""
    byte_width = (len(d_sets) + 7) // 8
    zeros = bytes(byte_width)
    valid = ((1 << len(d_sets)) - 1).to_bytes(byte_width, 'little')
    universe = int.from_bytes(valid * len(c_sets), 'little')
    d_bits = {}
    for x in d_points:
        bits = sum(1 << j for j, selected in enumerate(d_sets) if x in selected)
        d_bits[x] = bits.to_bytes(byte_width, 'little')
    blocked = {}
    for c in c_points:
        for d in d_points:
            block = d_bits[d]
            blocked[c, d] = int.from_bytes(b''.join(block if c in s else zeros for s in c_sets), 'little')
    return universe, blocked


def small_unions(items):
    """All unions of a short ordered list of bitsets."""
    merged = [0]
    for item in items:
        merged += [prior | item for prior in merged]
    return merged


def count_residue(sparse):
    points = range(1, 117)
    low = [x for x in points if x % 5 == sparse]
    # A is the unique long row. The other three are given a different order
    # from the array-based cross-check of this census.
    residues = [1] + [r for r in (4, 2, 0, 3) if r != sparse]
    rows = [[x for x in points if x % 5 == r] for r in residues]
    a_sets, b_sets, c_sets, d_sets = get_domains(rows)
    universe, c_d = pair_conflicts(rows[2], rows[3], c_sets, d_sets)
    b_index = {b: j for j, b in enumerate(rows[1])}

    # Five-bit blocks precompute ORs for the 619 possible choices of B.
    shifts = list(range(0, len(rows[1]), 5))
    masks_b = [sum(1 << b_index[x] for x in selected) for selected in b_sets]
    chunks = [tuple((mask >> shift) & 31 for shift in shifts) for mask in masks_b]
    rules = {x: [] for x in low}
    all_progressions = progressions(points)
    assert len(all_progressions) == 1624
    for ap in all_progressions:
        if ap[0] % 5 == ap[1] % 5:
            continue
        by_residue = {x % 5: x for x in ap}
        a, b, c, d = (by_residue[r] for r in residues)
        rules[by_residue[sparse]].append((a, b_index[b], c_d[c, d]))

    total_three = total_four = first_triple = 0
    solutions = []
    for selected_a in a_sets:
        # These bitsets record which (C,D) work with at least j low points.
        at_least = [[0] * len(b_sets) for _ in range(4)]
        initial_three = [universe] * len(b_sets)
        for index, point in enumerate(low):
            failures = [0] * len(rows[1])
            for a, j, forbidden_pairs in rules[point]:
                if a in selected_a:
                    failures[j] |= forbidden_pairs
            tables = [small_unions(failures[offset:offset+5]) for offset in shifts]
            for b, key in enumerate(chunks):
                forbidden = reduce(or_, (table[k] for table, k in zip(tables, key)), 0)
                good = universe & ~forbidden
                for j in (3, 2, 1):
                    at_least[j][b] |= at_least[j-1][b] & good
                at_least[0][b] |= good
                if index < 3:
                    initial_three[b] &= good
        total_three += sum(x.bit_count() for x in at_least[2])
        total_four += sum(x.bit_count() for x in at_least[3])
        first_triple += sum(x.bit_count() for x in initial_three)
        for b, bits in enumerate(at_least[2]):
            while bits:
                chosen = bits & -bits
                pair_width = ((len(d_sets) + 7) // 8) * 8
                c, d = divmod(chosen.bit_length() - 1, pair_width)
                dense = selected_a | b_sets[b] | c_sets[c] | d_sets[d]
                possible = [x for x in low if not any(
                    all(z in dense or z == x for z in ap) for ap in all_progressions)]
                assert len(possible) == 3
                final = dense | set(possible)
                assert len(final) == 68 and not any(all(z in final for z in ap) for ap in all_progressions)
                solutions.append(final)
                bits ^= chosen

    # When no four low positions can be added, every qualifying dense tuple
    # specifies exactly one three-element choice and hence one 68-point set.
    if total_four:
        raise AssertionError(f'{total_four} dense tuples permit at least four low points')
    assert len(solutions) == total_three
    return solutions, first_triple


if __name__ == '__main__':
    found = []
    for r in (0, 3):
        solutions, first = count_residue(r)
        print(f'Residue {r}: {len(solutions)} sets. With the first three row positions: {first}.', flush=True)
        found.extend(solutions)
        found.extend(frozenset(117 - x for x in s) for s in solutions)
    assert len(found) == len(set(found))
    masks = sorted(sum(1 << x for x in s) for s in found)
    payload = ''.join(f'{m:x}\n' for m in masks)
    print(f'Total with reflections: {len(found)}. SHA-256 of the sorted hexadecimal masks: {sha256(payload.encode()).hexdigest()}')
    if '--list' in sys.argv:
        print(payload, end='')
