import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Tactic.NormNum

/-!
# Extremal five-term-progression-free sets in [1,116]

`lower_at_116` checks the construction directly. `exact_at_116` takes the
published upper bound at 115 as its single mathematical input. Fausto A. C.
Cariboni's table gives r₅(115) = 67 (https://oeis.org/A003004/b003004.txt).
MacChan1203 previously certified a 68-point witness at 116 in `Erdos142Finite.lean`
at commit 90e81c96fdb8fabf0a42d25edca3383c9ceac410 of their open-math-agents fork.

`certified_count` and `certified_properties` check 36 distinct sets of size
68 with a three-point residue class modulo five. The accompanying Python
census exhausts this family. The proof uses the extremal function from
formal-conjectures commit 9097e2f90e66 with Lean 4.33.1.
-/

namespace FiveFree116
open Finset
open Set.IsAPOfLengthFree (maxCard)

/-- Bit `i` records whether the positive integer `i` belongs to the set. -/
def mask : ℕ := 0x1dcf0bde67a5ee33c2f598487b63de

def points (m : ℕ) : Finset ℕ := (Icc 1 116).filter (fun i => m.testBit i)

def witness : Finset ℕ := points mask

theorem witness_card : witness.card = 68 := by decide +kernel

private abbrev finiteCheck (m : ℕ) : Prop := ∀ a : Fin 117, ∀ d : Fin 29, 0 < d.val →
    ¬ (m.testBit a.val = true ∧ m.testBit (a.val + d.val) = true ∧
       m.testBit (a.val + 2*d.val) = true ∧ m.testBit (a.val + 3*d.val) = true ∧
       m.testBit (a.val + 4*d.val) = true)

private theorem free_of_finiteCheck (m : ℕ) (verified : finiteCheck m) :
    ((points m : Finset ℕ) : Set ℕ).IsAPOfLengthFree 5 := by
  rintro t ht ⟨a, d, hcard, hform⟩
  by_cases hd : d = 0
  · subst d
    have ht1 : t = {a} := by
      rw [hform]
      ext y
      constructor
      · rintro ⟨j, hj, rfl⟩
        simp
      · intro hy
        obtain rfl := Set.mem_singleton_iff.mp hy
        exact ⟨0, by norm_num, by simp⟩
    rw [ht1] at hcard
    norm_num at hcard
  · have mem (j : ℕ) (hj : j < 5) : a + j*d ∈ points m := by
      apply ht
      rw [hform]
      exact ⟨j, by exact_mod_cast hj, by simp⟩
    have hstart : 1 ≤ a := by simpa using (mem_Icc.mp (mem_filter.mp (mem 0 (by decide))).1).1
    have hbound := (mem_Icc.mp (mem_filter.mp (mem 4 (by decide))).1).2
    have bit (j : ℕ) (hj : j < 5) : m.testBit (a + j*d) = true :=
      (mem_filter.mp (mem j hj)).2
    have invalid := verified ⟨a, by omega⟩ ⟨d, by omega⟩ (by simpa using Nat.pos_of_ne_zero hd)
    exact False.elim (invalid ⟨by simpa using bit 0 (by decide), by simpa using bit 1 (by decide),
      bit 2 (by decide), bit 3 (by decide), bit 4 (by decide)⟩)

theorem witness_free : (witness : Set ℕ).IsAPOfLengthFree 5 :=
  free_of_finiteCheck mask (by decide +kernel)

private theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ maxCard k N := by
  apply le_csSup (s := {card T | (T : Finset ℕ) (_ : T ⊆ Icc 1 N) (_ : (T : Set ℕ).IsAPOfLengthFree k)})
  · refine ⟨(Icc 1 N).card, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    exact card_le_card hT
  · exact ⟨S, hS, hfree, rfl⟩

theorem lower_at_116 : 68 ≤ maxCard 5 116 :=
  witness_card ▸ card_le_r (filter_subset _ _) witness_free

/-- Deleting the final point costs at most one element from a progression-free set. -/
theorem upper_at_successor (k N : ℕ) : maxCard k (N+1) ≤ maxCard k N + 1 := by
  apply csSup_le'
  rintro _ ⟨S, hS, free, rfl⟩
  have sub : S.erase (N+1) ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hne, hm⟩ := mem_erase.mp hx
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hS hm)
    exact mem_Icc.mpr ⟨hlo, by omega⟩
  have free' : ((S.erase (N+1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k :=
    fun t h ht => free t (fun x hx => (mem_erase.mp (h hx)).2) ht
  have cap := card_le_r sub free'
  by_cases hx : N+1 ∈ S
  · have h := card_erase_add_one hx
    omega
  · rw [erase_eq_of_notMem hx] at cap
    omega

/-- Exact value using the tabulated bound at 115. -/
theorem exact_at_116 (table115 : maxCard 5 115 ≤ 67) : maxCard 5 116 = 68 := by
  have upper := upper_at_successor 5 115
  change maxCard 5 116 ≤ maxCard 5 115 + 1 at upper
  exact Nat.le_antisymm (by omega) lower_at_116

/-- Independently enumerated extremal sets with a three-point residue class. -/
def exampleMasks : List ℕ := [
  0x1af78bc0873de1725ef0b9ef785cf6, 0x1b5cf3ada67bd6113def6802747bde,
  0x1b5cf3adae79d6533deb4802747bde, 0x1bce87bde743de93a1ef3840747bde,
  0x1bce87bde743de93a1ef3840f07bde, 0x1bce87bde743de93a1ef3840f45bde,
  0x1bce87bde743de93a1ef3840f47ade, 0x1bce87bde743de93a1ef3840f47bd6,
  0x1ccf4bde67a5ee33c2f598487b63de, 0x1cef43de67a5ee33c2f598487b63de,
  0x1d6e69de3734ef5b9a77a4013a3dee, 0x1dcf0bde67a5ee33c2f598487b63de,
  0x1dcf4bce67a5ee33c2f598487b63de, 0x1def03de67a5ee33c2f598487b63de,
  0x1def1720097b9676bdcb3b1ee59dae, 0x1def43ce67a5ee33c2f598487b63de,
  0x1e77a1ef3bd0f611ea7b4e403c7bde, 0x1e77a1ef3bd0f791e87b0e403c7bde,
  0x1e77a5cf3bd2e611ea7b4e403c7bde, 0x1eb7bc10c6e6bdc25b1ef19c8f7ade,
  0x1ed78bc0873de1725ef0b9ef785cf6, 0x1ed7bc4e63de3690ef59d8c20f7b5e,
  0x1ef1b784866bd0f31de9799cf0bdee, 0x1ef1b784866bd0f31de9799cf4bcee,
  0x1ef1b784866bd0f31de9799ef03dee, 0x1ef1b784866bd0f31de9799ef0bdce,
  0x1ef1b784866bd0f31de9799ef43cee, 0x1ef1b784866bd0f31de9799ef4bcce,
  0x1ef68bc0873de1725ef0b9ef785cf6, 0x1ef783c0873de1725ef0b9ef785cf6,
  0x1ef78b80873de1725ef0b9ef785cf6, 0x1ef78b9004b5ef329ae79d6d73ceb6,
  0x1ef78b9005bdef221af7996d73ceb6, 0x1ef78f009c3785e27bc2f73de17b9e,
  0x1ef78f009cb795e219d2f73ce97b9e, 0x1ef78f009cb795e21bc2f73de17b9e]

def certifiedSets : Finset (Finset ℕ) := (exampleMasks.map points).toFinset

private def encode (S : Finset ℕ) : ℕ := S.sum (fun x => 2 ^ x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 15000000 in
/-- Count different point sets, including reflections. -/
theorem certified_count : certifiedSets.card = 36 := by
  have decoded : (exampleMasks.map points).map encode = exampleMasks := by decide +kernel
  have distinct : ((exampleMasks.map points).map encode).Nodup := by rw [decoded]; decide +kernel
  rw [certifiedSets, List.toFinset_card_of_nodup (List.Nodup.of_map encode distinct), List.length_map]
  rfl

private abbrev threeInOneClass (S : Finset ℕ) : Prop :=
  ∃ r : Fin 5, (S.filter (fun x => x % 5 = r.val)).card = 3

-- A fixed difference is tested at every starting point in one bitwise operation.
private abbrev clearDifferences (m : ℕ) : Prop := ∀ d : Fin 29, 0 < d.val →
  (m &&& (m >>> d.val) &&& (m >>> (2*d.val)) &&& (m >>> (3*d.val)) &&& (m >>> (4*d.val))) = 0

private theorem checked_of_clear {m : ℕ} (clear : clearDifferences m) : finiteCheck m := by
  rintro a d hd ⟨h0, h1, h2, h3, h4⟩
  have h := congrArg (fun t : ℕ => t.testBit a.val) (clear d hd)
  simp [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm _ a.val, h0, h1, h2, h3, h4] at h

private def checkExample (m : ℕ) : Bool :=
  decide ((points m).card = 68 ∧ threeInOneClass (points m) ∧ clearDifferences m)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private theorem verifiedExamples : exampleMasks.all checkExample = true := by decide +kernel

/-- Every one of the 36 sets has size 68 and contains no five-term arithmetic progression. -/
theorem certified_properties {S : Finset ℕ} (hs : S ∈ certifiedSets) :
    S ⊆ Icc 1 116 ∧ S.card = 68 ∧ (S : Set ℕ).IsAPOfLengthFree 5 ∧
    ∃ r : Fin 5, (S.filter (fun x => x % 5 = r.val)).card = 3 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  have valid : (points m).card = 68 ∧ threeInOneClass (points m) ∧ clearDifferences m :=
    of_decide_eq_true ((List.all_eq_true.mp verifiedExamples) m hm)
  exact ⟨filter_subset _ _, valid.1, free_of_finiteCheck m (checked_of_clear valid.2.2), valid.2.1⟩

end FiveFree116
