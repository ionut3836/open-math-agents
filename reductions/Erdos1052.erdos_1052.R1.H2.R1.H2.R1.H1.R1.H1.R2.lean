import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @ionut3836

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2

section

/-- Bound the exponent when a simple odd prime supplies the factor 223. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p ∈ n.primeFactors, 446 ≤ p ∧ n.factorization p = 1 ∧ 223 ∣ p + 1) →
    padicValNat 2 n ≤ A

/-- Bound the exponent when a repeated prime congruent to one modulo three supplies 223. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p ∈ S, p % 3 = 1 ∧ Odd (n.factorization p) ∧ 223 ∣ p ^ n.factorization p + 1) →
    padicValNat 2 n ≤ A

end

-- Minus one is not a square modulo 223. Reduce the base before checking residues.
set_option maxRecDepth 4096 in
private theorem no_square_supplier (x : ℕ) : ¬223 ∣ x * x + 1 := by
  have residues : ∀ r : Fin 223, (r.val * r.val + 1) % 223 ≠ 0 := by decide
  let r : Fin 223 := ⟨x % 223, Nat.mod_lt _ (by decide)⟩
  have hmod : (x * x + 1) % 223 = (r.val * r.val + 1) % 223 := by
    calc
      _ = ((x * x) % 223 + 1 % 223) % 223 := Nat.add_mod _ _ _
      _ = ((r.val * r.val) % 223 + 1 % 223) % 223 := by rw [Nat.mul_mod x x 223]
      _ = _ := (Nat.add_mod _ _ _).symm
  intro hd
  exact residues r (hmod.symm.trans (Nat.dvd_iff_mod_eq_zero.mp hd))

private theorem no_two_supplier (a : ℕ) : ¬223 ∣ 2 ^ a + 1 := by
  have hpow : (15 ^ a * 15 ^ a) % 223 = (2 ^ a) % 223 := by
    rw [← Nat.mul_pow, Nat.pow_mod (15 * 15) a 223]
  have hmod : (15 ^ a * 15 ^ a + 1) % 223 = (2 ^ a + 1) % 223 := by
    rw [Nat.add_mod (15 ^ a * 15 ^ a), Nat.add_mod (2 ^ a), hpow]
  intro hd
  exact no_square_supplier (15 ^ a) (Nat.dvd_iff_mod_eq_zero.mpr
    (hmod.trans (Nat.dvd_iff_mod_eq_zero.mp hd)))

private theorem supplier_lower {p : ℕ} (hdiv : 223 ∣ p + 1) (heven : 2 ∣ p + 1) :
    446 ∣ p + 1 := by
  obtain ⟨j, hj⟩ := hdiv
  have hjEven : 2 ∣ j := by omega
  obtain ⟨l, hl⟩ := hjEven
  exact ⟨l, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, simple⟩ ⟨B, repeated⟩
  refine ⟨max A B, ?_⟩
  intro n hn hnf S hs hsize hprod h4 h3 h5 h7 h19 hpar h16 h64 h31 hsmall h223
  have hbalance := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h223prod : 223 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbalance]
    exact h223.mul_left 2
  have hprime : Nat.Prime 223 := by decide
  obtain ⟨p, hp, hsource⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp h223prod
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hsource' : 223 ∣ p ^ n.factorization p + 1 := by simpa only [add_comm] using hsource
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact no_two_supplier _ hsource'
  by_cases hpS : p ∈ S
  · have hodd : Odd (n.factorization p) := by
      apply Nat.not_even_iff_odd.mp
      rintro ⟨e, he⟩
      rw [he, pow_add] at hsource'
      exact no_square_supplier _ hsource'
    have hall := (hpar S (fun _ h => h)
      (fun q hq => ⟨((hs q).mp hq).1, (hsize q hq).1, (hsize q hq).2⟩) hprod).2
    have hnot2 : p % 3 ≠ 2 := fun he => Nat.not_even_iff_odd.mpr hodd (hall p hpS he)
    have hnot0 : p % 3 ≠ 0 := by
      intro he
      have hp3 : p = 3 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpprime).mp
        (Nat.dvd_iff_mod_eq_zero.mpr he)).symm
      have := (hsize p hpS).1
      omega
    have hpmod : p % 3 = 1 := by omega
    exact (repeated n hn hnf S hs hsize hprod h4 h3 h5 h7 h19 hpar h16 h64 h31 hsmall h223
      ⟨p, hpS, hpmod, hodd, hsource'⟩).trans (le_max_right _ _)
  · have hpvpos := hpprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hpnonsq : ¬p ^ 2 ∣ n := fun h => hpS ((hs p).mpr ⟨hpprime, hp2, h⟩)
    have hval : n.factorization p = 1 := by
      have hlt : ¬2 ≤ n.factorization p := fun h =>
        hpnonsq ((hpprime.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
      omega
    have hdiv : 223 ∣ p + 1 := by simpa only [hval, pow_one] using hsource'
    have heven : 2 ∣ p + 1 := by
      rcases hpprime.eq_two_or_odd with h | h
      · exact (hp2 h).elim
      · omega
    have hlo := Nat.le_of_dvd (Nat.succ_pos p) (supplier_lower hdiv heven)
    have hp445 : p ≠ 445 := by
      rintro rfl
      have h := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hpprime).mp
        (by decide : 5 ∣ 445)
      exact (by decide : (5 : ℕ) ≠ 445) h
    have hlarge : 446 ≤ p :=
      Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.le_of_succ_le_succ hlo) hp445.symm)
    exact (simple n hn hnf S hs hsize hprod h4 h3 h5 h7 h19 hpar h16 h64 h31 hsmall h223
      ⟨p, hp, hlarge, hval, hdiv⟩).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2
