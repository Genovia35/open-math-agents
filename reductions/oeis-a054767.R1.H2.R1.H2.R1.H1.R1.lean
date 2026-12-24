import OMAReductions.R_oeis_a054767_R1_H2_R1_H2_R1

-- Reduction oeis-a054767.R1.H2.R1.H2.R1.H1.R1 of step oeis-a054767.R1.H2.R1.H2.R1.H1
-- Credit: @Genovia35

namespace OMA.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1

open Polynomial

/-- The finite polynomial quotient test at `p = 5`, where `(5^5 - 1) / (5 - 1) = 781 = 11 * 71`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ 781 →
    ¬ (X ^ 5 - X - 1 : (ZMod 5)[X]) ∣ X ^ (781 / q) - 1

/-- Remaining primes `p ≥ 7`, `p ≠ 181`, with nontrivial exponent `p ≤ ((p^p - 1) / (p - 1)) / q`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p ≠ 181 → ∀ q : ℕ, q.Prime → q ∣ (p ^ p - 1) / (p - 1) →
    p ≤ ((p ^ p - 1) / (p - 1)) / q →
    ¬ (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ (((p ^ p - 1) / (p - 1)) / q) - 1

private lemma not_dvd_of_lt {p m : ℕ} (hp : p.Prime) (hm0 : 1 ≤ m) (hmp : m < p) :
    ¬ (X ^ p - X - 1 : (ZMod p)[X]) ∣ X ^ m - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hne : (X ^ m - 1 : (ZMod p)[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ZMod p)) h0
    simp [zero_pow (by omega : m ≠ 0)] at hev
  have hdeg_rhs : (X ^ m - 1 : (ZMod p)[X]).natDegree ≤ m := by
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp
  have hdeg_lhs : (X ^ p - X - 1 : (ZMod p)[X]).natDegree = p := by
    rw [sub_sub]
    have hlt : (X + 1 : (ZMod p)[X]).natDegree < (X ^ p : (ZMod p)[X]).natDegree := by
      have h1 : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        simp
      have hp2 : 2 ≤ p := hp.two_le
      simp only [natDegree_X_pow]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hle := Polynomial.natDegree_le_of_dvd hdvd hne
  omega

private lemma quot_pos {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ (p ^ p - 1) / (p - 1)) :
    1 ≤ ((p ^ p - 1) / (p - 1)) / q := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpow : p ≤ p ^ p := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hN : 1 ≤ (p ^ p - 1) / (p - 1) := Nat.div_pos (by omega) (by omega)
  have hqle : q ≤ (p ^ p - 1) / (p - 1) := Nat.le_of_dvd (by omega) hd
  exact Nat.div_pos hqle hq.pos

theorem main : H1 → H2 → OMA.R_oeis_a054767_R1_H2_R1_H2_R1.H1 := by
  intro h5 hRest p hp hp181 q hq hd
  by_cases hlt : ((p ^ p - 1) / (p - 1)) / q < p
  · exact not_dvd_of_lt hp (quot_pos hp hq hd) hlt
  · have hge : p ≤ ((p ^ p - 1) / (p - 1)) / q := Nat.le_of_not_lt hlt
    by_cases hp7 : 7 ≤ p
    · exact hRest p hp hp7 hp181 q hq hd hge
    · have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
        have hlt7 : p < 7 := by omega
        interval_cases p <;> norm_num at hp <;> simp
      rcases hp_cases with rfl | rfl | rfl
      · have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (by simpa using hd)
        subst hq3
        norm_num at hge
      · have hq13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (by simpa using hd)
        subst hq13
        norm_num at hge
      · exact h5 q hq (by simpa using hd)

end OMA.R_oeis_a054767_R1_H2_R1_H2_R1_H1_R1
