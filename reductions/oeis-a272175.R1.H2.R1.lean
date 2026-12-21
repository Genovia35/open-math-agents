import OMAReductions.R_oeis_a272175_R1

-- Reduction oeis-a272175.R1.H2.R1 of step oeis-a272175.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a272175_R1_H2_R1

open OMA.S_oeis_a272175

/-- Finite range: the statement for `200 < n` and `n ≤ 400`, checkable by explicit witness certificates
as in `proofs/oeis-a272175.R1.H1.lean`. -/
def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 400 → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n

/-- Remaining open tail: the statement for every `n > 400`. -/
def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n

theorem main : H1 → H2 → OMA.R_oeis_a272175_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a272175_R1_H2_R1
