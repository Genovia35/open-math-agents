import OMAReductions.R_OeisA212496_conjecture_1_R1

-- Reduction OeisA212496.conjecture_1.R1.H2.R1 of step OeisA212496.conjecture_1.R1.H2
-- Credit: @Genovia35

/-!
# OeisA212496.conjecture_1.R1.H2: split off the finite band `80 < n ≤ 1000`

* `H1`: `0 < a n` for `80 < n ≤ 1000`. This is a finite computation of partial sums of
  `(-1)^(k - Ω k)`.
* `H2`: the open tail `n > 1000`. Here `a n = -L(n) - 2 L(⌊n/2⌋)`, with `L` Liouville's summatory
  function. A search finds `a n ≥ 36` for `1000 < n ≤ 10^5`.
-/

namespace OMA.R_OeisA212496_conjecture_1_R1_H2_R1

/-- The finite band `80 < n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 80 < n → n ≤ 1000 → 0 < OeisA212496.a n

/-- The open tail `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 0 < OeisA212496.a n

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_1_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1000 n with c | c
  · exact h2 n c
  · exact h1 n hn c

end OMA.R_OeisA212496_conjecture_1_R1_H2_R1
