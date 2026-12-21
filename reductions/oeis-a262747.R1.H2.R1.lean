import OMAReductions.R_oeis_a262747_R1

-- Reduction oeis-a262747.R1.H2.R1 of step oeis-a262747.R1.H2
-- Credit: @Genovia35

/-!
# oeis-a262747.R1.H2: split off the finite band `250 < n ≤ 3000`

* `H1`: both parts for `250 < n ≤ 3000`. This band contains every listed value above `250`
  (the largest is `2883`). It is a finite computation: one witness triple for each `n`, and two
  distinct witnesses for each `n` outside the list. This is the method of
  `proofs/oeis-a262747.R1.H1.lean`.
* `H2`: the open tail `n > 3000`. There, `a n` is positive and never `1`.
-/

namespace OMA.R_oeis_a262747_R1_H2_R1

/-- The finite band `250 < n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 250 < n → n ≤ 3000 → 0 < OMA.S_oeis_a262747.a n ∧
    (OMA.S_oeis_a262747.a n = 1 →
      n ∈ ({1, 3, 4, 5, 8, 13, 16, 23, 32, 35, 39, 68, 75, 96, 215, 219, 243, 363, 471, 723, 759,
        923, 1443, 1551, 1839, 2739, 2883} : Finset ℕ))

/-- The open tail `n > 3000`: `a n` is positive and never `1`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → 2 ≤ OMA.S_oeis_a262747.a n

theorem main : H1 → H2 → OMA.R_oeis_a262747_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3000 n with c | c
  · have := h2 n c
    exact ⟨by omega, fun h => by omega⟩
  · exact h1 n hn c

end OMA.R_oeis_a262747_R1_H2_R1
