import OMAReductions.R_oeis_a240945_R1_H1_R1

-- Reduction oeis-a240945.R1.H1.R1.H1.R1 of step oeis-a240945.R1.H1.R1.H1
-- Credit: @Genovia35

/-!
Head and tail of the step: `9 ^ k` has a digit `0` for `k > 34` in the surviving classes.

* `H1`: every `9 ^ k` with `34 < k ≤ 5000` has a digit `0`, with no side condition. Finite: one
  explicit zero position per exponent.
* `H2`: the step itself for `k > 5000`.
-/

namespace OMA.R_oeis_a240945_R1_H1_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 34 < k → k ≤ 5000 → 0 ∈ Nat.digits 10 (9 ^ k)

def H2 : Prop := ∀ k : ℕ, 5000 < k → k % 500 ∈ ([4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 42, 43, 45, 47, 48, 49, 53, 54, 56, 58, 59, 62, 63, 64, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 92, 93, 94, 95, 97, 98, 99, 103, 106, 107, 109, 113, 114, 116, 117, 118, 122, 123, 124, 125, 126, 127] : List ℕ) →
    k % 500000000 < 250000000 →
    (∀ i : ℕ, i < 10 → (9 ^ (k % 500000000) % 10 ^ 10) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (9 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a240945_R1_H1_R1.H1 := by
  intro h1 h2 k hk hm hb hn
  by_cases h : k ≤ 5000
  · exact h1 k hk h
  · exact h2 k (by omega) hm hb hn

end OMA.R_oeis_a240945_R1_H1_R1_H1_R1
