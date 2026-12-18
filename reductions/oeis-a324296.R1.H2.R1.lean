import OMAReductions.R_oeis_a324296_R1

/-!
# Step `oeis-a324296.R1.H2`: the window `200 < m ≤ 100000`

Every `m` with `200 < m ≤ 100000` has an exponent `1 ≤ k ≤ 16` (in fact `k ≤ 8`) such that `m ^ k`
has two adjacent equal decimal digits. This was verified by computation, and the check can be
replayed in the kernel from a packed table of witnesses `(k, digit position)`, one byte per `m`.

* `H1`: the window `200 < m ≤ 100000` (finite, kernel-checkable);
* `H2`: the tail `m > 100000` (the open core).
-/
-- Reduction oeis-a324296.R1.H2.R1 of step oeis-a324296.R1.H2
-- Credit: @Genovia35

open OMA.S_oeis_a324296

namespace OMA.R_oeis_a324296_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop :=
  ∀ m : ℕ, 200 < m → m ≤ 100000 → ¬ HasRepeat m →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ((m % 100) ^ k % 100) % 11 ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k)

/-- The tail beyond the window (the open core). -/
def H2 : Prop :=
  ∀ m : ℕ, 100000 < m → ¬ HasRepeat m →
    (∀ k : ℕ, 1 ≤ k → k ≤ 16 → ((m % 100) ^ k % 100) % 11 ≠ 0) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ HasRepeat (m ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a324296_R1.H2 := by
  intro h1 h2 m hm hrep hmod
  by_cases h : m ≤ 100000
  · exact h1 m hm h hrep hmod
  · exact h2 m (by omega) hrep hmod

end OMA.R_oeis_a324296_R1_H2_R1
