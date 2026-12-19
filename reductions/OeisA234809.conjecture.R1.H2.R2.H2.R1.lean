import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2

-- Reduction OeisA234809.conjecture.R1.H2.R2.H2.R1 of step OeisA234809.conjecture.R1.H2.R2.H2
-- Credit: @Genovia35

/-!
The target asks, for `m ≥ 4` with `4m - 1` prime, for a Goldbach pair `r + s = 2m`, `r < s`,
with `r * s < max 4001 (m^2 / 2)`. The maximum changes branch at `m = 90`
(`89^2 / 2 = 3960 < 4001 ≤ 90^2 / 2 = 4050`), and the two branches are different problems.

`H1` is the finite branch `4 ≤ m ≤ 89`: a pair with `r * s < 4001` (it exists for every such
`m`, prime condition or not; the least `r` is at most `19`).

`H2` is the tail `m ≥ 90`, with the floor removed: an unbalanced Goldbach pair with
`2 r s + 2 ≤ m^2`, that is `r < (1 - 1/√2) m` up to rounding. Checked for `m < 20000`
(the least `r` is at most `173`).
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1

def H1 : Prop := ∀ m : ℕ, 4 ≤ m → m ≤ 89 →
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ r * s < 4001

def H2 : Prop := ∀ m : ℕ, 90 ≤ m → (4 * m - 1).Prime →
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r < s ∧ r + s = 2 * m ∧ 2 * (r * s) + 2 ≤ m ^ 2

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m hm hp
  rcases Nat.lt_or_ge m 90 with hlt | hge
  · obtain ⟨r, s, hr, hs, hrs, hsum, hprod⟩ := h1 m hm (by omega)
    exact ⟨r, s, hr, hs, hrs, hsum, lt_of_lt_of_le hprod (le_max_left _ _)⟩
  · obtain ⟨r, s, hr, hs, hrs, hsum, hprod⟩ := h2 m hge hp
    refine ⟨r, s, hr, hs, hrs, hsum, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
    have h : r * s + 1 ≤ m ^ 2 / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    exact h

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H2_R1
