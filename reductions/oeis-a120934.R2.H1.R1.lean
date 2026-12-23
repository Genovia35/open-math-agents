import OMAReductions.R_oeis_a120934_R2

-- Reduction oeis-a120934.R2.H1.R1 of step oeis-a120934.R2.H1
-- Credit: @Genovia35
--
-- H1 of the parent is Maynard-Tao bounded gaps (Maynard, arXiv:1311.4600, Thm 1.1):
-- for each m there is a width H with infinitely many primes p such that [p, p+H]
-- holds at least m primes. The logarithmic window is then only a matter of
-- p > exp H, which main proves. The single hypothesis below is the Maynard-Tao theorem.

namespace OMA.R_oeis_a120934_R2_H1_R1
open OMA.S_oeis_a120934

/-- Trivial range: a single prime already gives m = 0 and m = 1 (take p = 2, H = 0). -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 1 → ∃ H : ℕ, ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
    m ≤ ((Finset.Icc p (p + H)).filter Nat.Prime).card

/-- Maynard-Tao: bounded clusters of m >= 2 primes occur infinitely often. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ H : ℕ, ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
    m ≤ ((Finset.Icc p (p + H)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a120934_R2.H1 := by
  intro h1 h2 m
  have h : ∃ H : ℕ, ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧
      m ≤ ((Finset.Icc p (p + H)).filter Nat.Prime).card := by
    by_cases hm : m ≤ 1
    · exact h1 m hm
    · exact h2 m (by omega)
  obtain ⟨H, hH⟩ := h
  obtain ⟨p, hpN, hp, hc⟩ := hH (Nat.ceil (Real.exp (H : ℝ)))
  refine ⟨p, hp, le_trans hc ?_⟩
  unfold primesInLogInterval
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : Real.exp (H : ℝ) ≤ p := by
    have := Nat.le_ceil (Real.exp (H : ℝ))
    have h2 : ((Nat.ceil (Real.exp (H : ℝ)) : ℕ) : ℝ) ≤ p := by exact_mod_cast hpN.le
    linarith
  have h3 : (H : ℝ) ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le hp0]; exact h1
  have h4 : H ≤ Nat.floor (Real.log (p : ℝ)) := Nat.le_floor h3
  exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩

end OMA.R_oeis_a120934_R2_H1_R1
