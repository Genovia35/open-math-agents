import OMAReductions.R_oeis_a337455_R1

/-!
# A337455, step H2: reduction to a linear collision-energy bound

Let `f m = m + Ω(m)` and `r(v) = #{m ∈ [1, X] : f m = v}`. The collision energy
`E(X) = Σ_v r(v)² = #{(m, m') ∈ [1, X]² : f m = f m'}` controls the image: by Cauchy–Schwarz,
`X² = (Σ_v r(v))² ≤ #f([1, X]) · E(X)`.

* `H2` (analytic core): `E(X) ≤ C·X` for all large `X`. Writing `E(X) = X + 2 Σ_{d ≥ 1} #{m : m + d ≤ X,
  Ω(m) - Ω(m + d) = d}`, this is a statement about the joint distribution of `Ω(m)` and `Ω(m + d)`:
  heuristically `E(X)/X → 2`; numerically `E(X)/X = 1.756, 1.776, 1.787, 1.792, 1.799` at `X = 10³ … 10⁷`.
* `H1` (bridge, elementary): Cauchy–Schwarz gives `#f([1, X]) ≥ X / C`; since `Ω(m) ≤ m`, every value
  `f m` with `m ≤ X` is an A337455 term `≤ 2X`, so at least `X / C` terms are `≤ 2X`; taking `X = C·n`
  gives `a(n) ≤ 2C·n` for all large `n`.
-/

-- Reduction oeis-a337455.R1.H2.R1 of step oeis-a337455.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a337455_R1_H2_R1

/-- Bridge (Cauchy–Schwarz): if the collision energy
`#{(m, m') ∈ [1, X]² : m + Ω(m) = m' + Ω(m')}` is at most `C·X` for all large `X`,
then `a(n) ≤ C'·n` for all large `n`. -/
def H1 : Prop :=
  ∀ C X₀ : ℕ, (∀ X ≥ X₀,
      ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p : ℕ × ℕ =>
        p.1 + ArithmeticFunction.cardFactors p.1 = p.2 + ArithmeticFunction.cardFactors p.2)).card
        ≤ C * X) →
    ∃ C' N : ℕ, ∀ n ≥ N, OMA.S_oeis_a337455.a n ≤ C' * n

/-- Analytic core: the collision energy of `m ↦ m + Ω(m)` on `[1, X]` is `O(X)`. -/
def H2 : Prop :=
  ∃ C X₀ : ℕ, ∀ X ≥ X₀,
    ((Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p : ℕ × ℕ =>
      p.1 + ArithmeticFunction.cardFactors p.1 = p.2 + ArithmeticFunction.cardFactors p.2)).card
      ≤ C * X

theorem main : H1 → H2 → OMA.R_oeis_a337455_R1.H2 := by
  intro h1 h2
  obtain ⟨C, X₀, hE⟩ := h2
  exact h1 C X₀ hE

end OMA.R_oeis_a337455_R1_H2_R1
