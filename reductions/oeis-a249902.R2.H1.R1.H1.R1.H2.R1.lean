import OMAReductions.R_oeis_a249902_R2_H1_R1_H1_R1

-- Reduction oeis-a249902.R2.H1.R1.H1.R1.H2.R1 of step oeis-a249902.R2.H1.R1.H1.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a249902_R2_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 200000 < k → k ≤ 210000 →
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    k % 8 ≠ 2 → k % 11 = 0 →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ¬ ((3^(k+1)-1)/2).Prime

def H2 : Prop := ∀ k : ℕ, 210000 < k →
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    k % 8 ≠ 2 → k % 11 = 0 →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ¬ ((3^(k+1)-1)/2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hk hr h8 h11 hp hl hu
  by_cases hle : k ≤ 210000
  · exact h1 k hk hle hr h8 h11 hp hl hu
  · exact h2 k (by omega) hr h8 h11 hp hl hu

end OMA.R_oeis_a249902_R2_H1_R1_H1_R1_H2_R1
