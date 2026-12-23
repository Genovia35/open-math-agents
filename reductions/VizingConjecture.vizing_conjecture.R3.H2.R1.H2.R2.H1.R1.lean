import OMAReductions.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2
import Mathlib

-- Reduction VizingConjecture.vizing_conjecture.R3.H2.R1.H2.R2.H1.R1 of step VizingConjecture.vizing_conjecture.R3.H2.R1.H2.R2.H1
-- Credit: @Genovia35
-- The step is Vizing's inequality for dominating sets that project onto both factors.
-- Here: symmetry (swap the factors so that γ(G) ≤ γ(H)), the case γ(G) ≤ 1, and the case
-- γ(G)γ(H) ≤ max(|X|,|Y|) (a set projecting onto X and onto Y has at least |X| and |Y| elements).
-- Left: H1, the case γ(G) = 2 (Vizing holds when γ(G) = 2, Barcalkin and German 1979),
-- and H2, the core 3 ≤ γ(G) ≤ γ(H) with both factors smaller than γ(G)γ(H).

open SimpleGraph Finset

namespace OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H1_R1

/-- The case γ(G) = 2 for dominating sets projecting onto both factors. -/
def H1 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)),
    D.image Prod.fst = univ → D.image Prod.snd = univ →
    (G □ H).IsDominating D → G.dominationNumber = 2 → 2 ≤ H.dominationNumber →
    Fintype.card X < 2 * H.dominationNumber → Fintype.card Y < 2 * H.dominationNumber →
    2 * H.dominationNumber ≤ D.card

/-- The core: 3 ≤ γ(G) ≤ γ(H), both factors smaller than γ(G)γ(H). -/
def H2 : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y)),
    D.image Prod.fst = univ → D.image Prod.snd = univ →
    (G □ H).IsDominating D → 3 ≤ G.dominationNumber →
    G.dominationNumber ≤ H.dominationNumber →
    Fintype.card X < G.dominationNumber * H.dominationNumber →
    Fintype.card Y < G.dominationNumber * H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ D.card

lemma card_le_of_fst {X Y : Type} [Fintype X] [DecidableEq X] (D : Finset (X × Y))
    (h : D.image Prod.fst = univ) : Fintype.card X ≤ D.card := by
  rw [← card_univ, ← h]
  exact card_image_le

lemma card_le_of_snd {X Y : Type} [Fintype Y] [DecidableEq Y] (D : Finset (X × Y))
    (h : D.image Prod.snd = univ) : Fintype.card Y ≤ D.card := by
  rw [← card_univ, ← h]
  exact card_image_le

lemma oriented (h1 : H1) (h2 : H2) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (G : SimpleGraph X) (H : SimpleGraph Y) (D : Finset (X × Y))
    (hf : D.image Prod.fst = univ) (hs : D.image Prod.snd = univ)
    (hD : (G □ H).IsDominating D) (hle : G.dominationNumber ≤ H.dominationNumber) :
    G.dominationNumber * H.dominationNumber ≤ D.card := by
  have cx := card_le_of_fst D hf
  have cy := card_le_of_snd D hs
  by_cases bx : G.dominationNumber * H.dominationNumber ≤ Fintype.card X
  · omega
  by_cases bY : G.dominationNumber * H.dominationNumber ≤ Fintype.card Y
  · omega
  push_neg at bx bY
  have hb : H.dominationNumber ≤ Fintype.card Y := by
    have := dominationNumber_le_of_isDominating H univ (fun v => .inl (by simp))
    simpa using this
  rcases Nat.lt_or_ge G.dominationNumber 2 with ha | ha
  · have : G.dominationNumber * H.dominationNumber ≤ H.dominationNumber := by
      calc G.dominationNumber * H.dominationNumber ≤ 1 * H.dominationNumber :=
            Nat.mul_le_mul_right _ (by omega)
        _ = H.dominationNumber := one_mul _
    omega
  rcases ha.eq_or_lt with h2eq | h3
  · rw [← h2eq] at bx bY ⊢
    exact h1 G H D hf hs hD h2eq.symm (by omega) bx bY
  · exact h2 G H D hf hs hD h3 hle bx bY

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 X Y _ _ _ _ G H D hf hs hD
  rcases le_total G.dominationNumber H.dominationNumber with hle | hle
  · exact oriented h1 h2 G H D hf hs hD hle
  · rw [Nat.mul_comm]
    have hD' := OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2.swapped G H D hD
    have hf' : (D.image Prod.swap).image Prod.fst = univ := by
      rw [image_image]
      exact hs
    have hs' : (D.image Prod.swap).image Prod.snd = univ := by
      rw [image_image]
      exact hf
    have := oriented h1 h2 H G _ hf' hs' hD' hle
    rwa [card_image_of_injective _ Prod.swap_injective] at this

end OMA.R_VizingConjecture_vizing_conjecture_R3_H2_R1_H2_R2_H1_R1
