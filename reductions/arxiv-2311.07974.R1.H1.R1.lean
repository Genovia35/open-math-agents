import OMAReductions.R_arxiv_2311_07974_R1

-- Reduction arxiv-2311.07974.R1.H1.R1 of step arxiv-2311.07974.R1.H1
-- Credit: @Genovia35

/-!
Split of Conjecture 7.1 of Collari–Lisca (arXiv 2311.07974) for the knot 9_42, independent of
the exact maximal value (and so of the chirality fixed by `pd942`):
* `H1`: the ordinary Thurston–Bennequin numbers of Legendrian 9_42 are bounded above
  (Bennequin's inequality `tb ≤ 2g - 1`).
* `H2`: some strongly invertible Legendrian representative of 9_42 exists (Collari–Lisca
  construct transvergent Legendrian representatives of every strongly invertible knot).
* `H3`: some ordinary Legendrian 9_42 has tb strictly above every equivariant one
  (the open core of the conjecture).
Nonempty subsets of `ℤ` that are bounded above have a greatest element, so these give `H1`
of the parent.
-/

namespace OMA.R_arxiv_2311_07974_R1_H1_R1

open OMA.S_arxiv_2311_07974

/-- Bennequin-type bound: the ordinary tb values of Legendrian 9_42 are bounded above. -/
def H1 : Prop := BddAbove ordinaryTB942

/-- There is a strongly invertible Legendrian 9_42 with a well-defined tb. -/
def H2 : Prop := equivariantTB942.Nonempty

/-- Separation: some Legendrian 9_42 has tb above every strongly invertible one. -/
def H3 : Prop := ∃ b ∈ ordinaryTB942, ∀ e ∈ equivariantTB942, e < b

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2311_07974_R1.H1 := by
  intro h1 h2 h3
  classical
  obtain ⟨b, hb, hsep⟩ := h3
  obtain ⟨M, hM⟩ := h1
  obtain ⟨e, he, hemax⟩ := Int.exists_greatest_of_bdd (P := fun x => x ∈ equivariantTB942)
    ⟨b, fun x hx => (hsep x hx).le⟩ h2
  obtain ⟨u, hu, humax⟩ := Int.exists_greatest_of_bdd (P := fun x => x ∈ ordinaryTB942)
    ⟨M, fun x hx => hM hx⟩ ⟨b, hb⟩
  exact ⟨e, u, ⟨he, hemax⟩, ⟨hu, humax⟩, lt_of_lt_of_le (hsep e he) (humax b hb)⟩

end OMA.R_arxiv_2311_07974_R1_H1_R1
