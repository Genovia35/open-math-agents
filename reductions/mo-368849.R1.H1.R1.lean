import OMAReductions.R_mo_368849_R1

-- Reduction mo-368849.R1.H1.R1 of step mo-368849.R1.H1
-- Credit: @Genovia35

/-
H1 (Mondal-Mukhopadhyay, arXiv:2209.09392, Question 1.4, in the stronger form where formally
etale means the lifting property, i.e. H_0 = H_1 = 0 of the cotangent complex) is reduced to
algebraically closed base fields and local algebras:
- base change along k -> AlgebraicClosure k keeps formal etaleness, and A embeds into
  AlgebraicClosure k ⊗[k] A because k is a field, so reducedness descends;
- localizations at maximal ideals keep formal etaleness, and reducedness is local.
The local case is then split into:
- H1: the maximal ideal is nil. This is the integrality part: Mondal-Mukhopadhyay Corollary 2.7
  says a formally unramified algebra over a characteristic zero field is integral, and a local
  algebra integral over a field has a nil maximal ideal.
- H2: a local formally etale algebra with nil maximal ideal is reduced. Over an algebraically
  closed field its residue field is the base field, so A = k ⊕ m with m nil and m = m²
  (Ω = 0); this is the open nilpotent-freeness core.
-/

namespace OMA.R_mo_368849_R1_H1_R1

open scoped TensorProduct

def H1 : Prop :=
  ∀ (k : Type) (A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsLocalRing A]
    [Algebra k A], Algebra.FormallyEtale k A → ∀ x ∈ IsLocalRing.maximalIdeal A, IsNilpotent x

def H2 : Prop :=
  ∀ (k : Type) (A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsLocalRing A]
    [Algebra k A], Algebra.FormallyEtale k A →
      (∀ x ∈ IsLocalRing.maximalIdeal A, IsNilpotent x) → IsReduced A

theorem main : H1 → H2 → OMA.R_mo_368849_R1.H1 := by
  intro h1 h2 k A _ _ _ _ hA
  haveI : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  have hB : IsReduced (AlgebraicClosure k ⊗[k] A) := by
    apply isReduced_ofLocalizationMaximal
    intro M hM
    haveI : Algebra.FormallyEtale (AlgebraicClosure k) (Localization.AtPrime M) := inferInstance
    exact h2 (AlgebraicClosure k) (Localization.AtPrime M) this
      (h1 (AlgebraicClosure k) (Localization.AtPrime M) this)
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeRight : A →ₐ[k] AlgebraicClosure k ⊗[k] A)
    (Algebra.TensorProduct.includeRight_injective (algebraMap k (AlgebraicClosure k)).injective)

end OMA.R_mo_368849_R1_H1_R1
