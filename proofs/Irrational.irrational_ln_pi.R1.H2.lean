import OMAReductions.R_Irrational_irrational_ln_pi_R1

-- Step Irrational.irrational_ln_pi.R1.H2: hypothesis H2 of reduction Irrational.irrational_ln_pi.R1
-- Credit: @Genovia35
-- H2 := ∀ a b : ℝ,     (2 : Cardinal) ≤ Algebra.trdeg ℚ       (IntermediateField.adjoin ℚ ({(a : ℂ), Complex.I * (b : ℂ), 1, -1} : Set ℂ)) →     AlgebraicIndependent ℚ ![a, b]

open IntermediateField

theorem OMA.solution : OMA.R_Irrational_irrational_ln_pi_R1.H2 := by
  intro a b h
  set N : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(a:ℂ), (b:ℂ), Complex.I} with hNdef
  have hA : (a:ℂ) ∈ N := subset_adjoin _ _ (by simp)
  have hB : (b:ℂ) ∈ N := subset_adjoin _ _ (by simp)
  have hI : Complex.I ∈ N := subset_adjoin _ _ (by simp)
  let A' : N := ⟨a, hA⟩
  let B' : N := ⟨b, hB⟩
  let I' : N := ⟨Complex.I, hI⟩
  let x : Fin 2 → N := ![A', B']
  have hLN : IntermediateField.adjoin ℚ ({(a:ℂ), Complex.I * (b:ℂ), 1, -1} : Set ℂ) ≤ N := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hA
    · exact N.mul_mem hI hB
    · exact N.one_mem
    · exact N.neg_mem N.one_mem
  have htr : (2 : Cardinal) ≤ Algebra.trdeg ℚ N :=
    h.trans (trdeg_le_of_injective (IntermediateField.inclusion hLN)
      (IntermediateField.inclusion_injective hLN))
  -- generation: adjoin ℚ {A', B', I'} = ⊤ in N
  have htop : IntermediateField.adjoin ℚ ({A', B', I'} : Set N) = ⊤ := by
    rw [eq_top_iff]
    intro n _
    have hmap := IntermediateField.adjoin_map ℚ ({A', B', I'} : Set N) N.val
    have himg : (N.val '' ({A', B', I'} : Set N)) = {(a:ℂ), (b:ℂ), Complex.I} := by
      simp [Set.image_insert_eq, A', B', I']
    rw [himg, ← hNdef] at hmap
    have hn : (n : ℂ) ∈ (IntermediateField.adjoin ℚ ({A', B', I'} : Set N)).map N.val := by
      erw [hmap]; exact n.2
    obtain ⟨m, hm, hmn⟩ := hn
    have : m = n := Subtype.ext hmn
    exact this ▸ hm
  set F0 : IntermediateField ℚ N := IntermediateField.adjoin ℚ (Set.range x)
  have hA0 : A' ∈ F0 := subset_adjoin _ _ ⟨0, rfl⟩
  have hB0 : B' ∈ F0 := subset_adjoin _ _ ⟨1, rfl⟩
  have hK : IntermediateField.adjoin F0 ({A', B', I'} : Set N) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ htop
  have hint : ∀ y ∈ ({A', B', I'} : Set N), IsIntegral F0 y := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact isIntegral_algebraMap (x := (⟨A', hA0⟩ : F0))
    · exact isIntegral_algebraMap (x := (⟨B', hB0⟩ : F0))
    · refine ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), ?_⟩
      apply Subtype.ext
      simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, I']
  have halgK := IntermediateField.isAlgebraic_adjoin hint
  have hF0 : Algebra.IsAlgebraic F0 N := by
    constructor
    intro n
    have hnK : n ∈ IntermediateField.adjoin F0 ({A', B', I'} : Set N) := by
      rw [hK]; trivial
    have := halgK.isAlgebraic (⟨n, hnK⟩ : IntermediateField.adjoin F0 ({A', B', I'} : Set N))
    exact (IntermediateField.isAlgebraic_iff).mp this
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) N :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hF0
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ x
    (by simpa using htr)
  have hind : AlgebraicIndependent ℚ (N.val ∘ x) := hb.1.map' N.val.injective
  have hcomp : (N.val ∘ x) = (Complex.ofRealAm.restrictScalars ℚ) ∘ ![a, b] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp] at hind
  exact hind.of_comp
