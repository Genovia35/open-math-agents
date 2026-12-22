import OMAReductions.R_Erdos120_erdos_120_R3_H1_R1

-- Step Erdos120.erdos_120.R3.H1.R1.H2: hypothesis H2 of reduction Erdos120.erdos_120.R3.H1.R1
-- Credit: @Genovia35
-- H2 := ∀ U : ℕ → Set ℝ, ((∀ m, IsOpen (U m))) → ((∑' m, volume (U m)) < 1) → (0 < volume (Icc (0 : ℝ) 1 \ ⋃ m, U m))

open MeasureTheory Set in
theorem OMA.solution : OMA.R_Erdos120_erdos_120_R3_H1_R1.H2 := by
  intro U _ hsum
  have cover : volume (Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) + ∑' m, volume (U m) :=
    calc volume (Icc (0 : ℝ) 1)
        ≤ volume ((Icc (0 : ℝ) 1 \ ⋃ m, U m) ∪ ⋃ m, U m) := measure_mono (by intro x hx; by_cases h : x ∈ ⋃ m, U m <;> simp_all)
      _ ≤ volume (Icc (0 : ℝ) 1 \ ⋃ m, U m) + volume (⋃ m, U m) := measure_union_le _ _
      _ ≤ _ := by gcongr; exact measure_iUnion_le _
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at cover
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, zero_add] at cover
  exact absurd hsum (not_lt.mpr cover)
