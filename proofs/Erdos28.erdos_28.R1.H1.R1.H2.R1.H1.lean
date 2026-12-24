import OMAReductions.R_Erdos28_erdos_28_R1_H1_R1_H2_R1

-- Step Erdos28.erdos_28.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos28.erdos_28.R1.H1.R1.H2.R1
-- Credit: @Genovia35
-- If erasing x destroys the representation of some n ≤ d, then every representation of n in S
-- uses x, so the only ordered representations are (x, n - x) and (n - x, x).

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos28_erdos_28_R1_H1_R1_H2_R1.H1
  intro S d x _ hne
  classical
  push_neg at hne
  obtain ⟨n, hn, hno⟩ := hne
  have key : ∀ a ∈ S, ∀ b ∈ S, a + b = n → a = x ∨ b = x := by
    intro a ha b hb hab
    by_contra hcon
    push_neg at hcon
    exact hno a (Finset.mem_erase.mpr ⟨hcon.1, ha⟩) b (Finset.mem_erase.mpr ⟨hcon.2, hb⟩) hab
  refine ⟨n, hn, ?_, key⟩
  rw [AdditiveCombinatorics.sumRep_def]
  refine le_trans (Finset.card_le_card (t := {(x, n - x), (n - x, x)}) ?_) Finset.card_le_two
  rintro ⟨a, b⟩ hp
  simp only [Finset.mem_filter, Finset.mem_coe] at hp
  obtain ⟨hmem, h1, h2⟩ := hp
  have hsum : a + b = n := by
    first
      | exact Finset.mem_antidiagonal.mp hmem
      | simpa using hmem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rcases key a h1 b h2 hsum with h | h
  · left
    exact ⟨h, by omega⟩
  · right
    exact ⟨by omega, h⟩
