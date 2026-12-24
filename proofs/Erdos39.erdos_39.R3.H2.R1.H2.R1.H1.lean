import OMAReductions.R_Erdos39_erdos_39_R3_H2_R1_H2_R1

-- Step Erdos39.erdos_39.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos39.erdos_39.R3.H2.R1.H2.R1
-- Credit: @Genovia35
-- H1 := ∀ k D N B C : ℕ, 2 < k → 2 ^ (3*k) ≤ D → N ≤ D * 2 →     D ^ (k-1) ≤ B ^ (2*k) → B ≤ 2*C → N ^ (k-2) ≤ C ^ (2*k)
-- Proof: 4^k * N^(k-2) ≤ 2^(3k) * D^(k-2) ≤ D^(k-1) ≤ B^(2k) ≤ 4^k * C^(2k), then cancel 4^k.

theorem OMA.solution : OMA.R_Erdos39_erdos_39_R3_H2_R1_H2_R1.H1 := by
  intro k D N B C hk hD hN hB hC
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have e1 : j + 3 - 1 = j + 2 := by omega
  have e2 : j + 3 - 2 = j + 1 := by omega
  rw [e1] at hB
  rw [e2]
  have h1 : N ^ (j + 1) ≤ (D * 2) ^ (j + 1) := Nat.pow_le_pow_left hN _
  have h2 : B ^ (2 * (j + 3)) ≤ (2 * C) ^ (2 * (j + 3)) := Nat.pow_le_pow_left hC _
  have h3 : (2 : ℕ) ^ (j + 1 + 2 * (j + 3)) ≤ 2 ^ (3 * (j + 3)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : 2 ^ (2 * (j + 3)) * N ^ (j + 1) ≤ 2 ^ (2 * (j + 3)) * C ^ (2 * (j + 3)) := by
    calc 2 ^ (2 * (j + 3)) * N ^ (j + 1)
        ≤ 2 ^ (2 * (j + 3)) * (D * 2) ^ (j + 1) := Nat.mul_le_mul_left _ h1
      _ = D ^ (j + 1) * 2 ^ (j + 1 + 2 * (j + 3)) := by
          rw [mul_pow, pow_add]; ring
      _ ≤ D ^ (j + 1) * 2 ^ (3 * (j + 3)) := Nat.mul_le_mul_left _ h3
      _ ≤ D ^ (j + 1) * D := Nat.mul_le_mul_left _ hD
      _ = D ^ (j + 2) := by ring
      _ ≤ B ^ (2 * (j + 3)) := hB
      _ ≤ (2 * C) ^ (2 * (j + 3)) := h2
      _ = 2 ^ (2 * (j + 3)) * C ^ (2 * (j + 3)) := by rw [mul_pow]
  exact Nat.le_of_mul_le_mul_left key (by positivity)
