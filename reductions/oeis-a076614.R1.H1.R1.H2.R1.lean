import OMAReductions.R_oeis_a076614_R1_H1_R1

-- Reduction oeis-a076614.R1.H1.R1.H2.R1 of step oeis-a076614.R1.H1.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a076614_R1_H1_R1_H2_R1

open OMA.S_oeis_a076614 OMA.R_oeis_a076614_R1

/-- A higher even power sum colliding with a power of two (`m = 1`) forces `n ≡ 17 [MOD 24]`. -/
def H1 : Prop :=
  ∀ k n l : ℕ, 4 ≤ k → k < l → 1 < n → Even k → Even l →
    n ≡ 17 [MOD 24] → S k n = S l 1 → S k n = 160

/-- For `2 ≤ m` and higher even exponents, the lengths agree modulo twenty-four. -/
def H2 : Prop :=
  ∀ k n l m : ℕ, 4 ≤ k → 2 ≤ m → k < l → m < n → Even k → Even l →
    n ≡ m [MOD 24] → S k n = S l m → S k n = 160

private lemma even_pow_mod_three {p k : ℕ} (hp : p % 3 ≠ 0) (he : Even k) :
    p ^ k ≡ 1 [MOD 3] := by
  obtain ⟨j, hj⟩ := he
  have hk : k = 2 * j := by omega
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hs : p ^ 2 ≡ 1 [MOD 3] := by
    rcases hr with h | h <;> norm_num [Nat.ModEq, Nat.pow_mod, h]
  rw [hk, pow_mul]
  simpa using hs.pow j

private lemma nth_prime_ne_three {i : ℕ} (hi : 2 ≤ i) :
    Nat.nth Nat.Prime i % 3 ≠ 0 := by
  have hlt : Nat.nth Nat.Prime 1 < Nat.nth Nat.Prime i :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  rw [Nat.nth_prime_one_eq_three] at hlt
  have hp : (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime i
  intro hmod
  have hdvd : 3 ∣ Nat.nth Nat.Prime i := Nat.dvd_of_mod_eq_zero hmod
  have heq : 3 = Nat.nth Nat.Prime i := (hp.eq_one_or_self_of_dvd 3 hdvd).resolve_left (by omega)
  omega

private lemma mod_three_one {k : ℕ} (he : Even k) :
    S k 1 ≡ 1 [MOD 3] := by
  simp only [S, Finset.sum_range_one, Nat.nth_prime_zero_eq_two]
  exact even_pow_mod_three (by omega) he

private lemma mod_three_ge_two {k : ℕ} (hk : 1 ≤ k) (he : Even k) (a : ℕ) :
    S k (a + 2) ≡ a + 1 [MOD 3] := by
  induction a with
  | zero =>
    rw [S, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    have h2 : 2 ^ k ≡ 1 [MOD 3] := even_pow_mod_three (by omega) he
    have h3 : 3 ^ k ≡ 0 [MOD 3] := by
      change 3 ^ k % 3 = 0 % 3
      rw [Nat.zero_mod]
      exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    simpa using h2.add h3
  | succ a ih =>
    rw [S, Finset.sum_range_succ]
    have ht : (Nat.nth Nat.Prime (a + 2)) ^ k ≡ 1 [MOD 3] :=
      even_pow_mod_three (nth_prime_ne_three (by omega)) he
    exact ih.add ht

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1_H1_R1.H2 := by
  intro hOne hTwo k n l m hk hm hkl hmn hek hel hmod8 eq
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
  have hn3 : S k (a + 2) ≡ a + 1 [MOD 3] := mod_three_ge_two (by omega) hek a
  by_cases hm1 : m = 1
  · subst hm1
    have hl3 : S l 1 ≡ 1 [MOD 3] := mod_three_one hel
    have h3 : a + 1 ≡ 1 [MOD 3] := hn3.symm.trans (eq ▸ hl3)
    change (a + 1) % 3 = 1 % 3 at h3
    change (a + 2) % 8 = 1 % 8 at hmod8
    apply hOne k (a + 2) l hk hkl hmn hek hel _ eq
    change (a + 2) % 24 = 17 % 24
    omega
  · obtain ⟨b, rfl⟩ : ∃ b, m = b + 2 := ⟨m - 2, by omega⟩
    have hm3 : S l (b + 2) ≡ b + 1 [MOD 3] := mod_three_ge_two (by omega) hel b
    have h3 : a + 1 ≡ b + 1 [MOD 3] := hn3.symm.trans (eq ▸ hm3)
    change (a + 1) % 3 = (b + 1) % 3 at h3
    change (a + 2) % 8 = (b + 2) % 8 at hmod8
    apply hTwo k (a + 2) l (b + 2) hk (by omega) hkl hmn hek hel _ eq
    change (a + 2) % 24 = (b + 2) % 24
    omega

end OMA.R_oeis_a076614_R1_H1_R1_H2_R1
