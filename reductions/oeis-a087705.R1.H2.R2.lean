import OMAReductions.R_oeis_a087705_R1

-- Reduction oeis-a087705.R1.H2.R2 of step oeis-a087705.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a087705_R1_H2_R2

/-- Finite checkable prefix: every starting integer `2 ≤ n ≤ 10000` in the `n ≡ 10 (mod 27)` class
reaches a multiple of `3` within at most `20` iterations of `y ↦ 5 * y / 3` (provable by `decide`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 10000 → n % 27 = 10 →
    ∃ j : ℕ, j ≤ 20 ∧ 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n

/-- Remaining tail part 1: starting integers `n > 10000` belonging to the first 8 surviving
mod-2187 (`3^7`) residue classes of `n ≡ 10 (mod 27)` after stages `j ∈ {3, 4, 5, 6}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2187 ∈ ([10, 172, 226, 307, 415, 496, 550, 739] : List ℕ) →
    ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n

/-- Remaining tail part 2: starting integers `n > 10000` belonging to the second 8 surviving
mod-2187 (`3^7`) residue classes of `n ≡ 10 (mod 27)` after stages `j ∈ {3, 4, 5, 6}`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n % 2187 ∈ ([1441, 1630, 1684, 1765, 1873, 1954, 2008, 2170] : List ℕ) →
    ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/41bcd89efe521ad73f9a097a546d0af675473a15/reductions/oeis-a087705.R1.H2.R1.lean#L39-L90 (via LTS Wiki)
section

private lemma g_add (y s : ℕ) :
    (fun y : ℕ => 5 * y / 3) (y + 3 * s) = (fun y : ℕ => 5 * y / 3) y + 5 * s := by
  show 5 * (y + 3 * s) / 3 = 5 * y / 3 + 5 * s
  rw [show 5 * (y + 3 * s) = 5 * y + 3 * (5 * s) by ring, Nat.add_mul_div_left _ _ (by norm_num)]

private lemma g_iter_add (j : ℕ) : ∀ y t : ℕ,
    (fun y : ℕ => 5 * y / 3)^[j] (y + 3 ^ (j + 1) * t) =
      (fun y : ℕ => 5 * y / 3)^[j] y + 3 * 5 ^ j * t := by
  induction j with
  | zero => intro y t; simp
  | succ j ih =>
    intro y t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * t = 3 * (3 ^ (j + 1) * t) by ring]
    have e := g_add y (3 ^ (j + 1) * t)
    dsimp only at e ⊢
    rw [e, show 5 * (3 ^ (j + 1) * t) = 3 ^ (j + 1) * (5 * t) by ring, ih]
    ring

private lemma iter_modK (k pow3k j r q : ℕ) (hk : pow3k = 3 ^ k) (hj : j < k) :
    (fun y : ℕ => 5 * y / 3)^[j] (r + pow3k * q) % 3 =
      (fun y : ℕ => 5 * y / 3)^[j] r % 3 := by
  have h : pow3k * q = 3 ^ (j + 1) * (3 ^ (k - 1 - j) * q) := by
    rw [hk, ← mul_assoc, ← pow_add, show j + 1 + (k - 1 - j) = k by omega]
  rw [h, g_iter_add,
    show 3 * 5 ^ j * (3 ^ (k - 1 - j) * q) = (5 ^ j * (3 ^ (k - 1 - j) * q)) * 3 by ring,
    Nat.add_mul_mod_self_right]

private lemma g_step_gen (k pow3k pow5k c t : ℕ) (hk3 : pow3k = 3 ^ k) (hk5 : pow5k = 5 ^ k)
    (hpos : 0 < k) :
    (fun y : ℕ => 5 * y / 3)^[k] (c + pow3k * t) =
      (fun y : ℕ => 5 * y / 3)^[k] c + pow5k * t := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hprev := g_iter_add k' c t
  rw [← hk3] at hprev
  rw [Function.iterate_succ_apply', hprev]
  have ha := g_add ((fun y : ℕ => 5 * y / 3)^[k'] c) (5 ^ k' * t)
  dsimp only at ha ⊢
  rw [show 3 * (5 ^ k' * t) = 3 * 5 ^ k' * t by ring] at ha
  rw [ha]
  have hcur : 5 * ((fun y : ℕ => 5 * y / 3)^[k'] c) / 3 = (fun y : ℕ => 5 * y / 3)^[k' + 1] c := by
    symm; exact Function.iterate_succ_apply' (fun y : ℕ => 5 * y / 3) k' c
  rw [hcur, hk5, pow_succ', Nat.succ_eq_add_one]
  ring

private lemma reach_modK (n k pow3k j : ℕ) (hk : pow3k = 3 ^ k) (hj : j < k)
    (hz : (fun y : ℕ => 5 * y / 3)^[j] (n % pow3k) % 3 = 0) :
    ∃ i : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[i] n := by
  have e := iter_modK k pow3k j (n % pow3k) (n / pow3k) hk hj
  rw [Nat.mod_add_div] at e
  exact ⟨j, Nat.dvd_of_mod_eq_zero (e.trans hz)⟩

private def checkStage1 (l7 : List ℕ) : Bool :=
  let g3 := (fun y : ℕ => 5 * y / 3)^[3] 10
  (List.range 81).all (fun t =>
    let x3 := g3 + 125 * t
    let x4 := 5 * x3 / 3
    let x5 := 5 * x4 / 3
    let x6 := 5 * x5 / 3
    decide (x3 % 3 = 0) || decide (x4 % 3 = 0) || decide (x5 % 3 = 0) || decide (x6 % 3 = 0) ||
      decide ((10 + 27 * t) ∈ l7))

private lemma st1_ok :
    checkStage1 ([10, 172, 226, 307, 415, 496, 550, 739, 1441, 1630, 1684, 1765, 1873, 1954, 2008, 2170] : List ℕ) = true := by
  decide

private lemma l7_split :
    ∀ r ∈ ([10, 172, 226, 307, 415, 496, 550, 739, 1441, 1630, 1684, 1765, 1873, 1954, 2008, 2170] : List ℕ),
      r ∈ ([10, 172, 226, 307, 415, 496, 550, 739] : List ℕ) ∨
      r ∈ ([1441, 1630, 1684, 1765, 1873, 1954, 2008, 2170] : List ℕ) := by
  decide

private lemma closeStage1 (l7 : List ℕ) (hchk : checkStage1 l7 = true)
    (n : ℕ) (hn27 : n % 27 = 10) :
    n % 2187 ∈ l7 ∨ ∃ j : ℕ, 3 ∣ (fun y : ℕ => 5 * y / 3)^[j] n := by
  unfold checkStage1 at hchk
  have ht : n / 27 % 81 < 81 := Nat.mod_lt _ (by norm_num)
  have hcell := List.all_eq_true.mp hchk (n / 27 % 81) (List.mem_range.mpr ht)
  dsimp only at hcell
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcell
  have hr_eq : 10 + 27 * (n / 27 % 81) = n % 2187 := by
    have h1 : n % 2187 % 27 = 10 := by rw [Nat.mod_mod_of_dvd n ⟨81, by norm_num⟩, hn27]
    have h2 : n % 2187 / 27 = n / 27 % 81 := by
      rw [show (2187 : ℕ) = 27 * 81 by norm_num]; exact Nat.mod_mul_right_div_self n 27 81
    rw [← h1, ← h2, Nat.mod_add_div]
  have hs : (fun y : ℕ => 5 * y / 3)^[3] (10 + 27 * (n / 27 % 81)) =
      (fun y : ℕ => 5 * y / 3)^[3] 10 + 125 * (n / 27 % 81) :=
    g_step_gen 3 27 125 10 (n / 27 % 81) (by norm_num) (by norm_num) (by decide)
  rcases hcell with (((hz3 | hz4) | hz5) | hz6) | hmem
  · right; refine reach_modK n 7 2187 3 (by norm_num) (by omega) ?_; rwa [← hr_eq, hs]
  · right; refine reach_modK n 7 2187 4 (by norm_num) (by omega) ?_
    rw [← hr_eq, show 4 = 3 + 1 by rfl, Function.iterate_succ_apply', hs]; exact hz4
  · right; refine reach_modK n 7 2187 5 (by norm_num) (by omega) ?_
    rw [← hr_eq, show 5 = 4 + 1 by rfl, Function.iterate_succ_apply',
      show 4 = 3 + 1 by rfl, Function.iterate_succ_apply', hs]; exact hz5
  · right; refine reach_modK n 7 2187 6 (by norm_num) (by omega) ?_
    rw [← hr_eq, show 6 = 5 + 1 by rfl, Function.iterate_succ_apply',
      show 5 = 4 + 1 by rfl, Function.iterate_succ_apply',
      show 4 = 3 + 1 by rfl, Function.iterate_succ_apply', hs]; exact hz6
  · left; rwa [← hr_eq]

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087705_R1.H2 := by
  intro h1 h2 h3 n hn hn27
  by_cases hle : n ≤ 10000
  · obtain ⟨j, _, hj⟩ := h1 n hn hle hn27
    exact ⟨j, hj⟩
  · have hgt : 10000 < n := by omega
    rcases closeStage1
      ([10, 172, 226, 307, 415, 496, 550, 739, 1441, 1630, 1684, 1765, 1873, 1954, 2008, 2170] : List ℕ)
      st1_ok n hn27 with h7 | hit
    · rcases l7_split (n % 2187) h7 with hm1 | hm2
      · exact h2 n hgt hm1
      · exact h3 n hgt hm2
    · exact hit

end OMA.R_oeis_a087705_R1_H2_R2
