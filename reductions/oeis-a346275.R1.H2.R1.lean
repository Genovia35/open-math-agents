import OMAReductions.R_oeis_a346275_R1

-- Reduction oeis-a346275.R1.H2.R1 of step oeis-a346275.R1.H2
-- Credit: @Genovia35

/-!
# oeis-a346275.R1.H2: full-reptend primes leave only multiples of `11088`

Write `R n = (10^n - 1) / 9`. Let `p ∈ {7, 17, 19, 23, 29}`, so that `10` is a primitive root
modulo `p`. If `p - 1 ∤ n`, then `10^n ≢ 1 (mod p)`, so `R n ≢ 0 (mod p)`. Hence `-R n / 2` is a
nonzero residue, equal to `10^i (mod p)` for some `i ≤ p - 2 < n`. Then `p` divides
`R n + 2 * 10^i`, which is larger than `p` and so not prime.

* `H1`: this covering argument. It applies to every `n > 1000` that is not a multiple of
  `11088 = lcm(6, 16, 18, 22, 28)`. It is an infinite statement with an elementary proof.
* `H2`: the open rest, the multiples of `11088`.
-/

namespace OMA.R_oeis_a346275_R1_H2_R1

/-- Exponents that are not multiples of `11088`, killed by `7, 17, 19, 23` or `29`. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n → ¬ 11088 ∣ n →
    ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

/-- The open rest: multiples of `11088`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → 11088 ∣ n →
    ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime

theorem main : H1 → H2 → OMA.R_oeis_a346275_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : 11088 ∣ n
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a346275_R1_H2_R1
