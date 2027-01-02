import OMAStatements.S_oeis_a143935_c2

/-!
# A143935 and consecutive primes

Source: https://oeis.org/A143935
Credit: @thatoneguy006
Credit: T. D. Noe for the critical endpoint 127.

For fixed n and consecutive primes p < q, the exponents covered by p and
q overlap exactly when log(n)/log(n+1) ≤ log(p)/log(q). If the upper
endpoint has already reached q at K, this pair cannot obstruct any k ≥ K.
Thus one only has to test the last base before that happens. H4 is the
remaining prime-gap conjecture, with no variable real exponent.
-/

namespace OMA.R_oeis_a143935_c2_R1

open OMA.S_oeis_a143935_c2

/-- The obstruction to lowering K occurs at a single base, n = 15. -/
def H1 : Prop :=
  ∀ t : ℝ, t < Real.log 127 / Real.log 16 → ∃ k : ℝ, t ≤ k ∧
    113 < (15 : ℝ)^k ∧ (16 : ℝ)^k < 127

/-- A missed interval forces a strict gap in the exponent intervals. -/
def H2 : Prop :=
  ∀ (n : ℕ) (k : ℝ), 2 ≤ n → 1 ≤ k →
    (¬ ∃ r : ℕ, r.Prime ∧ (n : ℝ)^k ≤ r ∧ (r : ℝ) ≤ ((n : ℝ)+1)^k) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r : ℕ, p < r → r < q → ¬r.Prime) ∧
      ((n : ℝ)+1)^k < q ∧
      Real.log p / Real.log q < Real.log n / Real.log ((n : ℝ)+1)

/-- Monotonicity of the obstruction ratio, independent of prime gaps. -/
def H3 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → n ≤ d →
    Real.log n / Real.log ((n : ℝ)+1) ≤ Real.log d / Real.log ((d : ℝ)+1)

/-- One test per adjacent prime pair, at the largest relevant base. -/
def H4 : Prop :=
  let K := Real.log 127 / Real.log 16
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    ∀ d : ℕ, 2 ≤ d → ((d : ℝ)+1)^K < q → (q : ℝ) ≤ ((d : ℝ)+2)^K →
      Real.log d / Real.log ((d : ℝ)+1) ≤ Real.log p / Real.log q

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a143935_c2.main := by
  classical
  intro critical witness mono test
  let K := Real.log 127 / Real.log 16
  have hK : 1 ≤ K := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 16))).mpr
    rw [one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  constructor
  · intro k hk n hn
    have h1 : 1 ≤ k := hK.trans hk
    push_cast
    by_cases hn1 : n = 1
    · subst n
      refine ⟨2, Nat.prime_two, by norm_num, ?_⟩
      norm_num
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    have hn2 : 2 ≤ n := by omega
    by_contra miss
    obtain ⟨p, q, hp, hq, hpq, adj, high, gap⟩ := witness n k hn2 h1 miss
    have low : ((n : ℝ)+1)^K < q :=
      (Real.rpow_le_rpow_of_exponent_le (by simp) hk).trans_lt high
    have ex : ∃ m : ℕ, n ≤ m ∧ (q : ℝ) ≤ ((m : ℝ)+1)^K := by
      refine ⟨n+q, by omega, ?_⟩
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by simp; positivity) hK)
      rw [Real.rpow_one]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    let m := Nat.find ex
    obtain ⟨hm, hhigh⟩ := Nat.find_spec ex
    have hnm : n < m := lt_of_le_of_ne hm (by
      intro h
      exact low.not_ge (by rw [h]; exact hhigh))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    have hnd : n ≤ d := by omega
    have minimal : ((d : ℝ)+1)^K < q :=
      lt_of_not_ge fun h => Nat.find_min ex (show d < m by omega) ⟨hnd, h⟩
    change (q : ℝ) ≤ ((m : ℝ)+1)^K at hhigh
    rw [hd, Nat.cast_succ, add_assoc, one_add_one_eq_two] at hhigh
    exact gap.not_ge ((mono n d hn2 hnd).trans
      (test p q hp hq hpq adj d (hn2.trans hnd) minimal hhigh))
  · intro t ht
    by_contra! smaller
    obtain ⟨k, hk, lower, upper⟩ := critical t smaller
    obtain ⟨p, hp, hl, hu⟩ := ht k hk 15 (by decide)
    norm_num at hl hu
    have pl : 113 < p := by exact_mod_cast lower.trans_le hl
    have pu : p < 127 := by exact_mod_cast hu.trans_lt upper
    interval_cases p <;> norm_num at hp

end OMA.R_oeis_a143935_c2_R1
