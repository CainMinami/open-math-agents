import FormalConjectures.Wikipedia.PrimeTriplets

-- Reduction PrimeTriplets.prime_triplets.R3 of Prime Triplet Conjecture
-- Credit: @MonMothma1ABY

/-!
Prime triplets by pairing complementary divisors

For each factorization m = ab with a > b, weight the pair by log(a/b).
On squarefree m, U places the Möbius coefficient on b and V places it on a.
Set both sums to zero on the other inputs. Switching divisors gives V = μ(m) U,
and subtracting the sums recovers twice log m on primes and zero elsewhere.

Multiply three such differences and sum over [X, X²) with weight 1/n for both
middle shifts. The four estimates group the eight terms by how many times the
larger divisor carries the coefficient. Each estimate is one-sided. The last
one only needs to hold along an unbounded sequence. The exact finite identity
and the implication are proved below. All four estimates remain open.
-/

namespace OMA.R_PrimeTriplets_prime_triplets_R3

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- All three Möbius coefficients on the smaller divisors. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let U (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    T U U U > 24 * Real.log X

/-- Upper estimate summed over the three choices of one complementary divisor. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let U (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let V (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    (T V U U + T U V U + T U U V) ≤ 8 * Real.log X

/-- Lower estimate summed over the three choices of two complementary divisors. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let U (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let V (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    (T U V V + T V U V + T V V U) ≥ -(8 * Real.log X)

/-- The all-complementary upper bound is needed only for arbitrarily large scales. -/
def H4 : Prop :=
  ∀ M : ℕ, ∃ X ≥ M,
    let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
    let V (m : ℕ) := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
    T V V V ≤ 8 * Real.log X

lemma mob_sum_zero {m : ℕ} (hm : m ≠ 1) :
    (∑ d ∈ m.divisors, (moebius d : ℝ)) = 0 := by
  rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, if_neg hm, Int.cast_zero]

lemma no_power {m : ℕ} (hs : Squarefree m) (hc : ¬ m.Prime) : ¬IsPrimePow m := by
  intro h
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  have hk1 := (Nat.squarefree_pow_iff hp.ne_one hk.ne').mp hs
  exact hc (by simpa [hk1.2] using hp)

lemma complement_mu {m d : ℕ} (hs : Squarefree m) (hd : d ∣ m) :
    (moebius (m / d) : ℝ) = (moebius m : ℝ) * moebius d := by
  have hp := Nat.div_mul_cancel hd
  have hs' : Squarefree (m / d * d) := hp.symm ▸ hs
  have mu := isMultiplicative_moebius.map_mul_of_coprime (Nat.coprime_of_squarefree_mul hs')
  rw [hp] at mu
  rw [mu, Int.cast_mul, mul_assoc, ← pow_two, ← Int.cast_pow,
    moebius_sq_eq_one_of_squarefree (hs.squarefree_of_dvd hd), Int.cast_one, mul_one]

/-- Pair the two sides of the divisor sum by the involution d ↦ m / d. -/
lemma reflect_divisors {m : ℕ} (hs : Squarefree m) (f : ℕ → ℝ) :
    (moebius m : ℝ) * (∑ d ∈ m.divisors, (moebius d : ℝ) * f d) =
    ∑ d ∈ m.divisors, (moebius d : ℝ) * f (m / d) := by
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℝ) * f b),
    Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a : ℝ) * f b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [complement_mu hs (Nat.mem_divisors.mp hd).1, mul_assoc]

/-- The two positive parts reconstruct the full logarithmic divisor sum. -/
lemma half_log_identity {m : ℕ} (hm : 2 ≤ m) (hs : Squarefree m) :
    let A := ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
    A - (moebius m : ℝ) * A = 2 * vonMangoldt m := by
  let f (d : ℕ) := max (Real.log m - 2 * Real.log d) 0
  have hdiff (d : ℕ) (hd : d ∈ m.divisors) : f d - f (m / d) = Real.log m - 2 * Real.log d := by
    obtain ⟨hdm, hm0⟩ := Nat.mem_divisors.mp hd
    have hd0 := Nat.pos_of_dvd_of_pos hdm (by omega)
    dsimp [f]
    rw [Nat.cast_div hdm (by positivity), Real.log_div (by positivity) (by positivity)]
    rcases le_total (Real.log m) (2 * Real.log d) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  dsimp only
  rw [reflect_divisors hs f, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ d ∈ m.divisors, ((moebius d : ℝ) * Real.log m -
        2 * ((moebius d : ℝ) * Real.log d)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [← mul_sub, hdiff d hd]
      ring
    _ = _ := by
      have hlog : (∑ d ∈ m.divisors, (moebius d : ℝ) * Real.log d) = -vonMangoldt m :=
        sum_moebius_mul_log_eq
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        mob_sum_zero (by omega), hlog]
      ring

/-- The squarefree condition removes all proper prime powers. -/
lemma prime_detector {m : ℕ} (hm : 2 ≤ m) :
    let A := if Squarefree m then
        ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
      else 0
    A * (1 - (moebius m : ℝ)) = if m.Prime then 2 * Real.log m else 0 := by
  intro A
  by_cases hs : Squarefree m
  · have h : A - (moebius m : ℝ) * A = 2 * vonMangoldt m := by
      simpa only [A, if_pos hs] using half_log_identity hm hs
    rw [mul_sub, mul_one, mul_comm A, h]
    by_cases hp : m.Prime
    · rw [if_pos hp, vonMangoldt_apply_prime hp]
    · rw [if_neg hp, vonMangoldt_eq_zero_iff.mpr (no_power hs hp), mul_zero]
  · have hnp : ¬m.Prime := fun hp => hs hp.squarefree
    simp only [A, if_neg hs, if_neg hnp, zero_mul]

/-- The two coefficients on a squarefree input differ by the total Möbius sign. -/
lemma opposite_factor (m : ℕ) :
  let U (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  let V (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  V m = (moebius m : ℝ) * U m := by
  intro U V
  by_cases hs : Squarefree m
  · simp only [U, V, if_pos hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [complement_mu hs (Nat.mem_divisors.mp hd).1, mul_assoc]
  · simp only [U, V, if_neg hs, mul_zero]

/-- Algebra of three differences, keeping the orders of the complementary terms separate. -/
lemma expand_product (a b c u v w x : ℝ) :
    a * b * c / x - (u * b * c / x + a * v * c / x + a * b * w / x) +
      (a * v * w / x + u * b * w / x + u * v * c / x) - u * v * w / x =
      (a - u) * (b - v) * (c - w) / x := by
  ring

/-- Exact formula for any finite set of starts and middle shifts. -/
lemma triplet_identity (I : Finset (ℕ × ℕ)) (hI : ∀ i ∈ I, 2 ≤ i.1) :
  let U (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  let V (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
  T U U U - (T V U U + T U V U + T U U V) + (T U V V + T V U V + T V V U) - T V V V =
    8 * ∑ i ∈ I, if i.1.Prime ∧ (i.1 + i.2).Prime ∧ (i.1 + 6).Prime then
      Real.log i.1 * Real.log (i.1 + i.2 : ℕ) * Real.log (i.1 + 6 : ℕ) / i.1 else 0 := by
  intro U V T
  have hp (m : ℕ) (hm : 2 ≤ m) :
      U m - V m = if m.Prime then 2 * Real.log m else 0 := by
    have hv : V m = (moebius m : ℝ) * U m := opposite_factor m
    rw [hv, mul_comm]
    simpa only [mul_sub, mul_one] using prime_detector hm
  dsimp only [T]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := hI i hi
  rw [expand_product, hp i.1 h, hp (i.1 + i.2) (by omega), hp (i.1 + 6) (by omega)]
  split_ifs <;> first | ring1 | tauto

theorem main : H1 → H2 → H3 → H4 → type_of% @PrimeTriplets.prime_triplets := by
  rintro ⟨M₀, h₀⟩ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ h₃
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨X, hX, h₃⟩ := h₃ (M₀ + M₁ + M₂ + N + 2)
  specialize h₀ X (by omega)
  specialize h₁ X (by omega)
  specialize h₂ X (by omega)
  let I := (Finset.Ico X (X ^ 2)) ×ˢ ({2, 4} : Finset ℕ)
  let U (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius d : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  let V (m : ℕ) := if Squarefree m then
      ∑ d ∈ m.divisors, (moebius (m / d) : ℝ) * max (Real.log m - 2 * Real.log d) 0
    else 0
  let T (a b c : ℕ → ℝ) := ∑ i ∈ I, a i.1 * b (i.1 + i.2) * c (i.1 + 6) / i.1
  change T U U U > 24 * Real.log X at h₀
  change (T V U U + T U V U + T U U V) ≤ 8 * Real.log X at h₁
  change (T U V V + T V U V + T V V U) ≥ -(8 * Real.log X) at h₂
  change T V V V ≤ 8 * Real.log X at h₃
  have hI (i : ℕ × ℕ) (hi : i ∈ I) : X ≤ i.1 :=
    (Finset.mem_Ico.mp (Finset.mem_product.mp hi).1).1
  have hpos : 0 < T U U U - (T V U U + T U V U + T U U V) +
      (T U V V + T V U V + T V V U) - T V V V := by linarith only [h₀, h₁, h₂, h₃]
  have hid := triplet_identity I (fun i hi => le_trans (by omega : 2 ≤ X) (hI i hi))
  have hex : ∃ i ∈ I, i.1.Prime ∧ (i.1 + i.2).Prime ∧ (i.1 + 6).Prime := by
    by_contra! hnone
    have hz (i : ℕ × ℕ) (hi : i ∈ I) :
        ¬ (i.1.Prime ∧ (i.1 + i.2).Prime ∧ (i.1 + 6).Prime) := by
      rintro ⟨hp, hq, hr⟩
      exact hnone i hi hp hq hr
    apply (ne_of_gt hpos)
    apply hid.trans
    rw [Finset.sum_eq_zero (fun i hi => if_neg (hz i hi)), mul_zero]
  obtain ⟨⟨n, d⟩, hi, hp, hq, hr⟩ := hex
  have hn : X ≤ n := hI (n, d) hi
  have hd : d ∈ ({2, 4} : Finset ℕ) := (Finset.mem_product.mp hi).2
  refine ⟨n, ⟨Nat.prime_iff.mp hp, ?_, Nat.prime_iff.mp hr⟩, by omega⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl
  · exact Or.inl (Nat.prime_iff.mp hq)
  · exact Or.inr (Nat.prime_iff.mp hq)

end OMA.R_PrimeTriplets_prime_triplets_R3
