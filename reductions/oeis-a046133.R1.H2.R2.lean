import OMAReductions.R_oeis_a046133_R1

-- Reduction oeis-a046133.R1.H2.R2 of step oeis-a046133.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a046133_R1_H2_R2

/-!
Write X = t^5 and n = p + 12. On X < n ≤ 2X with p prime, use the weight log p.
A truncated Möbius convolution separates the Mangoldt weight of n from products
n = k m with both factors large. Only a one-sided estimate is needed in each range.

The coefficients a agree with Möbius up to t. For t < d ≤ 5t they take the
constant value -c. The ratio defining c cancels the positive part of the sum of
μ(d)/φ(d) over d ≤ t coprime to 6. This correction also has a useful sign when
t < m ≤ 5t, since every proper divisor of such a cofactor of n is at most t.

The estimates leave at least X / 8 of weighted Mangoldt mass. The contribution
of all nonprime n is strictly smaller for sufficiently large t.
-/

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction

/-- Type I estimate. The inner sum subtracts the contributions of prime powers up to t.
The progression moduli in this term are at most 5t². -/
def H1 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let s := (Ioc (t^5) (2 * t^5)).filter (fun n => (n - 12).Prime)
    let w := fun n : ℕ => Real.log ↑(n - 12)
    let c : ℝ := max 0 ((∑ d ∈ Icc 1 t with Nat.Coprime d 6, (moebius d : ℝ) / d.totient) /
      ∑ d ∈ Ioc t (5 * t) with Nat.Coprime d 6, (1 : ℝ) / d.totient)
    let a := fun d : ℕ => if d ≤ t then (moebius d : ℝ) else if d ≤ 5 * t then -c else 0
    5 * (t : ℝ)^5 / 2 ≤ ∑ n ∈ s, w n * ∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
      ∑ k ∈ (n / d).divisors, if k ≤ t then Λ k else 0)

/-- On the short cofactor interval it suffices to bound a single Möbius twist.
The variables in B are (k, m) with k > t² and m > t. -/
def H2 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let s := (Ioc (t^5) (2 * t^5)).filter (fun n => (n - 12).Prime)
    let w := fun n : ℕ => Real.log ↑(n - 12)
    let B := (Ioc (t^2) (2 * t^5) ×ˢ Ioc t (2 * t^5)).filter (fun z => z.1 * z.2 ∈ s)
    (∑ z ∈ B with z.2 ≤ 5 * t, w (z.1 * z.2) * (Λ z.1 * -(moebius z.2 : ℝ))) ≤ 5 * (t : ℝ)^5 / 4

/-- A signed bilinear upper bound on an unbounded set of scales.
Here 5t < m < 2t³ and both factors of k * m grow. -/
def H3 : Prop :=
  ∃ᶠ t : ℕ in atTop,
    let s := (Ioc (t^5) (2 * t^5)).filter (fun n => (n - 12).Prime)
    let w := fun n : ℕ => Real.log ↑(n - 12)
    let B := (Ioc (t^2) (2 * t^5) ×ˢ Ioc t (2 * t^5)).filter (fun z => z.1 * z.2 ∈ s)
    let c : ℝ := max 0 ((∑ d ∈ Icc 1 t with Nat.Coprime d 6, (moebius d : ℝ) / d.totient) /
      ∑ d ∈ Ioc t (5 * t) with Nat.Coprime d 6, (1 : ℝ) / d.totient)
    let a := fun d : ℕ => if d ≤ t then (moebius d : ℝ) else if d ≤ 5 * t then -c else 0
    (∑ z ∈ B with 5 * t < z.2, w (z.1 * z.2) * (Λ z.1 * ∑ d ∈ z.2.divisors, a d)) ≤ (t : ℝ)^5

/-- Intermediate prime powers give a progression sum with moduli d * k ≤ 5t³. -/
def H4 : Prop :=
  ∀ᶠ t : ℕ in atTop,
    let s := (Ioc (t^5) (2 * t^5)).filter (fun n => (n - 12).Prime)
    let w := fun n : ℕ => Real.log ↑(n - 12)
    let c : ℝ := max 0 ((∑ d ∈ Icc 1 t with Nat.Coprime d 6, (moebius d : ℝ) / d.totient) /
      ∑ d ∈ Ioc t (5 * t) with Nat.Coprime d 6, (1 : ℝ) / d.totient)
    let a := fun d : ℕ => if d ≤ t then (moebius d : ℝ) else if d ≤ 5 * t then -c else 0
    (∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t (t^2), Λ k * ∑ n ∈ s with d * k ∣ n, w n) ≤ (t : ℝ)^5 / 8

/-- The convolution with the constant function is supported only at 1 up to t. -/
lemma small_divisor_sum {t m : ℕ} (a : ℕ → ℝ)
    (ha : ∀ d ≤ t, a d = (moebius d : ℝ)) (hm : 0 < m) (hmt : m ≤ t) :
    (∑ d ∈ m.divisors, a d) = if m = 1 then 1 else 0 := by
  have h : (((moebius : ArithmeticFunction ℝ) * (zeta : ArithmeticFunction ℝ)) m) =
      (1 : ArithmeticFunction ℝ) m := by rw [coe_moebius_mul_coe_zeta]
  rw [coe_mul_zeta_apply, one_apply] at h
  refine (sum_congr rfl ?_).trans h
  intro d hd
  rw [ha d ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)).trans hmt)]
  rfl

/-- Interchange the two divisor sums by associativity of Dirichlet convolution. -/
lemma switch_sums (t n : ℕ) (u : ℕ → ℝ) (hu : u 0 = 0) :
    (∑ dm ∈ n.divisorsAntidiagonal, u dm.1 *
      (Real.log dm.2 - ∑ k ∈ dm.2.divisors, if k ≤ t then Λ k else 0)) =
    ∑ km ∈ n.divisorsAntidiagonal, (if t < km.1 then Λ km.1 else 0) *
      (∑ d ∈ km.2.divisors, u d) := by
  let a : ArithmeticFunction ℝ := ⟨u, hu⟩
  let b : ArithmeticFunction ℝ := ⟨fun k => if t < k then Λ k else 0, by simp⟩
  have hb (x : ℕ) : Real.log x - (∑ k ∈ x.divisors, if k ≤ t then Λ k else 0) =
      (b * (zeta : ArithmeticFunction ℝ)) x := by
    rw [coe_mul_zeta_apply, ← vonMangoldt_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    change Λ k - _ = if t < k then Λ k else 0
    split_ifs <;> first | omega | simp
  simp_rw [hb]
  change (∑ dm ∈ n.divisorsAntidiagonal, a dm.1 * (b * (zeta : ArithmeticFunction ℝ)) dm.2) = _
  rw [← ArithmeticFunction.mul_apply, mul_left_comm, ArithmeticFunction.mul_apply]
  simp_rw [coe_mul_zeta_apply]
  rfl

/-- The term with m = 1 supplies Λ n. The terms with 1 < m ≤ t vanish. -/
lemma isolate_one {t l n : ℕ} (ht : 1 ≤ t) (hn : l < n)
    (a : ℕ → ℝ) (ha : ∀ d ≤ t, a d = (moebius d : ℝ)) :
    (∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
      ∑ k ∈ (n / d).divisors, if k ≤ l then Λ k else 0)) =
    Λ n + ∑ km ∈ n.divisorsAntidiagonal,
      if l < km.1 ∧ t < km.2 then Λ km.1 * (∑ d ∈ km.2.divisors, a d) else 0 := by
  have h0 : a 0 = 0 := by rw [ha 0 (Nat.zero_le _)]; simp
  rw [← Nat.sum_divisorsAntidiagonal (fun d m => a d * (Real.log m -
    ∑ k ∈ m.divisors, if k ≤ l then Λ k else 0)), switch_sums l n a h0]
  have hmem : (n, 1) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr
    ⟨by simp, by omega⟩
  conv_rhs => lhs; rw [← Finset.sum_ite_eq' n.divisorsAntidiagonal (n, 1)
    (fun z => Λ z.1) |>.trans (if_pos hmem)]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨k, m⟩ h
  obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp h
  change k * m = n at hprod
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hprod; omega)
  by_cases h1 : m = 1
  · subst m
    simp only [mul_one] at hprod
    subst k
    simp [hn, ha 1 ht, not_lt.mpr ht]
  · have hne : (k, m) ≠ (n, 1) := by simp [h1]
    rw [if_neg hne, zero_add]
    by_cases hmt : m ≤ t
    · simp [small_divisor_sum a ha hm hmt, h1, not_lt.mpr hmt]
    · simp [lt_of_not_ge hmt, ite_mul]

/-- Group the remaining factorizations by their product, with both cutoffs strict. -/
lemma group_products {t l y : ℕ} (s : Finset ℕ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ y) (w : ℕ → ℝ) (f : ℕ × ℕ → ℝ) :
    (∑ n ∈ s, w n * ∑ z ∈ n.divisorsAntidiagonal,
      if l < z.1 ∧ t < z.2 then f z else 0) =
    ∑ z ∈ (Ioc l y ×ˢ Ioc t y) with z.1 * z.2 ∈ s, w (z.1 * z.2) * f z := by
  let B := (Ioc l y ×ˢ Ioc t y).filter (fun z => z.1 * z.2 ∈ s)
  have hB : ∀ z ∈ B, z.1 * z.2 ∈ s := fun z hz => (mem_filter.mp hz).2
  rw [← sum_fiberwise_of_maps_to (g := fun z : ℕ × ℕ => z.1 * z.2) hB]
  refine sum_congr rfl ?_
  intro n hn
  obtain ⟨hpos, hle⟩ := hs n hn
  have hf : (B.filter fun z => z.1 * z.2 = n) =
      n.divisorsAntidiagonal.filter (fun z => l < z.1 ∧ t < z.2) := by
    ext ⟨k, m⟩
    simp only [B, mem_filter, mem_product, mem_Ioc, Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨⟨hk,_⟩,⟨hm,_⟩⟩,_⟩, he⟩
      exact ⟨⟨he, hpos.ne'⟩, hk, hm⟩
    · rintro ⟨⟨he,_⟩, hk, hm⟩
      have hkm : k * m ≤ y := he.le.trans hle
      exact ⟨⟨⟨⟨hk, (Nat.le_mul_of_pos_right k (by omega : 0 < m)).trans hkm⟩,
        hm, (Nat.le_mul_of_pos_left m (by omega : 0 < k)).trans hkm⟩, he.symm ▸ hn⟩, he⟩
  rw [← sum_filter, ← hf, Finset.mul_sum]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

/-- Charge every nonprime endpoint to the difference of the two Chebyshev functions. -/
lemma nonprime_bound {y : ℕ} (hy : 1 ≤ y) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 12 < n ∧ n ≤ y ∧ ¬ n.Prime) :
    (∑ n ∈ s, Real.log ↑(n - 12) * Λ n) ≤
      Real.log y * (2 * Real.sqrt y * Real.log y) := by
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hb := Chebyshev.psi_sub_theta_le hy'
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hb
  calc
    _ ≤ ∑ n ∈ s, Real.log y * Λ n := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨hn1, hn2,_⟩ := hs n hn
      apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
      apply Real.log_le_log
      · exact_mod_cast (by omega : 0 < n - 12)
      · exact_mod_cast (by omega : n - 12 ≤ y)
    _ = Real.log y * ∑ n ∈ s, Λ n := (Finset.mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hy')
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => vonMangoldt_nonneg)) hb
      intro n hn
      obtain ⟨hn1, hn2, hn3⟩ := hs n hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hn2⟩, hn3⟩

/-- A common divisor of n and 12 also divides the prime n - 12. -/
lemma factor_gap {n u : ℕ} (hn : 16 < n) (hp : (n - 12).Prime) (hu : u ∣ n)
    (h : 1 < u) : 5 ≤ u := by
  by_contra! hu5
  have hd : u ∣ 12 := by interval_cases u <;> decide
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_sub hu hd) with he|he <;> omega

/-- Only the divisor m itself can see the change from μ to the constant coefficient. -/
lemma band_sum {n m t : ℕ} {c : ℝ} (a : ℕ → ℝ)
    (ha : ∀ d ≤ t, a d = (moebius d : ℝ))
    (hb : ∀ d, t < d → d ≤ 5 * t → a d = -c)
    (ht : 1 ≤ t) (hn : 16 < n) (hp : (n - 12).Prime)
    (hm : m ∣ n) (hlo : t < m) (hhi : m ≤ 5 * t) :
    (∑ d ∈ m.divisors, a d) = -(moebius m : ℝ) - c := by
  have hm0 : 0 < m := by omega
  have hm1 : m ≠ 1 := (lt_of_le_of_lt ht hlo).ne'
  have hsum := small_divisor_sum (t := m) (fun d => (moebius d : ℝ))
    (fun _ _ => rfl) hm0 le_rfl
  rw [if_neg hm1] at hsum
  have hdiff : ∑ d ∈ m.divisors, (a d - (moebius d : ℝ)) = -c - (moebius m : ℝ) := by
    rw [sum_eq_single_of_mem m (Nat.mem_divisors.mpr ⟨dvd_refl m, hm0.ne'⟩), hb m hlo hhi]
    intro d hd hne
    obtain ⟨u, hu⟩ := Nat.dvd_of_mem_divisors hd
    have hu1 : 1 < u := by
      by_contra! h
      interval_cases u <;> simp_all
    have hum : u ∣ m := ⟨d, hu.trans (mul_comm d u)⟩
    have h5 := factor_gap hn hp (dvd_trans hum hm) hu1
    have hdt : d ≤ t := by
      have hmul := Nat.mul_le_mul_left d h5
      omega
    rw [ha d hdt, sub_self]
  rw [sum_sub_distrib, hsum, sub_zero] at hdiff
  rw [hdiff]
  ring

/-- An explicit sufficient threshold for the prime-power error. -/
lemma log_error {x : ℝ} (hx : 1000000 ≤ x) :
    Real.log (2 * x^5) * (2 * Real.sqrt (2 * x^5) * Real.log (2 * x^5)) < x^5 / 8 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h2 : 1 ≤ 2 * x^5 := by
    have := one_le_pow₀ hx1 (n := 5)
    linarith
  have hl : Real.log (2 * x^5) ≤ 6 * x := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos hx0, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)]
  have hs : Real.sqrt (2 * x^5) < x^3 / 600 := by
    have he : (Real.sqrt (2 * x^5))^2 < (x^3 / 600)^2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hx (show 0 ≤ x^5 by positivity),
        show 0 < x^5 by positivity]
    nlinarith [Real.sqrt_nonneg (2 * x^5), show 0 < x^3 by positivity]
  calc
    _ ≤ (6 * x) * (2 * (x^3/600) * (6 * x)) := by
      have := Real.log_nonneg h2
      gcongr
    _ < x^5 / 8 := by linarith [show 0 < x^5 by positivity]

/-- Expose the intermediate prime powers as congruence conditions on n. -/
lemma limited_divisors (t l n d : ℕ) (htl : t ≤ l) (hn : 0 < n) (hd : d ∣ n) :
    (∑ k ∈ (n/d).divisors, if k ≤ t then Λ k else 0) +
      (∑ k ∈ Ioc t l, if d * k ∣ n then Λ k else 0) =
    (∑ k ∈ (n/d).divisors, if k ≤ l then Λ k else 0) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hn
  have hn0 : n/d ≠ 0 := by
    intro h
    have := Nat.mul_div_cancel' hd
    rw [h, mul_zero] at this
    omega
  have eq : ((Ioc t l).filter fun k => d * k ∣ n) =
      (n/d).divisors.filter (fun k => t < k ∧ k ≤ l) := by
    ext k
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · rintro ⟨h, u, hu⟩
      refine ⟨⟨⟨u, ?_⟩, hn0⟩, h⟩
      rw [hu, mul_assoc, Nat.mul_div_cancel_left _ hd0]
    · rintro ⟨⟨⟨u, hu⟩,_⟩, h⟩
      exact ⟨h, u, by rw [mul_assoc, ← hu, Nat.mul_div_cancel' hd]⟩
  rw [← sum_filter (fun k => d * k ∣ n), eq, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro k _
  split_ifs <;> first | omega | simp

lemma progression_sum {t l n : ℕ} (htl : t ≤ l) (hn : 0 < n) (a : ℕ → ℝ)
    (hzero : ∀ d, 5 * t < d → a d = 0) :
    (∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
      ∑ k ∈ (n / d).divisors, if k ≤ t then Λ k else 0)) =
    (∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
      ∑ k ∈ (n / d).divisors, if k ≤ l then Λ k else 0)) +
    ∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l, if d * k ∣ n then Λ k else 0 := by
  have hs : (∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l, if d * k ∣ n then Λ k else 0) =
      ∑ d ∈ n.divisors, a d * ∑ k ∈ Ioc t l, if d * k ∣ n then Λ k else 0 := by
    have he : ((Icc 1 (5 * t)).filter fun d => d ∣ n) =
        n.divisors.filter (fun d => d ≤ 5 * t) := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2, hn.ne'⟩, h.1.2⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn, h.2⟩, h.1.1⟩⟩
    refine (sum_subset (filter_subset (fun d => d ∣ n) (Icc 1 (5 * t))) ?_).symm.trans ?_
    · intro d h hd
      have hnd : ¬ d ∣ n := fun H => hd (mem_filter.mpr ⟨h, H⟩)
      have hk (k : ℕ) : ¬ d * k ∣ n := fun H => hnd (dvd_trans (dvd_mul_right d k) H)
      simp [hk]
    · rw [he]
      apply sum_subset (filter_subset _ _)
      intro d hd hdt
      have hbig : 5 * t < d := lt_of_not_ge (fun h => hdt (mem_filter.mpr ⟨hd, h⟩))
      rw [hzero d hbig, zero_mul]
  rw [hs, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro d hd
  rw [← limited_divisors t l n d htl hn (Nat.dvd_of_mem_divisors hd)]
  ring

/-- Collect all n in the progression modulo d * k before applying the bound. -/
lemma interchange_AP (s : Finset ℕ) (t l : ℕ) (a w : ℕ → ℝ) :
    (∑ n ∈ s, w n * ∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l,
      if d * k ∣ n then Λ k else 0) =
    ∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l, Λ k * ∑ n ∈ s with d * k ∣ n, w n := by
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro d _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro n _
  by_cases h : d * k ∣ n <;> simp [h]
  ring

/-- Drop the nonpositive correction on the short interval of cofactors. -/
lemma two_ranges {t l y : ℕ} {c : ℝ} (ht : 1 ≤ t) (hc : 0 ≤ c)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 16 < n ∧ n ≤ y ∧ (n - 12).Prime)
    (a : ℕ → ℝ) (ha : ∀ d ≤ t, a d = (moebius d : ℝ))
    (hb : ∀ d, t < d → d ≤ 5 * t → a d = -c) :
    let B := (Ioc l y ×ˢ Ioc t y).filter (fun z => z.1 * z.2 ∈ s)
    (∑ z ∈ B, Real.log ↑(z.1 * z.2 - 12) * (Λ z.1 * ∑ d ∈ z.2.divisors, a d)) ≤
    (∑ z ∈ B with z.2 ≤ 5 * t, Real.log ↑(z.1 * z.2 - 12) * (Λ z.1 * -(moebius z.2 : ℝ))) +
    ∑ z ∈ B with 5 * t < z.2, Real.log ↑(z.1 * z.2 - 12) * (Λ z.1 * ∑ d ∈ z.2.divisors, a d) := by
  intro B
  rw [sum_filter (s := B) (fun z => z.2 ≤ 5 * t), sum_filter (s := B) (fun z => 5 * t < z.2),
    ← sum_add_distrib]
  refine sum_le_sum ?_
  intro z hz
  obtain ⟨hbox, hn⟩ := mem_filter.mp hz
  have hm := (mem_Ioc.mp (mem_product.mp hbox).2).1
  obtain ⟨hn1,_, hp⟩ := hs _ hn
  by_cases h : z.2 ≤ 5 * t
  · rw [if_pos h, if_neg (not_lt.mpr h), add_zero,
      band_sum a ha hb ht hn1 hp (dvd_mul_left _ _) hm h]
    have hw : 0 ≤ Real.log ↑(z.1 * z.2 - 12) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z.1 * z.2 - 12))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_self _ hc) vonMangoldt_nonneg) hw
  · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]

/-- Combine the four estimates on one scale before taking the unbounded limit. -/
lemma lower_bound {t l y : ℕ} {c X : ℝ} (ht : 1 ≤ t) (htl : t ≤ l) (hc : 0 ≤ c)
    (s : Finset ℕ) (hs : ∀ n ∈ s, 16 < n ∧ n ≤ y ∧ (n - 12).Prime) (hl : ∀ n ∈ s, l < n)
    (a : ℕ → ℝ) (ha : ∀ d ≤ t, a d = (moebius d : ℝ))
    (hb : ∀ d, t < d → d ≤ 5 * t → a d = -c)
    (hz : ∀ d, 5 * t < d → a d = 0) :
    let w := fun n : ℕ => Real.log ↑(n - 12)
    let B := (Ioc l y ×ˢ Ioc t y).filter (fun z => z.1 * z.2 ∈ s)
    5 * X / 2 ≤ (∑ n ∈ s, w n * ∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
      ∑ k ∈ (n / d).divisors, if k ≤ t then Λ k else 0)) →
    (∑ z ∈ B with z.2 ≤ 5 * t, w (z.1 * z.2) * (Λ z.1 * -(moebius z.2 : ℝ))) ≤ 5 * X / 4 →
    (∑ z ∈ B with 5 * t < z.2, w (z.1 * z.2) * (Λ z.1 * ∑ d ∈ z.2.divisors, a d)) ≤ X →
    (∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l, Λ k * ∑ n ∈ s with d * k ∣ n, w n) ≤ X / 8 →
    X / 8 ≤ ∑ n ∈ s, w n * Λ n := by
  intro w B hI hnear hfar hAP
  let f := fun z : ℕ × ℕ => Λ z.1 * ∑ d ∈ z.2.divisors, a d
  have hs' : ∀ n ∈ s, 0 < n ∧ n ≤ y := by
    intro n hn
    obtain ⟨h1, h2,_⟩ := hs n hn
    exact ⟨by omega, h2⟩
  have hparts :
      (∑ n ∈ s, w n * ∑ d ∈ n.divisors, a d * (Real.log ↑(n / d) -
        ∑ k ∈ (n / d).divisors, if k ≤ t then Λ k else 0)) =
      ((∑ n ∈ s, w n * Λ n) + ∑ z ∈ B, w (z.1 * z.2) * f z) +
      ∑ d ∈ Icc 1 (5 * t), a d * ∑ k ∈ Ioc t l, Λ k * ∑ n ∈ s with d * k ∣ n, w n := by
    rw [← interchange_AP s t l a w, ← group_products (t := t) (l := l) s hs' w f,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro n hn
    rw [progression_sum htl (hs' n hn).1 a hz, isolate_one ht (hl n hn) a ha,
      mul_add, mul_add]
  have he : (∑ z ∈ B, w (z.1 * z.2) * f z) ≤ 5 * X / 4 + X :=
    (two_ranges (l := l) ht hc s hs a ha hb).trans (add_le_add hnear hfar)
  linarith only [hI, hparts, hAP, he]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a046133_R1.H2 := by
  intro h1 h2 h3 h4 M _
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  obtain ⟨t, ⟨⟨⟨hfar, hI⟩, hnear⟩, hAP⟩, ht⟩ :=
    ((((h3.and_eventually h1).and_eventually h2).and_eventually h4).and_eventually
      (eventually_ge_atTop (M + 1000000))).exists
  let s := (Ioc (t^5) (2 * t^5)).filter (fun n => (n - 12).Prime)
  let w := fun n : ℕ => Real.log ↑(n - 12)
  let c : ℝ := max 0 ((∑ d ∈ Icc 1 t with Nat.Coprime d 6, (moebius d : ℝ) / d.totient) /
    ∑ d ∈ Ioc t (5 * t) with Nat.Coprime d 6, (1 : ℝ) / d.totient)
  let a := fun d : ℕ => if d ≤ t then (moebius d : ℝ) else if d ≤ 5 * t then -c else 0
  have ht1 : 1 ≤ t := by omega
  have ht2 : t ≤ t^2 := by nlinarith
  have ht5 : t^2 ≤ t^5 := Nat.pow_le_pow_right ht1 (by decide)
  have hs : ∀ n ∈ s, 16 < n ∧ n ≤ 2 * t^5 ∧ (n - 12).Prime := by
    intro n hn
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp h
    exact ⟨by omega, hhi, hp⟩
  have hl : ∀ n ∈ s, t^2 < n := fun n hn =>
    lt_of_le_of_lt ht5 (mem_Ioc.mp (mem_filter.mp hn).1).1
  have hmain : (t : ℝ)^5 / 8 ≤ ∑ n ∈ s, w n * Λ n := by
    apply lower_bound (l := t^2) (c := c) ht1 ht2 (le_max_left _ _) s hs hl a
    · intro d hd
      simp [a, hd]
    · intro d hd h5
      simp [a, not_le.mpr hd, h5]
    · intro d h5
      simp [a, not_le.mpr h5, show ¬d ≤ t by omega]
    · exact hI
    · exact hnear
    · exact hfar
    · exact hAP
  by_contra hno
  have hs' : ∀ n ∈ s, 12 < n ∧ n ≤ 2 * t^5 ∧ ¬ n.Prime := by
    intro n hn
    obtain ⟨hlo, hhi, hp⟩ := hs n hn
    refine ⟨by omega, hhi, ?_⟩
    intro hn'
    have hn2 := hl n hn
    exact hno ⟨n - 12, by omega, hp, by rwa [Nat.sub_add_cancel (by omega : 12 ≤ n)]⟩
  have hb := nonprime_bound (by omega : 1 ≤ 2 * t^5) s hs'
  push_cast at hb
  have herr := log_error (x := (t : ℝ)) (by exact_mod_cast (by omega : 1000000 ≤ t))
  exact (not_lt_of_ge hmain) (hb.trans_lt herr)

end OMA.R_oeis_a046133_R1_H2_R2
