import OMAStatements.S_oeis_a391668_c2

-- Reduction oeis-a391668-c2.R1 of A391668: Table read by antidiagonals. T(n,k) is the least number coprime to all numbers in [n+1, n+k].
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a391668_c2_R1

open Finset Filter Nat
open OMA.S_oeis_a391668_c2

/- The old list at p consists of all positive starts whose k shifts cover
every prime below p. Let a be the head of this list. Imposing p as well
moves the head to b. We separate the rank of b from the spacing of the
old list. Both estimates below allow exceptional primes. -/

-- Prime number theorem in the Chebyshev theta formulation.
def H1 : Prop :=
  Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)

-- In the old list, the rank R of the first start also covering p
-- should exceed p^(1-1/r) outside a set of primes of relative density zero.
def H2 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 3 ≤ r →
    let m := fun y => sInf {a : ℕ | 0 < a ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (a + i)}
    let C := fun (p t : ℕ) => (Icc 1 t).filter fun x => primorial (p - 1) ∣ ∏ i ∈ Icc 1 k, (x + i)
    let R := fun p : ℕ => (C p (m p)).card
    ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in atTop,
      (((primesLE y).filter fun p => R p ^ r ≤ p ^ (r-1)).card : ℝ) *
        Real.log y ≤ δ * (y : ℝ)

-- Among old starts up to a times p^(1-2/r), there should be at most
-- p^(1-1/r) outside a set of primes of relative density zero.
-- This count uses no divisibility condition at the new prime.
def H3 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 3 ≤ r →
    let m := fun y => sInf {a : ℕ | 0 < a ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (a + i)}
    let C := fun (p t : ℕ) => (Icc 1 t).filter fun x => primorial (p - 1) ∣ ∏ i ∈ Icc 1 k, (x + i)
    let D := fun p : ℕ =>
      ((C p (p * m (p-1))).filter fun x => x^r ≤ p^(r-2) * m (p-1)^r).card
    ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in atTop,
      (((primesLE y).filter fun p => p ^ (r-1) < D p ^ r).card : ℝ) *
        Real.log y ≤ δ * (y : ℝ)

lemma covered {n k p : ℕ} (hp : Nat.Prime p) (hpT : p < T n k) :
    ∃ i ∈ Icc 1 k, p ∣ n + i := by
  by_contra! hn
  apply hpT.not_ge
  apply Nat.sInf_le
  refine ⟨hp.two_le, ?_⟩
  intro j hj
  obtain ⟨a,b⟩ := mem_Icc.mp hj
  apply hp.coprime_iff_not_dvd.mpr
  simpa [Nat.add_sub_of_le (show n ≤ j by omega)] using
    hn (j-n) (mem_Icc.mpr (by omega))

lemma min_spec {k : ℕ} (hk : 2 ≤ k) (y : ℕ) :
    let a := sInf {m : ℕ | 0 < m ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (m + i)}
    0 < a ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (a + i) := by
  refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (m + i)}) ?_
  have hy := primorial_pos y
  refine ⟨2 * primorial y - 1, by omega, ?_⟩
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun i => 2 * primorial y - 1 + i)
    (show 1 ∈ Icc 1 k from mem_Icc.mpr (by omega)))
  rw [Nat.sub_add_cancel (by omega)]
  exact dvd_mul_left _ _

lemma min_mono {k : ℕ} (hk : 2 ≤ k) :
    Monotone (fun y => sInf {m : ℕ | 0 < m ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (m + i)}) := by
  intro y z hyz
  exact Nat.sInf_le ⟨(min_spec hk z).1,
    (primorial_dvd_primorial hyz).trans (min_spec hk z).2⟩

lemma bound_min {k n y : ℕ} (hn : 0 < n) (h : y < T n k) :
    sInf {m : ℕ | 0 < m ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (m + i)} ≤ n := by
  apply Nat.sInf_le
  refine ⟨hn, ?_⟩
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_primes_dvd _ (fun p hp => (mem_primesLE.mp hp).2.prime)
  intro p hp
  obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
  obtain ⟨i,hi,d⟩ := covered hp (lt_of_le_of_lt hle h)
  exact dvd_trans d (dvd_prod_of_mem (fun i => n + i) hi)

-- If b were inside the short interval, its whole initial segment of the
-- old list would be counted there, forcing R ≤ D.
lemma jump (P : ℕ → Prop) [DecidablePred P] {a b p r : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hp : Nat.Prime p) (hr : 3 ≤ r) :
    let C := fun t => (Icc 1 t).filter P
    let R := (C b).card
    let D := ((C (p * a)).filter fun x => x^r ≤ p^(r-2) * a^r).card
    ¬ R ^ r ≤ p ^ (r-1) → ¬ p ^ (r-1) < D ^ r →
    (1 - 2 / (r : ℝ)) * Real.log p ≤ Real.log b - Real.log a := by
  intro C R D hR hD
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hpp := hp.pos
  have hg : p^(r-2) * a^r < b^r := by
    by_contra! h
    have hle : b ≤ p * a := by
      apply (Nat.pow_le_pow_iff_left (by omega : r ≠ 0)).mp
      rw [mul_pow]
      exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpp (Nat.sub_le _ _)))
    have hsub : C b ⊆ (C (p*a)).filter (fun x => x^r ≤ p^(r-2) * a^r) := by
      intro x hx
      obtain ⟨hi,hP⟩ := mem_filter.mp hx
      obtain ⟨l,u⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u.trans hle⟩,hP⟩,
        (Nat.pow_le_pow_left u r).trans h⟩
    have hc : R ≤ D := card_le_card hsub
    exact hR ((Nat.pow_le_pow_left hc r).trans (le_of_not_gt hD))
  have hreal : (p : ℝ)^(r-2) * (a : ℝ)^r ≤ (b : ℝ)^r := by exact_mod_cast hg.le
  have hl := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_ofNat] at hl
  have hrp : 0 < (r : ℝ) := by positivity
  field_simp
  linarith

lemma telescope (m : ℕ → ℕ) (hm : Monotone m) (hpos : ∀ y, 0 < m y)
    (f : ℕ → ℝ)
    (h : ∀ p : ℕ, Nat.Prime p → f p ≤ Real.log (m p : ℝ) - Real.log (m (p-1) : ℝ))
    (y : ℕ) : ∑ p ∈ primesLE y, f p ≤ Real.log (m y : ℝ) := by
  induction y with
  | zero =>
    rw [primesLE_zero, sum_empty]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m 0 from hpos 0))
  | succ y ih =>
    rw [primesLE_succ]
    split
    next hpr =>
      have hnot : y+1 ∉ primesLE y := fun hy => (Nat.not_succ_le_self y) (mem_primesLE.mp hy).1
      rw [sum_insert hnot]
      have h' := h _ hpr
      rw [Nat.add_sub_cancel] at h'
      linarith
    next =>
      exact ih.trans (Real.log_le_log (by exact_mod_cast hpos y)
        (by exact_mod_cast hm (Nat.le_succ y)))

lemma loss_bound (B : ℕ → Prop) [DecidablePred B] (y : ℕ) :
    (∑ p ∈ primesLE y, if B p then Real.log p else 0) ≤
      (((primesLE y).filter B).card : ℝ) * Real.log y := by
  rw [← sum_filter, ← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro p hp
  obtain ⟨hle,hpr⟩ := mem_primesLE.mp (mem_filter.mp hp).1
  exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hle)

lemma remove_exceptions (m : ℕ → ℕ) (hm : Monotone m) (hpos : ∀ y, 0 < m y)
    (A B : ℕ → Prop) [DecidablePred A] [DecidablePred B] (c : ℝ) (hc : c ≤ 1)
    (h : ∀ p : ℕ, Nat.Prime p → ¬ A p → ¬ B p →
      c * Real.log p ≤ Real.log (m p : ℝ) - Real.log (m (p-1) : ℝ)) (y : ℕ) :
    c * (∑ p ∈ primesLE y, Real.log p) -
      (((primesLE y).filter A).card : ℝ) * Real.log y -
      (((primesLE y).filter B).card : ℝ) * Real.log y ≤ Real.log (m y : ℝ) := by
  refine le_trans (sub_le_sub (sub_le_sub (le_refl _) (loss_bound A y)) (loss_bound B y)) ?_
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply telescope m hm hpos
  intro p hp
  have h0 : 0 ≤ Real.log (m p : ℝ) - Real.log (m (p-1) : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hpos (p-1))
      (by exact_mod_cast hm (Nat.sub_le p 1)))
  have hn := Real.log_natCast_nonneg p
  have hu : c * Real.log p ≤ Real.log p := mul_le_of_le_one_left hn hc
  by_cases ha : A p
  · rw [if_pos ha]
    split <;> linarith
  rw [if_neg ha]
  by_cases hb : B p
  · rw [if_pos hb]
    linarith
  rw [if_neg hb, sub_zero, sub_zero]
  exact h p hp ha hb

-- Thus either type of exception costs at most log p. Sum over successive
-- prime cuts, including composite indices by monotonicity.
lemma density_bound {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (y : ℕ) :
    let m := fun y => sInf {a : ℕ | 0 < a ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (a + i)}
    let C := fun (p t : ℕ) => (Icc 1 t).filter fun x => primorial (p - 1) ∣ ∏ i ∈ Icc 1 k, (x + i)
    let R := fun p : ℕ => (C p (m p)).card
    let D := fun p : ℕ =>
      ((C p (p * m (p-1))).filter fun x => x^r ≤ p^(r-2) * m (p-1)^r).card
    (1 - 2 / (r : ℝ)) * (∑ p ∈ primesLE y, Real.log p) -
      (((primesLE y).filter fun p => R p ^ r ≤ p ^ (r-1)).card : ℝ) * Real.log y -
      (((primesLE y).filter fun p => p ^ (r-1) < D p ^ r).card : ℝ) * Real.log y ≤
        Real.log (m y : ℝ) := by
  intro m C R D
  apply remove_exceptions m (min_mono hk) (fun z => (min_spec hk z).1)
    (fun p => R p ^ r ≤ p ^ (r-1)) (fun p => p ^ (r-1) < D p ^ r) _
    (sub_le_self _ (by positivity))
  intro p hp
  exact jump (fun x => primorial (p - 1) ∣ ∏ i ∈ Icc 1 k, (x + i))
    (a := m (p-1)) (b := m p) (min_spec hk (p-1)).1
    (min_mono hk (Nat.sub_le _ _)) hp hr

lemma from_theta (h : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in atTop,
      (1 - δ) * (y : ℝ) ≤ ∑ p ∈ primesLE y, Real.log (p : ℝ) := by
  intro δ hd
  have ht : Tendsto (fun y : ℕ => Chebyshev.theta y / (y : ℝ)) atTop (nhds 1) :=
    h.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (lt_mem_nhds (show 1 - δ < 1 by linarith)),
    eventually_gt_atTop 0] with y hy hy0
  have hl : 1 - δ < Chebyshev.theta y / (y : ℝ) := hy
  have htheta : Chebyshev.theta y = ∑ p ∈ primesLE y, Real.log p := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast, primorial_eq_prod_primesLE,
      Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (mem_primesLE.mp hp).2.ne_zero
  rw [← htheta]
  exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < y)).mp hl).le

-- A slightly smaller cutoff absorbs the error from rounding to an integer.
lemma conclude (k : ℕ) (hk : 2 ≤ k)
    (hg : ∀ δ : ℝ, 0 < δ → ∀ᶠ y : ℕ in atTop,
      (1 - 4 * δ) * (y : ℝ) ≤
        Real.log (((sInf {a : ℕ | 0 < a ∧ primorial y ∣ ∏ i ∈ Icc 1 k, (a + i)}) : ℕ) : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (T n k : ℝ) < (1 + ε) * Real.log n := by
  let c := 1 + ε / 2
  let δ := ε / (16 * c)
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have he : 4 * δ * c = ε / 4 := by
    unfold δ
    field_simp
    ring
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => ⌊c * Real.log n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hl.const_mul_atTop hc)
  filter_upwards [hy.eventually (hg δ hd), hl.eventually (eventually_gt_atTop (4 / ε)),
    eventually_gt_atTop 0] with n hn hbig hnpos
  let y := ⌊c * Real.log n⌋₊
  have hlpos : 0 < Real.log n := lt_trans (by positivity) hbig
  have hu : (y : ℝ) ≤ c * Real.log n := Nat.floor_le (by positivity)
  have hlo : c * Real.log n < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  by_contra! hbad
  have ht : y < T n k := by
    have hlt : c * Real.log n < (1 + ε) * Real.log n :=
      mul_lt_mul_of_pos_right (by unfold c; linarith) hlpos
    exact_mod_cast (hu.trans_lt (hlt.trans_le hbad))
  have hsmall := Real.log_le_log (by exact_mod_cast (min_spec hk y).1)
    (Nat.cast_le (α := ℝ) |>.mpr (bound_min hnpos ht))
  have hmiddle : (1 - 4 * δ) * (y : ℝ) ≤ Real.log n := hn.trans hsmall
  have herr : 4 * δ * (y : ℝ) ≤ (ε / 4) * Real.log n := by
    rw [← he, mul_assoc (4 * δ) c]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hlarge : 4 < Real.log n * ε := (div_lt_iff₀ hε).mp hbig
  unfold c at hlo
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a391668_c2.main := by
  intro h₁ h₂ h₃ k hk
  apply conclude k hk
  intro δ hd
  obtain ⟨r,hr⟩ := exists_nat_gt (max 3 (2 / δ))
  obtain ⟨hr3,hrd⟩ := max_lt_iff.mp hr
  have hr' : 3 ≤ r := by exact_mod_cast hr3.le
  have hr0 : (0 : ℝ) < r := by positivity
  have hc : 2 / (r : ℝ) ≤ δ := by
    rw [div_le_iff₀ hr0]
    rw [div_lt_iff₀ hd] at hrd
    linarith
  filter_upwards [from_theta h₁ δ hd, h₂ k r hk hr' δ hd, h₃ k r hk hr' δ hd] with y hy hR hD
  have hb := density_bound hk hr' y
  have hl : (1 - 2 / (r : ℝ)) * (∑ p ∈ primesLE y, Real.log p) ≥
      (1 - 2 * δ) * y := by
    have hh : 0 ≤ 1 - 2 / (r : ℝ) := sub_nonneg.mpr
      ((div_le_iff₀ hr0).mpr (by linarith))
    have hlow := mul_le_mul_of_nonneg_left hy hh
    have hx : 0 ≤ (δ - 2 / (r : ℝ) + 2 / (r : ℝ) * δ) * (y : ℝ) :=
      mul_nonneg (add_nonneg (sub_nonneg.mpr hc) (by positivity)) (by positivity)
    linarith only [hlow, hx]
  dsimp only at hb hR hD
  linarith only [hb, hR, hD, hl]

end OMA.R_oeis_a391668_c2_R1
