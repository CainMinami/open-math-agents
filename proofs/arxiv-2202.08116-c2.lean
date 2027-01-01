import OMAStatements.S_arxiv_2202_08116_c2
import Mathlib

-- ID: arxiv-2202.08116-c2
-- UTC: 2027-01-01T18:14:14Z
-- SHA: 36a3feaf3f952d6b7e168f58576bb6e433202ca3
-- Model: GPT-6
-- Following the idea of Aaron Meyerowitz in Remark 5.1 of Dris.

open Filter Topology Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open OMA.S_arxiv_2202_08116_c2
open scoped ArithmeticFunction.sigma

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08116_c2.main := by
  -- Multiply the lower bound for the Mangoldt series by x-1. Summability
  -- of reciprocal primes would force the result to tend to zero.
  have diverge (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) :
      ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) := by
    intro hs
    obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
    let f := fun (x : ℝ) (n : ℕ) => (x-1) * (residueClass a n / (n : ℝ)^x)
    have ht : Tendsto (fun x => ∑' n, f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
      have hz : (0:ℝ) = ∑' _ : ℕ, (0:ℝ) := by simp
      rw [hz]
      apply tendsto_tsum_of_dominated_convergence (hs.add (summable_residueClass_non_primes_div a))
      · intro n
        by_cases hn : n = 0
        · simp [hn,f]
        have hn' : (n : ℝ) ≠ 0 := by positivity
        have h : ContinuousAt (fun x => f x n) 1 := by unfold f; fun_prop (disch := positivity)
        simpa [f] using h.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with x hx hx2
      change 1 < x at hx
      change x < 2 at hx2
      intro n
      simp only [f, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.le)
        (div_nonneg (residueClass_nonneg a n) (by positivity : 0 ≤ (n:ℝ)^x)))]
      by_cases hn : n = 0
      · simp [hn]
      have hp : (0:ℝ) < n := by positivity
      by_cases h : n.Prime
      · simp only [h, true_and, if_true, zero_div, add_zero]
        split
        · rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity : 0 < (n:ℝ)^x) hp, one_mul,
            show (n:ℝ)^x = (n:ℝ)^(x-1)*n by rw [← Real.rpow_add_one hp.ne', sub_add_cancel]]
          apply mul_le_mul_of_nonneg_right _ hp.le
          apply (mul_le_mul_of_nonneg_left ((residueClass_le a n).trans vonMangoldt_le_log) (by linarith : 0 ≤ x-1)).trans
          rw [← Real.log_rpow hp]
          exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
        · rename_i he
          simp [residueClass, Set.indicator, he]
      · simp only [h, false_and, if_false, zero_add]
        apply (mul_le_of_le_one_left (div_nonneg (residueClass_nonneg a n) (by positivity : 0 ≤ (n:ℝ)^x)) (by linarith : x-1 ≤ 1)).trans
        apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hp
        exact Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) hx.le
    have hu := ht.add (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1)).sub_const 1).mul_const C)
    have hb : (q.totient : ℝ)⁻¹ ≤ 0 + (1-1)*C := by
      apply ge_of_tendsto hu
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (1:ℝ)<2 by norm_num))] with x hx hx2
      change 1 < x at hx
      change x < 2 at hx2
      simp only [f, tsum_mul_left, id_eq]
      have hh := (div_le_iff₀ (sub_pos.mpr hx)).mp (sub_le_iff_le_add.mp (hC ⟨hx,hx2.le⟩))
      linarith
    have := Nat.totient_pos.mpr (NeZero.pos q)
    simp only [sub_self, zero_mul, add_zero] at hb
    exact (not_lt.mpr hb) (by positivity)
  classical
  let D := fun (p n : ℕ) => if p ∣ n+1 then (1:ℝ) else 0
  let E := fun (p n : ℕ) => p ∣ n+1 ∧ ¬ p^2 ∣ n+1
  let I := fun (P : ℕ → Prop) (n : ℕ) => if P n then (1:ℝ) else 0
  let small := fun (P : ℕ → Prop) => ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, ∑ n ∈ range N, I P n ≤ ε * N
  have countD (p N : ℕ) (hp : 0 < p) :
      (N:ℝ) * (p:ℝ)⁻¹ - 1 ≤ ∑ n ∈ range N, D p n ∧
      ∑ n ∈ range N, D p n ≤ (N:ℝ) * (p:ℝ)⁻¹ := by
    simp only [D, sum_boole, Nat.card_multiples, ← div_eq_mul_inv]
    have h : (0:ℝ) < p := by positivity
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ h]
      norm_cast
      have := Nat.mod_add_div N p
      have := Nat.mod_lt N hp
      rw [add_mul, one_mul, mul_comm]
      omega
    · rw [le_div_iff₀ h]
      exact_mod_cast Nat.div_mul_le_self N p
  -- X counts selected prime divisors. Its second moment bounds the size
  -- of P if members of P have at most one exact divisor on average.
  -- Repeated factors cost at most the convergent sum of inverse squares.
  have sieve (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (P : ℕ → Prop)
      (bad : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ (p : ZMod q) = a) →
        ∀ᶠ N : ℕ in atTop, ∑ p ∈ s, ∑ n ∈ range N, I (fun i => P i ∧ E p i) n ≤ N) :
      small P := by
    intro ε he
    let B := ∑' n : ℕ, 1 / (n:ℝ)^2
    have hB : 0 ≤ B := tsum_nonneg fun _ => by positivity
    obtain ⟨s,hs,hlarge⟩ : ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ (p : ZMod q) = a) ∧
        (5+2*B)/ε < ∑ p ∈ s, (p:ℝ)⁻¹ := by
      by_contra! h
      apply diverge q a ha
      apply summable_of_sum_le (c := (5+2*B)/ε)
      · intro n
        simp only [Pi.zero_apply]
        split <;> positivity
      intro u
      rw [← sum_filter]
      exact h _ (fun p hp => (mem_filter.mp hp).2)
    let S := ∑ p ∈ s, (p:ℝ)⁻¹
    change (5+2*B)/ε < S at hlarge
    have hS : 0 < S := lt_trans (by positivity) hlarge
    let X := fun n => ∑ p ∈ s, D p n
    filter_upwards [bad s hs, eventually_ge_atTop s.card] with N hbad hN
    have hn : (s.card:ℝ) ≤ N := by exact_mod_cast hN
    have hx : (N:ℝ)*S - N ≤ ∑ n ∈ range N, X n := by
      unfold X
      rw [sum_comm]
      have h := sum_le_sum (s := s) fun p hp => (countD p N (hs p hp).1.pos).1
      rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at h
      exact le_trans (sub_le_sub_left hn _) h
    have hxx : ∑ n ∈ range N, X n ^ 2 ≤ (N:ℝ)*S*S + N*S := by
      simp only [X, sq, sum_mul]
      rw [sum_comm]
      have step (p : ℕ) (hp : p ∈ s) :
          ∑ n ∈ range N, D p n * (∑ r ∈ s, D r n) ≤
          (N:ℝ)*(p:ℝ)⁻¹*S + N*(p:ℝ)⁻¹ := by
        simp only [mul_sum]
        rw [sum_comm]
        calc
          _ ≤ ∑ r ∈ s, ((N:ℝ)*(p:ℝ)⁻¹*(r:ℝ)⁻¹ + if p = r then (N:ℝ)*(p:ℝ)⁻¹ else 0) := by
            apply sum_le_sum
            intro r hr
            have pp := (hs p hp).1
            have pr := (hs r hr).1
            by_cases h : p = r
            · subst r
              rw [if_pos rfl]
              refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
              refine le_trans ?_ (countD p N pp.pos).2
              apply sum_le_sum
              intro i _
              unfold D
              split <;> simp
            rw [if_neg h, add_zero, mul_assoc, ← mul_inv, ← Nat.cast_mul]
            refine le_trans ?_ (countD (p*r) N (mul_pos pp.pos pr.pos)).2
            apply sum_le_sum
            intro i _
            unfold D
            split_ifs with h1 h2 h3 <;> first | norm_num1; done | exact False.elim (h3 (((Nat.coprime_primes pp pr).mpr h).mul_dvd_of_dvd_of_dvd h1 h2))
          _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_ite_eq, if_pos hp]
      refine (sum_le_sum step).trans ?_
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
    have hsq : ∑ p ∈ s, ∑ n ∈ range N, D (p^2) n ≤ (N:ℝ)*B := by
      refine (sum_le_sum fun p hp => (countD (p^2) N (pow_pos (hs p hp).1.pos _)).2).trans ?_
      simp only [Nat.cast_pow, ← one_div, ← mul_sum]
      exact mul_le_mul_of_nonneg_left ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s
        (fun _ _ => by positivity)) (by positivity)
    have hm : ∑ n ∈ range N, I P n * X n ≤ (N:ℝ) + N*B := by
      simp only [X, mul_sum]
      rw [sum_comm]
      refine le_trans ?_ (add_le_add hbad hsq)
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro p _
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro n _
      by_cases h : P n <;> by_cases hd : p ∣ n+1 <;> by_cases hd' : p^2 ∣ n+1 <;>
        simp [I,E,D,h,hd,hd']
    have hv : S^2 * (∑ n ∈ range N, I P n) ≤
        (∑ n ∈ range N, X n ^ 2) - 2*S*(∑ n ∈ range N, X n) +
        (N:ℝ)*S^2 + 2*S*(∑ n ∈ range N, I P n * X n) := by
      rw [show (N:ℝ)*S^2 = ∑ _ ∈ range N, S^2 by simp, mul_sum (range N), mul_sum (range N), mul_sum (range N),
        ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_le_sum
      intro n _
      by_cases h : P n
      · simp only [I, if_pos h, mul_one, one_mul]
        nlinarith [sq_nonneg (X n)]
      · simp only [I, if_neg h, mul_zero, zero_mul]
        nlinarith [sq_nonneg (X n - S)]
    apply le_of_mul_le_mul_left _ (pow_pos hS 2)
    have hL := (div_lt_iff₀ he).mp hlarge
    linarith only [hv,hxx,mul_le_mul_of_nonneg_left hx hS.le,
      mul_le_mul_of_nonneg_left hm hS.le,
      mul_le_mul_of_nonneg_right hL.le (show 0 ≤ S*N by positivity)]
  let good := fun n : ℕ => Nat.gcd (n+1) (σ 1 ((n+1)^2)) = Nat.gcd ((n+1)^2) (σ 1 ((n+1)^2))
  -- For p = 1 mod 3, use a root of order three modulo p.
  -- Two exact factors in that class would put p² in the larger gcd.
  have rare (p : ℕ) (hp : p.Prime) (hp1 : (p : ZMod 3) = 1) :
      small (fun n => good n ∧ E p n) := by
    have : Fact p.Prime := ⟨hp⟩
    have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [ZMod.card_units]
      apply (Nat.modEq_iff_dvd' hp.pos).mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp [hp1]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 h3
    let a : ZMod p := u
    have ha : a ≠ 1 := by
      intro h
      have hh : u = 1 := Units.ext h
      simp [hh] at hu
    have hc : a^3 = 1 := by
      have h := pow_orderOf_eq_one u
      rw [hu] at h
      unfold a
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    have hr : 1 + a + a^2 = 0 := by
      apply (mul_eq_zero.mp (show (a-1)*(1+a+a^2) = 0 by linear_combination hc)).resolve_left
      exact sub_ne_zero.mpr ha
    have factor (r : ℕ) (h : r.Prime ∧ (r : ZMod p) = a) : p ∣ σ 1 (r^2) := by
      rw [sigma_one_apply_prime_pow h.1, ← ZMod.natCast_eq_zero_iff]
      simpa [sum_range_succ, h.2] using hr
    apply sieve p a u.isUnit
    intro s hs
    filter_upwards with N
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ range N, (1:ℝ) := by
        apply sum_le_sum
        intro n _
        have hc' : (∑ x ∈ s, I (fun i => (good i ∧ E p i) ∧ E x i) n) =
            ((s.filter fun x => (good n ∧ E p n) ∧ E x n).card : ℝ) := by
          rw [← sum_boole]
          apply sum_congr rfl
          intro x _
          by_cases h : (good n ∧ E p n) ∧ E x n <;> simp only [I, h, if_false]
        rw [hc', Nat.cast_le_one]
        apply card_le_one.mpr
        intro r hr' t ht'
        obtain ⟨⟨hg,he⟩,hd,hnd⟩ := (mem_filter.mp hr').2
        obtain ⟨htd,htnd⟩ := (mem_filter.mp ht').2.2
        have hR := hs r (mem_filter.mp hr').1
        have hT := hs t (mem_filter.mp ht').1
        by_contra hne
        have hcop := (Nat.coprime_primes hR.1 hT.1).mpr hne
        obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hd htd
        have cr : r.Coprime (t*k) := by
          apply hR.1.coprime_iff_not_dvd.mpr
          intro h
          apply hnd
          rw [hk, mul_assoc, sq]
          exact Nat.mul_dvd_mul_left _ h
        have ct : t.Coprime k := by
          apply hT.1.coprime_iff_not_dvd.mpr
          intro h
          apply htnd
          rw [hk, mul_assoc, sq]
          exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left t h) _
        have hd2 : p^2 ∣ σ 1 ((n+1)^2) := by
          rw [hk, mul_assoc, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (cr.pow 2 2),
            mul_pow, isMultiplicative_sigma.map_mul_of_coprime (ct.pow 2 2), sq p]
          exact Nat.mul_dvd_mul (factor r hR) (dvd_mul_of_dvd_left (factor t hT) _)
        have hdiv := Nat.dvd_gcd (pow_dvd_pow_of_dvd he.1 2) hd2
        unfold good at hg
        rw [← hg] at hdiv
        exact he.2 (hdiv.trans (Nat.gcd_dvd_left _ _))
      _ = _ := by simp
  -- Apply the sieve again, now to primes congruent to one modulo three.
  have hgood : small good := by
    apply sieve 3 1 isUnit_one
    intro s hs
    have hu : ∀ᶠ N : ℕ in atTop, ∀ p ∈ s,
        ∑ n ∈ range N, I (fun i => good i ∧ E p i) n ≤ (1/((s.card:ℝ)+1)) * N := by
      apply (eventually_all_finset s).mpr
      intro p hp
      exact rare p (hs p hp).1 (hs p hp).2 _ (by positivity)
    filter_upwards [hu] with N hN
    refine (sum_le_sum hN).trans ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hcount (N : ℕ) : (count N : ℝ) = ∑ n ∈ range N, I good n := by
    unfold count
    rw [← sum_boole, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro n _
    rw [add_comm 1 n]
    unfold I good
    congr 1
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards with N
    exact hb.trans_le (by positivity)
  · intro b hb
    filter_upwards [hgood (b/2) (by positivity), eventually_gt_atTop 0] with N hN hpos
    rw [hcount, div_lt_iff₀ (by positivity)]
    exact hN.trans_lt (mul_lt_mul_of_pos_right (by linarith) (by positivity))

