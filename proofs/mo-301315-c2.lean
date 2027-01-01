import OMAStatements.S_mo_301315_c2
open Finset ArithmeticFunction ArithmeticFunction.vonMangoldt OMA.S_mo_301315_c2
noncomputable section

private abbrev P (n : ℕ) := n.Prime ∧ (n : ZMod 4) = 3
private def w (n : ℕ) : ℂ := if P n then 1 else 0
private def F (n m : ℕ) := psi m n * (jacobiSym m n : ℂ)

private lemma mod4 {n : ℕ} (h : P n) : n % 4 = 3 := by
  rw [← ZMod.val_natCast, h.2]
  decide

private lemma pairSum {n m : ℕ} (hn : P n) (hm : P m) :
    F n m + F m n = if n = m then 0 else -1 := by
  have H := jacobiSym.quadratic_reciprocity_three_mod_four (mod4 hn) (mod4 hm)
  by_cases e : n = m
  · subst m
    have hz : jacobiSym n n = 0 := by omega
    simp [F, hz]
  have hc : (n : ℤ).gcd m = 1 := by
    simpa using (Nat.coprime_primes hn.1 hm.1).mpr e |>.gcd_eq_one
  have hpsi {a b : ℕ} (ha : P a) :
      psi a b = (1 + (jacobiSym b a : ℂ)) / 2 := by
    simp [psi, ha.1.divisors, ha.1.primeFactors, ha.1.ne_one.symm, jacobiSym.one_right]
  rw [if_neg e, F, F, hpsi hm, hpsi hn]
  rcases jacobiSym.eq_one_or_neg_one hc with h | h <;>
    rw [show jacobiSym m n = -jacobiSym n m by omega, h] <;> norm_num

private lemma bound (N : ℕ) :
    let k : ℝ := Nat.count P (N+1)
    k^2 - k ≤ 2 * ‖∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
      w n * w m * psi m n * (jacobiSym m n : ℂ)‖ := by
  let s := (Icc 1 N).filter P
  have hs : s = (range (N+1)).filter P := by
    ext i
    simp only [s, mem_filter, mem_Icc, mem_range]
    exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨⟨h.2.1.pos, by omega⟩, h.2⟩⟩
  have he : (∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 N,
      w n * w m * psi m n * (jacobiSym m n : ℂ)) = ∑ n ∈ s, ∑ m ∈ s, F n m := by
    rw [show s = _ from (rfl : s = (Icc 1 N).filter P), sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : P n
    · rw [if_pos hn, sum_filter]
      refine sum_congr rfl fun m _ => ?_
      unfold w F
      rw [if_pos hn]
      split <;> simp
    · simp [w, hn]
  let z := ∑ n ∈ s, ∑ m ∈ s, F n m
  have hz : z + z = (s.card : ℂ) * (1 - s.card) := by
    change z + (∑ n ∈ s, ∑ m ∈ s, F n m) = _
    rw [sum_comm]
    unfold z
    rw [← sum_add_distrib]
    calc
      _ = ∑ _n ∈ s, (1 - (s.card : ℂ)) := by
        refine sum_congr rfl fun n hn => ?_
        rw [← sum_add_distrib]
        trans ∑ m ∈ s, ((if n = m then (1 : ℂ) else 0) - 1)
        · refine sum_congr rfl fun m hm => ?_
          rw [pairSum (mem_filter.mp hn).2 (mem_filter.mp hm).2]
          split <;> simp
        simp [sum_sub_distrib, hn]
      _ = _ := by simp; ring
  dsimp only
  rw [he, Nat.count_eq_card_filter_range, ← hs]
  have h := Complex.re_le_norm (-(z+z))
  rw [norm_neg] at h
  have hh := h.trans (norm_add_le z z)
  rw [hz] at hh
  simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.sub_re,
    Complex.one_re, Complex.natCast_im, zero_mul, sub_zero] at hh
  change _ ≤ 2 * ‖z‖
  nlinarith

private lemma growth {x k C : ℝ} (hx : 1 ≤ x) (hc : 0 < C)
    (h : k^2 - k ≤ 2 * (C * x * x * (x ^ (-1/2 + (1/4 : ℝ)) + x ^ (-1/2 + (1/4 : ℝ))))) :
    k ≤ (4*C+2) * x ^ (7/8 : ℝ) := by
  have xp : 0 < x := by linarith
  let y := x ^ (7/8 : ℝ)
  have hy : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have he : y^2 = x * x * x ^ (-1/2 + (1/4 : ℝ)) := by
    unfold y
    rw [sq, ← Real.rpow_add xp, show x * x = x ^ (1:ℝ) * x ^ (1:ℝ) by simp,
      ← Real.rpow_add xp, ← Real.rpow_add xp]
    norm_num
  have hh : k^2 - k ≤ 4*C*y^2 := by rw [he]; linarith
  change k ≤ (4*C+2)*y
  by_contra! e
  have hky : y ≤ k := by nlinarith
  have hyk : 4*C*y < k-1 := by linarith
  nlinarith [mul_lt_mul_of_pos_left hyk (show 0 < y by linarith),
    mul_nonneg (sub_nonneg.mpr hky) (show 0 ≤ k-1 by linarith)]

private lemma comparison {x k D : ℝ} (hx : 1 ≤ x) (hk : 0 < k)
    (hle : k ≤ 2*x) (hd : 0 < D) (hb : k ≤ D*x^(7/8 : ℝ)) :
    Real.log x / x ≤ 32*D * (1 / k ^ (17/16 : ℝ)) := by
  have xp : 0 < x := by linarith
  have hsmall : k ^ (1/16 : ℝ) ≤ 2*x ^ (1/16 : ℝ) := by
    apply (Real.rpow_le_rpow hk.le hle (by norm_num : (0:ℝ) ≤ 1/16)).trans
    rw [Real.mul_rpow (by norm_num) xp.le]
    gcongr
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  rw [mul_one_div, div_le_div_iff₀ xp (by positivity)]
  have hl := Real.log_le_rpow_div xp.le (by norm_num : (0:ℝ) < 1/16)
  rw [show (17/16:ℝ) = 1+1/16 by norm_num, Real.rpow_add hk, Real.rpow_one]
  calc
    _ ≤ x ^ (1/16:ℝ) / (1/16) * (D*x^(7/8 : ℝ) * (2*x^(1/16 : ℝ))) := by
      exact mul_le_mul hl (mul_le_mul hb hsmall (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = 32*D*(x^(1/16:ℝ)*x^(7/8:ℝ)*x^(1/16:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add xp, ← Real.rpow_add xp]; norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301315_c2.main) := by
  intro h
  obtain ⟨C, hc, H⟩ := h (1/4) (by norm_num)
  have hw : ∀ n ≥ 1, ‖w n‖ ≤ 1 := by
    intro n _
    unfold w
    split <;> simp
  let a : ZMod 4 := 3
  let f := fun n : ℕ => (if n.Prime then residueClass a n else 0) / (n : ℝ)
  apply not_summable_residueClass_prime_div (a := a) (by unfold a; decide)
  change Summable f
  have hs : {n | P n}.indicator f = f :=
    Set.indicator_eq_self.mpr (support_residueClass_prime_div a).subset
  rw [← hs, ← summable_subtype_iff_indicator]
  let i : {n | P n} → ℕ := fun n => Nat.count P n.val + 1
  have hi : Function.Injective i := by
    intro n m e
    exact Subtype.ext (Nat.count_injective n.property m.property (Nat.add_right_cancel e))
  have hp := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 17/16)).comp_injective hi
  refine (hp.mul_left (32*(4*C+2))).of_nonneg_of_le ?_ ?_
  · intro n
    change 0 ≤ f n.val
    unfold f
    rw [if_pos n.property.1]
    exact div_nonneg (residueClass_nonneg _ _) (by positivity)
  · intro n
    have hn := n.property.1.pos
    have hx : 1 ≤ (n.val : ℝ) := by exact_mod_cast hn
    have he : i n = Nat.count P (n.val + 1) := by
      simp only [i, Nat.count_succ, if_pos (show P n.val from n.property)]
    have hk : 0 < (i n : ℝ) := by unfold i; positivity
    have hb := growth hx hc
      ((bound n.val).trans (mul_le_mul_of_nonneg_left
        (H n.val n.val hn hn w w hw hw) (by norm_num)))
    change f n.val ≤ 32*(4*C+2) * (1 / (i n : ℝ) ^ (17/16 : ℝ))
    unfold f
    rw [if_pos n.property.1]
    apply (div_le_div_of_nonneg_right
      ((residueClass_le a n.val).trans vonMangoldt_le_log) (by positivity : 0 ≤ (n.val : ℝ))).trans
    apply comparison hx hk _ (by positivity) (he.symm ▸ hb)
    exact_mod_cast (show i n ≤ 2*n.val by rw [he]; have := Nat.count_le P (n := n.val+1); omega)
