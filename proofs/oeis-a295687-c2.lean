import OMAStatements.S_oeis_a295687_c2

open OMA.S_oeis_a295687_c2

private def F (n : ℕ) : ℝ := Nat.fib n

private lemma step (n : ℕ) : F (n+2) = F n + F (n+1) := by
  simp [F, Nat.fib_add_two]

private lemma quad (n : ℕ) :
    (a (2*n+6) : ℝ) = 4*(F n)^2 + 13*F n*F (n+1) + 11*(F (n+1))^2 ∧
    (a (2*n+7) : ℝ) = 8*(F n)^2 + 23*F n*F (n+1) + 16*(F (n+1))^2 ∧
    (a (2*n+8) : ℝ) = 11*(F n)^2 + 35*F n*F (n+1) + 28*(F (n+1))^2 ∧
    (a (2*n+9) : ℝ) = 16*(F n)^2 + 55*F n*F (n+1) + 47*(F (n+1))^2 := by
  induction n with
  | zero => norm_num [F, a]
  | succ n ih =>
    obtain ⟨h,i,j,k⟩ := ih
    rw [show 2*(n+1) = 2*n+2 by omega, step n]
    have u : a (2*n+10) = a (2*n+9) + a (2*n+7) + a (2*n+6) := by
      exact a.eq_5 (2*n+6)
    have v : a (2*n+11) = a (2*n+10) + a (2*n+8) + a (2*n+7) := by
      exact a.eq_5 (2*n+7)
    simp only [Nat.add_assoc, Nat.reduceAdd, v, u, Int.cast_add, h,i,j,k]
    exact ⟨by ring, by ring, by ring, by ring⟩

private lemma moment (r : ℝ) (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => (k : ℝ)^2 * r^k) (r*(1+r)/(1-r)^3) := by
  obtain ⟨s,hs⟩ := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  obtain ⟨t,ht⟩ := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  simp only [pow_one] at hs
  have h := hasSum_geometric_of_norm_lt_one hr
  have u := (hasSum_nat_add_iff' 1).mpr hs
  have v := (hasSum_nat_add_iff' 1).mpr ht
  norm_num at u v
  have e : s = r*(s+(1-r)⁻¹) := by
    apply u.unique
    convert (hs.add h).mul_left r using 1 <;> try rfl
    funext k
    rw [pow_succ]
    ring
  have d : t = r*(t+2*s+(1-r)⁻¹) := by
    apply v.unique
    convert ((ht.add (hs.mul_left 2)).add h).mul_left r using 1 <;> try rfl
    funext k
    rw [pow_succ]
    ring
  have ne : 1-r ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((le_abs_self r).trans_lt
    (by simpa only [Real.norm_eq_abs] using hr)))
  have m : (1-r)*(1-r)⁻¹ = 1 := mul_inv_cancel₀ ne
  have es : s*(1-r)^2 = r := by
    linear_combination (1-r)*e + r*m
  have et : t = r*(1+r)/(1-r)^3 := by
    apply (eq_div_iff (pow_ne_zero 3 ne)).mpr
    linear_combination (1-r)^2*d + 2*r*es + r*(1-r)*m
  exact et ▸ ht

private lemma root (p : ℝ) (hp : p^2 = p+1) (n : ℕ) :
    p^n = F (n+1) + (p-1)*F n := by
  induction n with
  | zero => norm_num [F]
  | succ n ih =>
    rw [pow_succ, ih, step n]
    linear_combination F n * hp

private def val (p f g : ℝ) :=
  (8*p+5)*f^2 + (23*p+14)*f*g + (16*p+10)*g^2

private lemma algebra (p f g : ℝ) (hp : p^2 = p+1) :
    (g+(p-1)*f)*(f+g+(g+(p-1)*f))*(p+1)^3 = val p f g := by
  have h : (p+1)^3 = 8*p+5 := by linear_combination (p+4)*hp
  rw [h]
  unfold val
  linear_combination ((8*p+5)*f^2 + 24*f*g)*hp

private lemma single (p : ℝ) (hp : p^2 = p+1) (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ => F n ^ 3 * ((k : ℝ)^2 * p^(n*k) / F (n+2)^(k+1)))
      (val p (F n) (F (n+1))) := by
  have hf : 0 < F n := Nat.cast_pos.mpr (Nat.fib_pos.mpr hn)
  have hg : 0 < F (n+1) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have ht : 0 < F (n+2) := by rw [step]; positivity
  have hi : p < 2 := by nlinarith [sq_nonneg (p-2)]
  have lo : -1 < p := by nlinarith [sq_nonneg (p+1)]
  have hr : ‖p^n / F (n+2)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_one ht, abs_lt, root p hp, step]
    have hmono : F n ≤ F (n+1) := by
      cases n with
      | zero => omega
      | succ m => rw [step m]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    constructor <;> nlinarith [mul_pos (show 0 < p+1 by linarith) hf,
      mul_pos (show 0 < 2-p by linarith) hf]
  have gap : (F (n+2)-p^n)*(p+1) = F n := by
    rw [root p hp, step]
    linear_combination -F n * hp
  have nz : F (n+2)-p^n ≠ 0 := fun h => by
    rw [h, zero_mul] at gap
    exact hf.ne gap
  convert ((moment _ hr).div_const (F (n+2))).mul_left (F n ^ 3) using 1 <;> try rfl
  · funext k
    rw [pow_mul, div_pow, pow_succ (F _)]
    ring
  · rw [← algebra p _ _ hp, ← root p hp, ← step n,
        show 1-p^n/F (n+2) = (F (n+2)-p^n)/F (n+2) by field_simp,
        ← gap]
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a295687_c2.main := by
  intro n hn
  let p := (1 + Real.sqrt 5)/2
  let q := (1 - Real.sqrt 5)/2
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp : p^2 = p+1 := by unfold p; nlinarith
  have hq : q^2 = q+1 := by unfold q; nlinarith
  have ne : p-q ≠ 0 := by
    rw [show p-q = Real.sqrt 5 by unfold p q; ring]
    positivity
  have h : HasSum (fun k : ℕ => F n^3 * ((k : ℝ)^2 * F (n*k) / F (n+2)^(k+1)))
      (a (2*n+7) : ℝ) := by
    convert ((single p hp n hn).sub (single q hq n hn)).div_const (p-q) using 1 <;> try rfl
    · funext k
      rw [root p hp, root q hq]
      apply (eq_div_iff ne).mpr
      ring
    · rw [(quad n).2.1]
      apply (eq_div_iff ne).mpr
      unfold val
      ring
  have u := (hasSum_nat_add_iff' 1).mpr h
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_div, mul_zero, sub_zero, F] using u
