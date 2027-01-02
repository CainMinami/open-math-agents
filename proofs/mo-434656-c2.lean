import OMAStatements.S_mo_434656_c2

open Polynomial OMA.S_mo_434656_c2

namespace FoldFFT

private lemma smallRes {n : ℕ} (hn : 0 < n) (w : ℂ) (p : ℂ[X]) :
    (residue n w p).natDegree < n := by
  have h : (X ^ n - C w : ℂ[X]) ≠ 1 := by
    intro he
    have := congrArg natDegree he
    rw [natDegree_X_pow_sub_C, natDegree_one] at this
    exact hn.ne' this
  simpa only [residue, natDegree_X_pow_sub_C] using
    natDegree_modByMonic_lt p (monic_X_pow_sub_C w hn.ne') h

private lemma smallLow {m : ℕ} (hm : 0 < m) (p : ℂ[X]) :
    (p %ₘ (X ^ m)).natDegree < m := by
  simpa [residue] using smallRes hm 0 p

private lemma unchanged {n : ℕ} (w : ℂ) (p : ℂ[X]) (hp : p.natDegree < n) :
    residue n w p = p := by
  apply (modByMonic_eq_self_iff (monic_X_pow_sub_C w (Nat.ne_of_gt (by omega : 0 < n)))).mpr
  apply degree_lt_degree
  rwa [natDegree_X_pow_sub_C]

/- 一个子环的折叠只读父环的两个等长系数块。 -/
private lemma reduceFold {m : ℕ} (hm : 0 < m) (s : ℂ) (p : ℂ[X])
    (hp : p.natDegree < m * 2) : fold m s p = residue m s p := by
  have hh : (p /ₘ (X ^ m)).natDegree < m := by
    rw [natDegree_divByMonic p (monic_X_pow m), natDegree_X_pow]
    omega
  have hf : (fold m s p).natDegree < m :=
    lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (smallLow hm p) (lt_of_le_of_lt (natDegree_C_mul_le _ _) hh))
  calc
    fold m s p = residue m s (fold m s p) := (unchanged s _ hf).symm
    _ = residue m s p := by
      apply modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C s hm.ne')
      refine ⟨-(p /ₘ (X ^ m)), ?_⟩
      rw [fold, modByMonic_eq_sub_mul_div]
      ring

/- 子模数整除父模数，所以在整棵树中都可直接取原始输入的余式。 -/
private lemma descend {k : ℕ} {w s : ℂ} (hs : s ^ 2 = w) (p : ℂ[X]) :
    fold (2 ^ k) s (residue (2 ^ (k + 1)) w p) = residue (2 ^ k) s p := by
  have hm : 0 < (2 : ℕ) ^ k := by positivity
  rw [reduceFold hm s _ (by rw [← pow_succ]; exact smallRes (by positivity) _ _)]
  apply modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C s hm.ne')
  refine ⟨-((X ^ (2 ^ k) + C s) * (p /ₘ (X ^ (2 ^ (k + 1)) - C w))), ?_⟩
  rw [residue, modByMonic_eq_sub_mul_div, pow_succ, pow_mul, ← hs, map_pow]
  ring

private lemma recover (m : ℕ) {s : ℂ} (hs : s ≠ 0) (p : ℂ[X]) :
    unfoldPair m s (fold m s p) (fold m (-s) p) = p := by
  have cTwo : C (2 : ℂ) = (2 : ℂ[X]) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  have h₁ : C (1 / 2 : ℂ) * (2 : ℂ[X]) = 1 := by
    rw [← cTwo, ← map_mul]
    norm_num
  have h₂ : C (1 / (2 * s)) * (2 * C s) = 1 := by
    rw [← cTwo, ← map_mul, ← map_mul,
      one_div, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hs), map_one]
  calc
    _ = (C (1 / 2 : ℂ) * 2) * (p %ₘ (X ^ m)) +
        X ^ m * ((C (1 / (2 * s)) * (2 * C s)) * (p /ₘ (X ^ m))) := by
          rw [unfoldPair, fold, fold, map_neg]
          ring
    _ = p := by rw [h₁, h₂, one_mul, one_mul, modByMonic_add_div]

private lemma crtOutput (k : ℕ) (w : ℂ) (p q : ℂ[X]) :
    output (radixTwoCRT p q k w) = residue (2 ^ k) w (p * q) := by
  cases k <;> simp only [radixTwoCRT, output, pow_zero]

/- 归纳不变量同时描述两个输入和乘积，比较所有中间状态。 -/
private lemma agreement (p q : ℂ[X]) (k : ℕ) (w : ℂ) (hw : w ≠ 0) :
    multiply k w (residue (2 ^ k) w p) (residue (2 ^ k) w q) = radixTwoCRT p q k w := by
  induction k generalizing w with
  | zero =>
    simp [multiply, radixTwoCRT, residue, modByMonic_X_sub_C_eq_C_eval]
  | succ k ih =>
    let s := w ^ (1 / 2 : ℂ)
    have hs : s ^ 2 = w := by
      dsimp [s]
      rw [← Complex.cpow_mul_nat]
      norm_num
    have hn : (-s) ^ 2 = w := by rw [neg_sq, hs]
    have hne : s ≠ 0 := by
      intro h
      apply hw
      rw [← hs, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have hprod :
        unfoldPair (2 ^ k) s (residue (2 ^ k) s (p * q)) (residue (2 ^ k) (-s) (p * q)) =
          residue (2 ^ (k + 1)) w (p * q) := by
      rw [← descend hs (p * q), ← descend hn (p * q)]
      exact recover _ hne _
    rw [multiply, radixTwoCRT]
    rw [descend hs p, descend hs q, descend hn p, descend hn q,
      ih s hne, ih (-s) (neg_ne_zero.mpr hne), crtOutput, crtOutput, hprod]

private lemma countWork (k : ℕ) (w : ℂ) (p q : ℂ[X]) :
    work (multiply k w p q) + 3 = (6 * k + 4) * 2 ^ k := by
  induction k generalizing w p q with
  | zero => simp [multiply, work]
  | succ k ih =>
    let s := w ^ (1 / 2 : ℂ)
    have hpos := ih s (fold (2 ^ k) s p) (fold (2 ^ k) s q)
    have hneg := ih (-s) (fold (2 ^ k) (-s) p) (fold (2 ^ k) (-s) q)
    simp only [multiply, work, pow_succ]
    dsimp [s] at hpos hneg
    nlinarith only [hpos, hneg]

private lemma coefficients (m i : ℕ) (s : ℂ) (p a b : ℂ[X]) (hi : i < m)
    (ha : a.natDegree < m) (hb : b.natDegree < m) :
    (fold m s p).coeff i = p.coeff i + s * p.coeff (i + m) ∧
    (unfoldPair m s a b).coeff i = (a.coeff i + b.coeff i) / 2 ∧
    (unfoldPair m s a b).coeff (i + m) = (a.coeff i - b.coeff i) / (2 * s) := by
  have hlow := congrArg (fun f : ℂ[X] => f.coeff i) (modByMonic_add_div p (X ^ m))
  have hhigh := congrArg (fun f : ℂ[X] => f.coeff (i + m)) (modByMonic_add_div p (X ^ m))
  have hz := smallLow (by omega : 0 < m) p
  simp only [coeff_add, coeff_X_pow_mul', if_neg (not_le.mpr hi), add_zero] at hlow
  simp only [coeff_add, coeff_X_pow_mul, coeff_eq_zero_of_natDegree_lt
    (show (p %ₘ (X ^ m)).natDegree < i + m by omega), zero_add] at hhigh
  refine ⟨?_, ?_, ?_⟩
  · rw [fold, coeff_add, coeff_C_mul, hlow, hhigh]
  · rw [unfoldPair, coeff_add, coeff_C_mul, coeff_add, coeff_X_pow_mul',
      if_neg (not_le.mpr hi), add_zero]
    ring
  · rw [unfoldPair, coeff_add, coeff_C_mul, coeff_add, coeff_X_pow_mul, coeff_C_mul,
      coeff_sub, coeff_eq_zero_of_natDegree_lt (show a.natDegree < i + m by omega),
      coeff_eq_zero_of_natDegree_lt (show b.natDegree < i + m by omega)]
    ring

end FoldFFT

theorem OMA.solution : type_of% @OMA.S_mo_434656_c2.main := by
  refine ⟨?_, FoldFFT.coefficients⟩
  intro k w p q hw hp hq
  have h := FoldFFT.agreement p q k w hw
  rw [FoldFFT.unchanged w p hp, FoldFFT.unchanged w q hq] at h
  exact ⟨h, by rw [h, FoldFFT.crtOutput]; rfl, FoldFFT.countWork k w p q⟩
