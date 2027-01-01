import OMAStatements.S_mo_387409_c2

open Polynomial Finset OMA.S_mo_387409_c2

namespace HyperVariance

private theorem factor (M N m n q r : ℕ) :
    sampleSum M N m q r * sampleSum M N m 0 r ^ n =
    ∑ x : Fin (n+1) → Fin (m+1),
      (((x 0).val : ℝ)^q * ∏ j, mass M N m (x j)) *
        ((2:ℝ)^(∑ j, (x j).val))^r := by
  let f := fun (j : Fin (n+1)) (i : Fin (m+1)) =>
    (i.val : ℝ)^(if j = 0 then q else 0) * (mass M N m i * ((2:ℝ)^r)^i.val)
  calc
    _ = ∏ j, ∑ i, f j i := by
      rw [Fin.prod_univ_succ]
      simp [f, sampleSum]
    _ = _ := by
      rw [Fintype.prod_sum (κ := fun _ : Fin (n+1) => Fin (m+1)) f]
      refine sum_congr rfl fun x _ => ?_
      dsimp [f]
      rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
        Fin.prod_univ_succ, ← pow_mul, ← pow_mul, Nat.mul_comm r]
      simp [mul_assoc]

private theorem scale (M N m n s q : ℕ) :
    explicitSum M N m n s q =
    raw M N m n s q * (filterPoly ((n+1)*m) s).eval (2^s) := by
  let p := filterPoly ((n+1)*m) s
  unfold explicitSum raw
  simp only [factor, Finset.mul_sum]
  rw [sum_comm, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  let t := ∑ j, (x j).val
  have h : t ≤ (n+1)*m := by
    calc
      t ≤ ∑ _j : Fin (n+1), m := sum_le_sum fun j _ => Nat.le_of_lt_succ (x j).isLt
      _ = _ := by simp
  have he : p.eval (2^t) = ∑ r ∈ p.support, p.coeff r * ((2:ℝ)^t)^r := by
    rw [eval_eq_sum, Polynomial.sum_def]
  calc
    _ = (((x 0).val : ℝ)^q * ∏ j, mass M N m (x j)) * p.eval (2^t) := by
      rw [he, Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      dsimp [p, t]
      ring
    _ = _ := by
      by_cases ht : t = s
      · rw [if_pos ht, ht]
      · have hz : p.eval (2^t) = 0 := by
          unfold p filterPoly
          rw [eval_prod]
          exact prod_eq_zero (mem_erase.mpr ⟨ht, mem_range.mpr (Nat.lt_succ_of_le h)⟩)
            (by simp)
        rw [if_neg ht, hz, mul_zero, zero_mul]

private theorem nonzero (d s : ℕ) : (filterPoly d s).eval (2^s) ≠ 0 := by
  unfold filterPoly
  rw [eval_prod]
  apply prod_ne_zero_iff.mpr
  intro k hk
  rw [eval_sub, eval_X, eval_C]
  exact sub_ne_zero.mpr ((pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective.ne
    (mem_erase.mp hk).1.symm)

end HyperVariance

namespace HyperVariance

private theorem mean (M N m n s : ℕ) :
    ((n:ℝ)+1) * raw M N m n s 1 = s * raw M N m n s 0 := by
  let a := fun (j : Fin (n+1)) (x : Fin (n+1) → Fin (m+1)) =>
    if (∑ k, (x k).val) = s then ((x j).val : ℝ) * ∏ k, mass M N m (x k) else 0
  have symm (j : Fin (n+1)) : ∑ x, a j x = raw M N m n s 1 := by
    let e := Equiv.swap (0 : Fin (n+1)) j
    let E := Equiv.arrowCongr e (Equiv.refl (Fin (m+1)))
    have he : ∑ x, a 0 (E x) = raw M N m n s 1 := by
      rw [E.sum_comp (a 0)]
      simp [raw, a]
    rw [← he]
    refine sum_congr rfl fun x _ => ?_
    have hs : (∑ k, (E x k).val) = ∑ k, (x k).val :=
      e.symm.sum_comp (fun k => (x k).val)
    have hp : (∏ k, mass M N m (E x k)) = ∏ k, mass M N m (x k) :=
      e.symm.prod_comp (fun k => mass M N m (x k))
    have h0 : E x 0 = x j := by
      change x (e.symm 0) = x j
      simp [e]
    unfold a
    rw [hs, hp, h0]
  calc
    _ = ∑ j, ∑ x, a j x := by simp [symm]
    _ = _ := by
      rw [sum_comm]
      unfold raw
      rw [Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases ht : (∑ k, (x k).val) = s
      · simp only [a, ht, if_true, pow_zero, one_mul, ← Finset.sum_mul, ← Nat.cast_sum]
      · simp [a, ht]

end HyperVariance

theorem OMA.solution : type_of% @OMA.S_mo_387409_c2.main := by
  intro M N m n s _ _ h
  have hm : raw M N m n s 1 / raw M N m n s 0 = (s:ℝ) / (n+1) := by
    apply (div_eq_div_iff h.ne' (by positivity)).mpr
    rw [mul_comm]
    exact HyperVariance.mean M N m n s
  rw [hm, HyperVariance.scale, HyperVariance.scale,
    mul_div_mul_right _ _ (HyperVariance.nonzero _ _)]
