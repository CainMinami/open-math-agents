import OMAStatements.S_mo_261265_c2

namespace OMA.S_mo_261265_c2
open Real
variable {n : ℕ} {I : Edge n → Prop} {T U : Chart n I} {k : Edge n}

private theorem plusLog (q : Quad n) (A : Edge n → ℝ) :
    pairLog q.plus A = log (A q.b) + log (A q.d) := by
  simp [pairLog, Quad.plus, hit, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem minusLog (q : Quad n) (A : Edge n → ℝ) :
    pairLog q.minus A = log (A q.a) + log (A q.c) := by
  simp [pairLog, Quad.minus, hit, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem rowLog (T : Chart n I) (hk : I k) :
    pairLog (T.B k) T.len =
      pairLog (T.star k).plus T.len - pairLog (T.star k).minus T.len := by
  simp only [pairLog, T.corners k hk, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

private theorem ratio (q : Quad n) :
    lam q.v q.w * lam q.u q.z / (lam q.u q.v * lam q.w q.z) =
    ((q.z.x - q.u.x) / (q.z.x - q.w.x)) /
      ((q.v.x - q.u.x) / (q.w.x - q.v.x)) := by
  have a := sub_pos.mpr q.uv
  have b := sub_pos.mpr q.vw
  have c := sub_pos.mpr q.wz
  have hu := q.u.hw
  have hv := q.v.hw
  have hw := q.w.hw
  have hz := q.z.hw
  unfold lam
  field_simp

private theorem dictionary (T : Chart n I) (hk : I k) :
    pairLog (T.B k) T.len = shear (T.star k) := by
  have h := fun i => (T.positive i).ne'
  rw [rowLog T hk, plusLog, minusLog, ← log_mul (h _) (h _),
    ← log_mul (h _) (h _), ← log_div (mul_ne_zero (h _) (h _)) (mul_ne_zero (h _) (h _)),
    T.sideA k hk, T.sideB k hk, T.sideC k hk, T.sideD k hk, ratio]
  rfl

private theorem ptolemy (q : Quad n) :
    lam q.v q.w * lam q.u q.z + lam q.u q.v * lam q.w q.z =
      lam q.v q.z * lam q.u q.w := by
  unfold lam
  ring

private theorem parts (f : Flip T U k) :
    (fun j => pos (T.B k j)) = (T.star k).plus ∧
    (fun j => pos (-T.B k j)) = (T.star k).minus := by
  have h (j : Edge n) : 0 ≤ (T.star k).plus j ∧ 0 ≤ (T.star k).minus j := by
    unfold Quad.plus Quad.minus hit
    split_ifs <;> omega
  constructor <;> funext j <;> rw [T.corners k f.inside] <;>
    unfold pos <;> have := h j <;> rcases f.ordinary j with e | e <;> omega

private theorem reverseRow (f : Flip T U k) (j : Edge n) :
    U.B k j = -T.B k j := by
  rw [U.corners k f.inside, T.corners k f.inside, f.rotateP, f.rotateM]
  ring

private theorem matrixFlip (f : Flip T U k) (i j : Edge n) :
    U.B i j = mutateB T.B k i j := by
  unfold mutateB
  split
  next h =>
    rcases h with rfl | rfl
    · exact reverseRow f _
    · rw [U.skew, reverseRow f, T.skew i]
  next h =>
    obtain ⟨hp, hm⟩ := parts f
    rw [f.replaceCorners i j (not_or.mp h).1 (not_or.mp h).2, T.skew i k,
      neg_neg, congrFun hp j, congrFun hm j, congrFun hp i, congrFun hm i]
    simp only [corner, Quad.plus, Quad.minus]
    ring

private theorem exchange (f : Flip T U k) :
    exp (pairLog (fun j => pos (T.B k j)) T.len) +
      exp (pairLog (fun j => pos (-T.B k j)) T.len) = U.len k * T.len k := by
  rw [(parts f).1, (parts f).2, plusLog, minusLog, exp_add, exp_add,
    exp_log (T.positive _), exp_log (T.positive _), exp_log (T.positive _),
    exp_log (T.positive _), T.sideA k f.inside, T.sideB k f.inside,
    T.sideC k f.inside, T.sideD k f.inside, f.other, T.diag k f.inside, ptolemy]

private theorem logExchange (f : Flip T U k) :
    log (U.len k) + log (T.len k) =
      pairLog (fun j => pos (-T.B k j)) T.len + log (1 + exp (pairLog (T.B k) T.len)) := by
  apply Real.exp_injective
  rw [exp_add, exp_log (U.positive _), exp_log (T.positive _), ← exchange f,
    exp_add, exp_log (by positivity : 0 < 1 + exp (pairLog (T.B k) T.len)),
    (parts f).1, (parts f).2, rowLog T f.inside, exp_sub]
  field_simp
  ring

private theorem zeroDiag (T : Chart n I) (i : Edge n) : T.B i i = 0 := by
  have := T.skew i i
  omega

private theorem invertLog (f : Flip T U k) :
    pairLog (U.B k) U.len = -pairLog (T.B k) T.len := by
  unfold pairLog
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = k
  · subst j
    simp [zeroDiag]
  rw [reverseRow f, f.fixed j h, Int.cast_neg, neg_mul]

private theorem changedEntry (f : Flip T U k) {i : Edge n} (hi : i ≠ k) (j : Edge n) :
    (U.B i j : ℝ) * log (U.len j) =
      (T.B i j : ℝ) * log (T.len j) +
      (pos (T.B i k) : ℝ) * ((T.B k j : ℝ) * log (T.len j)) +
      (T.B i k : ℝ) * ((pos (-T.B k j) : ℝ) * log (T.len j)) -
      (if j = k then (T.B i k : ℝ) * (log (U.len k) + log (T.len k)) else 0) := by
  rw [matrixFlip f]
  unfold mutateB
  by_cases hj : j = k
  · subst j
    simp [zeroDiag, pos]
    ring
  have e (x : ℤ) : pos (-x) = pos x - x := by unfold pos; omega
  rw [if_neg (not_or.mpr ⟨hi, hj⟩), if_neg hj, f.fixed j hj, e, e]
  push_cast
  ring

private theorem updateLog (f : Flip T U k) {i : Edge n} (hi : i ≠ k) :
    pairLog (U.B i) U.len = pairLog (T.B i) T.len +
      ((pos (T.B i k) : ℝ) * pairLog (T.B k) T.len -
       (T.B i k : ℝ) * log (1 + exp (pairLog (T.B k) T.len))) := by
  unfold pairLog
  simp only [changedEntry f hi, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, logExchange f]
  unfold pairLog
  ring

private theorem mutateGeom [DecidablePred I] (f : Flip T U k) :
    mutate I (geometricSeed T) k = geometricSeed U := by
  unfold mutate geometricSeed
  congr 1
  · funext i j
    exact (matrixFlip f i j).symm
  · funext i
    by_cases hi : i = k
    · subst i
      simp only [if_true, exchange f, mul_div_cancel_right₀ _ (T.positive k).ne']
    · simp only [if_neg hi, f.fixed i hi]
  · funext i
    by_cases h : I i
    · by_cases hi : i = k
      · subst i
        simp only [if_pos h, if_true, ← dictionary T h, ← dictionary U h, invertLog f, exp_neg]
      · simp only [if_pos h, if_pos f.inside, if_neg hi, ← dictionary T h,
          ← dictionary T f.inside, ← dictionary U h, log_exp, updateLog f hi, ← exp_add]
    · simp only [if_neg h]

end OMA.S_mo_261265_c2

open OMA.S_mo_261265_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_261265_c2.main := by
  intro m J inst T
  constructor
  · intro i hi
    exact congrArg Real.exp (dictionary T hi)
  · intro ks U path
    induction path with
    | nil => rfl
    | cons f _ ih =>
      rw [List.foldl_cons, mutateGeom f]
      exact ih
