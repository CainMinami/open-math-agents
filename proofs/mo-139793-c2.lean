import OMAStatements.S_mo_139793_c2

open Matrix OMA.S_mo_139793_c2

namespace Twisted

@[simp] lemma bar_entry (A : M) (i j : Fin 4) : bar A i j = star (A i j) := rfl
@[simp] lemma bar_bar (A : M) : bar (bar A) = A := by
  ext i j : 1
  simp
@[simp] lemma bar_scale (z : GaussianInt) (A : M) : bar (z • A) = star z • bar A := by
  ext i j : 1
  simp
lemma ii : (⟨0, 1⟩ : GaussianInt) * (⟨0, 1⟩ : GaussianInt) = -1 := by decide
lemma si : star (⟨0, 1⟩ : GaussianInt) = -(⟨0, 1⟩ : GaussianInt) := by decide
@[simp] lemma bar_J : bar (model true) = (model true) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> decide
lemma JJ : (model true) * (model true) = -1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [model, Matrix.mul_apply, Fin.sum_univ_four, one_apply]

/- 先构造非奇异的整交织矩阵。在参数 -i 处矩阵为 2I，
因而行列式多项式不可能在所有整数点上消失。 -/
open Polynomial in
lemma regular (H : M) :
    ∃ t : ℤ, ((1 + (t : GaussianInt) * (⟨0, 1⟩ : GaussianInt)) • (1 : M) + (1 - (t : GaussianInt) * (⟨0, 1⟩ : GaussianInt)) • H).det ≠ 0 := by
  let T : Matrix (Fin 4) (Fin 4) GaussianInt[X] :=
    of fun i j => C ((1 : M) i j + H i j) + X * C ((⟨0, 1⟩ : GaussianInt) * ((1 : M) i j - H i j))
  have ev (a : GaussianInt) : eval a T.det =
      ((1 + a * (⟨0, 1⟩ : GaussianInt)) • (1 : M) + (1 - a * (⟨0, 1⟩ : GaussianInt)) • H).det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j : 1
    simp [RingHom.mapMatrix_apply, T]
    ring
  by_contra! bad
  have zero : T.det = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Int.cast_injective (α := GaussianInt))).mono
    rintro _ ⟨t, rfl⟩
    simp only [Set.mem_ofPred_eq, ev, bad, eval_zero]
  have e := ev (-(⟨0, 1⟩ : GaussianInt))
  rw [zero, eval_zero, neg_mul, ii] at e
  have h : (1 : GaussianInt) - - -1 = 0 := by ring
  rw [h, zero_smul, add_zero, det_smul, det_one] at e
  norm_num at e

lemma start (A : M) (b : Bool) (h : A * bar A = if b then -1 else 1) :
    ∃ P : M, A * bar P = P * model b ∧ P.det ≠ 0 := by
  obtain ⟨t, ht⟩ := regular (if b then -(A * (model true)) else A)
  refine ⟨_, ?_, ht⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
  · change _ = _ * (1 : M)
    simp only [map_add, bar_scale, map_one, star_sub, star_add, star_one, star_mul,
      star_intCast, si, mul_add, Matrix.mul_smul, mul_one, h]
    simp only [neg_mul, mul_comm (⟨0, 1⟩ : GaussianInt), sub_eq_add_neg, neg_neg, add_comm]
  · simp only [map_add, bar_scale, map_one, map_neg, map_mul, bar_J, star_sub,
      star_add, star_one, star_mul, star_intCast, si, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul, mul_neg, neg_mul, ← mul_assoc, h, neg_neg]
    rw [mul_assoc A (model true) (model true), JJ]
    simp [sub_eq_add_neg, add_comm, mul_comm]

lemma doubled (z : GaussianInt) : z + star z = ↑(2 * z.re) := by
  apply Zsqrtd.ext <;> simp
  ring

lemma rotated (z : GaussianInt) : (-(⟨0, 1⟩ : GaussianInt) * z).re = z.im := by
  simp [Zsqrtd.re_mul]

lemma det_col (d : GaussianInt) (hd : d ≠ 0) (R : M) (i j : Fin 4) :
    (d • (1 - single i i (1 : GaussianInt) : M) + R * single j i 1).det = d^3 * R i j := by
  have e : d • (1 - single i i (1 : GaussianInt) : M) + R * single j i 1 =
      (d • (1 : M)).updateCol i (R.col j) := by
    ext a b : 1
    by_cases hb : b = i
    · subst b
      simp [mul_single_apply_same, single_apply, one_apply, eq_comm]
    · rw [Matrix.add_apply, mul_single_apply_of_ne _ _ _ _ _ hb]
      simp [hb, Ne.symm hb]
  rw [e]
  have e' : (d • (1 : M)).updateCol i (d • R.col j) =
      d • ((1 : M).updateCol i (R.col j)) := by
    ext a b : 1
    simp [updateCol_apply]
  have h : ((1 : M).updateCol i (R.col j)).det = R i j := by
    simpa [one_apply, Matrix.col] using! det_updateCol_sum (1 : M) i (R.col j)
  apply mul_left_cancel₀ hd
  rw [← det_updateCol_smul, e', det_smul, h, Fintype.card_fin]
  ring

def mask (k l : Fin 4) : M := 1 - single k k 1 - single l l 1

lemma maskJ (k l : Fin 4) (h : (k = 0 ∧ l = 1) ∨ (k = 2 ∧ l = 3)) :
    (model true) * bar (mask k l) = mask k l * (model true) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ext i j : 1 <;>
    fin_cases i <;> fin_cases j <;>
    simp [mask, model, Matrix.mul_apply, Fin.sum_univ_four, single_apply, one_apply]

set_option maxHeartbeats 1200000 in
lemma det_pair (d : GaussianInt) (R : M) (k l j : Fin 4)
    (h : (k = 0 ∧ l = 1) ∨ (k = 2 ∧ l = 3)) :
    (d • mask k l + (R * single j k 1 - (model true) * bar (R * single j k 1) * (model true))).det =
      d^2 * (↑(Zsqrtd.norm (R k j) + Zsqrtd.norm (R l j)) : GaussianInt) := by
  rw [Int.cast_add, Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj]
  have ms (a b c : Fin 4) : (R * single j a 1 : M) b c = if c = a then R b j else 0 := by
    by_cases hc : c = a
    · subst c; simp [mul_single_apply_same]
    · rw [mul_single_apply_of_ne _ _ _ _ _ hc, if_neg hc]
  have entry (a b : Fin 4) :
      ((model true) * bar (R * single j k 1) * (model true)) a b =
      (∑ t, (model true) a t * star (R t j)) * (model true) k b := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_apply]
      simp only [bar_entry, ms, if_true]
    · intro c _ hc
      rw [Matrix.mul_apply]
      simp only [bar_entry, ms, if_neg hc, star_zero, mul_zero, Finset.sum_const_zero, zero_mul]
    · simp
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [det_succ_row_zero, Fin.sum_univ_four] <;>
    simp only [det_fin_three, submatrix_apply, Matrix.add_apply, Matrix.sub_apply, entry, ms] <;>
    simp [Fin.sum_univ_four, mask, model, one_apply, Fin.succAbove] <;> ring

lemma nearest (d : ℤ) (hd : 0 < d) (a : ℤ) :
    ∃ b : ℤ, (2 * (a - d * b))^2 ≤ d^2 := by
  have h := Int.emod_add_mul_ediv a d
  have h₁ := Int.emod_nonneg a hd.ne'
  have h₂ := Int.emod_lt_of_pos a hd
  by_cases hc : 2 * (a % d) ≤ d
  · refine ⟨a / d, ?_⟩
    rw [show a - d * (a / d) = a % d by omega]
    nlinarith
  · refine ⟨a / d + 1, ?_⟩
    rw [show a - d * (a / d + 1) = a % d - d by linarith]
    nlinarith

def small (d : ℤ) (z : GaussianInt) := (2 * z.re)^2 ≤ d^2 ∧ (2 * z.im)^2 ≤ d^2

lemma reduceEntries (d : ℤ) (hd : 0 < d) (Q : M) :
    ∃ R : M, ∀ i j, small d ((Q - (d : GaussianInt) • R) i j) := by
  choose f hf using nearest d hd
  refine ⟨of fun i j => ⟨f (Q i j).re, f (Q i j).im⟩, fun i j => ?_⟩
  simp [small, hf]

lemma boundary (d x : ℤ) (hx : x^2 ≤ d^2) (h : x = 0 ∨ d^2 ≤ x^2) :
    d ∣ x := by
  rcases h with rfl | h
  · exact dvd_zero _
  have e : (x - d) * (x + d) = 0 := by nlinarith
  rcases mul_eq_zero.mp e with e | e
  · rw [sub_eq_zero.mp e]
  · rw [show x = -d by omega]; simp

def half (d : ℤ) (z : GaussianInt) := d ∣ 2 * z.re ∧ d ∣ 2 * z.im

lemma fourSquares (d : ℤ) (z w : GaussianInt) (hz : small d z) (hw : small d w)
    (h : Zsqrtd.norm z + Zsqrtd.norm w = 0 ∨ d^2 ≤ Zsqrtd.norm z + Zsqrtd.norm w) : half d z ∧ half d w := by
  obtain ⟨a,b⟩ := hz
  obtain ⟨c,e⟩ := hw
  simp only [Zsqrtd.norm_def] at h
  have solve (x : ℤ) (h₁ : (2*x)^2 ≤ d^2)
      (h₂ : x^2 ≤ z.re*z.re + z.im*z.im + w.re*w.re + w.im*w.im)
      (h₃ : 4*(z.re*z.re + z.im*z.im + w.re*w.re + w.im*w.im) ≤ (2*x)^2 + 3*d^2) :
      d ∣ 2*x := by
    apply boundary _ _ h₁
    rcases h with h | h
    · left; nlinarith
    · right; nlinarith
  exact ⟨⟨solve _ a (by nlinarith) (by nlinarith), solve _ b (by nlinarith) (by nlinarith)⟩,
    ⟨solve _ c (by nlinarith) (by nlinarith), solve _ e (by nlinarith) (by nlinarith)⟩⟩

/- 在非奇异整交织矩阵中取行列式范数最小的 P。
以 d = Zsqrtd.norm(det P) 清除分母，令 Q = dP⁻¹。 -/
structure Minimal (A : M) (b : Bool) (P Q : M) (d : ℤ) : Prop where
  pos : 0 < d
  inter : A * bar P = P * model b
  inv : P * Q = (d : GaussianInt) • (1 : M)
  rev : Q * P = (d : GaussianInt) • (1 : M)
  least : ∀ T : M, A * bar T = T * model b → T.det ≠ 0 → Zsqrtd.norm P.det ≤ Zsqrtd.norm T.det

lemma minimize (A : M) (b : Bool) (h : A * bar A = if b then -1 else 1) :
    ∃ P Q d, Minimal A b P Q d := by
  classical
  let p := fun n : ℕ => ∃ P : M, A * bar P = P * model b ∧ P.det ≠ 0 ∧ (Zsqrtd.norm P.det).toNat = n
  have ex : ∃ n, p n := by
    obtain ⟨P,hp,h₀⟩ := start A b h
    exact ⟨_, P,hp,h₀,rfl⟩
  obtain ⟨P,hp,h₀,he⟩ := Nat.find_spec ex
  refine ⟨P, star P.det • P.adjugate, Zsqrtd.norm P.det, ?_, hp, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (GaussianInt.norm_nonneg _) (Ne.symm (mt GaussianInt.norm_eq_zero.mp h₀))
  · rw [Matrix.mul_smul, mul_adjugate, smul_smul, Zsqrtd.norm_eq_mul_conj, mul_comm]
  · rw [Matrix.smul_mul, adjugate_mul, smul_smul, Zsqrtd.norm_eq_mul_conj, mul_comm]
  · intro T hT hT₀
    have low := Nat.find_min' ex (m := (Zsqrtd.norm T.det).toNat) ⟨T,hT,hT₀,rfl⟩
    have := GaussianInt.norm_nonneg T.det
    omega

variable {A P Q : M} {b : Bool} {d : ℤ}

lemma reverse_inter (hp : A * bar P = P * model b) (hd : d ≠ 0)
    (h₁ : P * Q = (d : GaussianInt) • (1 : M)) (h₂ : Q * P = (d : GaussianInt) • (1 : M)) :
    Q * A = model b * bar Q := by
  have e := congrArg (fun X => Q * X * bar Q) hp
  change Q * (A * bar P) * bar Q = Q * (P * model b) * bar Q at e
  rw [← mul_assoc Q A, mul_assoc (Q * A), ← map_mul, h₁, bar_scale, star_intCast, map_one,
    Matrix.mul_smul, mul_one, ← mul_assoc Q P, h₂, Matrix.smul_mul, one_mul,
    Matrix.smul_mul] at e
  exact smul_right_injective M (show (d : GaussianInt) ≠ 0 by exact_mod_cast hd) e

lemma gap (m : Minimal A b P Q d) (T : M) (hT : A * bar T = T * model b)
    (u v x : ℤ) (hu : 0 < u) (e : d^4 = u*v) (detT : (Q*T).det = (↑(u*x) : GaussianInt)) :
    x = 0 ∨ v^2 ≤ x^2 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have h₀ : T.det ≠ 0 := by
    intro ht
    rw [det_mul, ht, mul_zero] at detT
    exact (mul_ne_zero hu.ne' hx) (by exact_mod_cast detT.symm)
  have le : Zsqrtd.norm (Q*P).det ≤ Zsqrtd.norm (Q*T).det := by
    rw [det_mul, det_mul, Zsqrtd.norm_mul, Zsqrtd.norm_mul]
    exact mul_le_mul_of_nonneg_left (m.least T hT h₀) (GaussianInt.norm_nonneg _)
  rw [m.rev, det_smul, det_one, mul_one, Fintype.card_fin, ← Int.cast_pow, e, detT,
    Zsqrtd.norm_intCast, Zsqrtd.norm_intCast] at le
  apply le_of_mul_le_mul_left _ (show 0 < u^2 by positivity)
  calc
    _ = u * v * (u * v) := by ring
    _ ≤ u * x * (u * x) := le
    _ = _ := by ring

lemma bar_single (i j : Fin 4) : bar (single i j 1) = single i j 1 := by
  ext a b : 1
  simp [single_apply, apply_ite star]

/- 正号分支用 y + A · bar y 替换一列。再将 y 乘以 -i，得到虚部的估计。 -/
lemma positiveGap (m : Minimal A false P Q d) (h : A * bar A = 1)
    (Y : M) (i j : Fin 4) :
    2 * ((Q*Y : M) i j).re = 0 ∨ d^2 ≤ (2 * ((Q*Y : M) i j).re)^2 := by
  let T : M := P * (1 - single i i 1) + (Y + A * bar Y) * single j i 1
  have hp : A * bar P = P := by simpa [model] using m.inter
  have hq : Q * A = bar Q := by
    simpa [model] using reverse_inter m.inter m.pos.ne' m.inv m.rev
  have ht : A * bar T = T * model false := by
    simp only [T, model, mul_one, map_add, map_mul, map_sub, map_one, bar_single, bar_bar]
    rw [mul_add, ← mul_assoc, hp, ← mul_assoc A, mul_add, ← mul_assoc, h, one_mul, add_comm (A * bar Y)]
  have hd := m.pos
  refine gap m T ht (d^3) d _ (by positivity) (by ring) ?_
  dsimp only [T]
  rw [mul_add, ← mul_assoc, m.rev, Matrix.smul_mul, one_mul, ← mul_assoc Q,
    mul_add Q, ← mul_assoc Q A, hq, ← map_mul, det_col _ (by exact_mod_cast hd.ne'),
    Matrix.add_apply, bar_entry, doubled, Int.cast_mul (d^3), Int.cast_pow]

/- 负号分支同时替换一对列为 y 和 A · bar y。
对应的二阶行列式是两个高斯范数之和。 -/
lemma negativeGap (m : Minimal A true P Q d) (h : A * bar A = -1)
    (Y : M) (k l j : Fin 4) (hk : (k = 0 ∧ l = 1) ∨ (k = 2 ∧ l = 3)) :
    Zsqrtd.norm ((Q*Y : M) k j) + Zsqrtd.norm ((Q*Y : M) l j) = 0 ∨ d^2 ≤ Zsqrtd.norm ((Q*Y : M) k j) + Zsqrtd.norm ((Q*Y : M) l j) := by
  let X : M := Y * single j k 1
  let T : M := P * mask k l + (X - A * bar X * (model true))
  have hq := reverse_inter m.inter m.pos.ne' m.inv m.rev
  have ht : A * bar T = T * (model true) := by
    dsimp only [T]
    rw [map_add, map_sub, map_mul bar P, map_mul bar (A * bar X), map_mul bar A, bar_bar, bar_J, mul_add,
      ← mul_assoc, m.inter, mul_assoc, maskJ k l hk, ← mul_assoc, mul_sub,
      ← mul_assoc A, ← mul_assoc A, h, neg_one_mul, neg_mul, sub_neg_eq_add, add_mul,
      sub_mul, mul_assoc (A * bar X), JJ, mul_neg_one, sub_neg_eq_add, add_comm (A * bar X)]
  have hd := m.pos
  have hg : Zsqrtd.norm ((Q*Y : M) k j) + Zsqrtd.norm ((Q*Y : M) l j) = 0 ∨
      (d^2)^2 ≤ (Zsqrtd.norm ((Q*Y : M) k j) + Zsqrtd.norm ((Q*Y : M) l j))^2 := by
    refine gap m T ht (d^2) (d^2) _ (by positivity) (by ring) ?_
    dsimp only [T]
    rw [mul_add, ← mul_assoc, m.rev, Matrix.smul_mul, one_mul, mul_sub, ← mul_assoc Q (A * bar X),
      ← mul_assoc Q A, hq, mul_assoc (model true) (bar Q), ← map_mul, show Q*X = Q*Y*single j k 1 from
        (mul_assoc Q Y _).symm, det_pair _ _ _ _ _ hk, Int.cast_mul, Int.cast_pow]
  rcases hg with he|he
  · exact Or.inl he
  right
  nlinarith [GaussianInt.norm_nonneg ((Q*Y : M) k j), GaussianInt.norm_nonneg ((Q*Y : M) l j)]

lemma allHalf (m : Minimal A b P Q d) (h : A * bar A = if b then -1 else 1)
    (Y : M) (hy : ∀ i j, small d ((Q * Y : M) i j)) :
    ∀ i j, half d ((Q * Y : M) i j) := by
  intro i j
  cases b
  · have h₁ := positiveGap m h Y i j
    have h₂ := positiveGap m h ((-(⟨0, 1⟩ : GaussianInt)) • Y) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, rotated] at h₂
    exact ⟨boundary _ _ (hy i j).1 h₁, boundary _ _ (hy i j).2 h₂⟩
  · have h₁ := fourSquares _ _ _ (hy 0 j) (hy 1 j)
      (negativeGap m h Y 0 1 j (Or.inl ⟨rfl,rfl⟩))
    have h₂ := fourSquares _ _ _ (hy 2 j) (hy 3 j)
      (negativeGap m h Y 2 3 j (Or.inr ⟨rfl,rfl⟩))
    fin_cases i
    · exact h₁.1
    · exact h₁.2
    · exact h₂.1
    · exact h₂.2

lemma halfFactor (z : GaussianInt) (h : half d z) : ∃ w : GaussianInt, 2 * z = (d : GaussianInt) * w := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
  refine ⟨⟨a,b⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [two_mul] at * <;> assumption

/- 把 Q 的每个实、虚坐标模 d 约化到闭区间 [-d/2, d/2]。
极小性迫使每个余数都在中心或端点，故 2P⁻¹ 为整矩阵。 -/
lemma factor (m : Minimal A b P Q d) (h : A * bar A = if b then -1 else 1) :
    ∃ S : M, (2 : GaussianInt) • Q = (d : GaussianInt) • S := by
  obtain ⟨R,hr⟩ := reduceEntries d m.pos Q
  let Y := 1 - P * R
  have e : Q * Y = Q - (d : GaussianInt) • R := by
    rw [show Y = 1 - P * R from rfl, mul_sub, mul_one, ← mul_assoc, m.rev, Matrix.smul_mul, one_mul]
  have hh := allHalf m h Y (by rw [e]; exact hr)
  rw [e] at hh
  choose f hf using fun i j => halfFactor _ (hh i j)
  have eq : (2 : GaussianInt) • (Q - (d : GaussianInt) • R) = (d : GaussianInt) • (of f : M) := by
    ext i j : 1
    exact hf i j
  refine ⟨of f + (2 : GaussianInt) • R, ?_⟩
  rw [smul_sub, sub_eq_iff_eq_add] at eq
  rw [eq, smul_add, smul_comm (2 : GaussianInt) (d : GaussianInt)]

lemma existsLabel (A : M) (h : Omega A) : (labels A).Nonempty := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, A * bar A = if b then -1 else 1 := by
    rcases h.2 with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨P,Q,d,m⟩ := minimize A b hb
  obtain ⟨S,hs⟩ := factor m hb
  have hd : (d : GaussianInt) ≠ 0 := by exact_mod_cast m.pos.ne'
  refine ⟨(b, code S), P, S, ⟨m.inter, ?_, ?_⟩, rfl⟩
  · apply smul_right_injective M hd
    change (d : GaussianInt) • (P * S) = _
    rw [← Matrix.mul_smul, ← hs, Matrix.mul_smul, m.inv, smul_comm]
  · apply smul_right_injective M hd
    change (d : GaussianInt) • (S * P) = _
    rw [← Matrix.smul_mul, ← hs, Matrix.smul_mul, m.rev, smul_comm]

/- 码相等保证 PS 和 RQ 均可整除以 2。相除后所得的两个矩阵互逆。 -/
lemma bitFactor (x y : GaussianInt)
    (e : ((x.re : ZMod 2), (x.im : ZMod 2)) = ((y.re : ZMod 2), (y.im : ZMod 2))) :
    ∃ z : GaussianInt, y = x + 2*z := by
  obtain ⟨hr,hi⟩ := Prod.mk.inj e
  obtain ⟨r,hr⟩ := (ZMod.intCast_eq_intCast_iff _ _ _ |>.mp hr).dvd
  obtain ⟨s,hi⟩ := (ZMod.intCast_eq_intCast_iff _ _ _ |>.mp hi).dvd
  refine ⟨⟨r,s⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [two_mul] <;> omega

lemma lift_code {S : M} (he : code S ⊆ code Q) :
    ∃ X Y : M, S = Q * X + (2 : GaussianInt) • Y := by
  have col (j : Fin 4) : ∃ v, bits (Q *ᵥ v) = bits (S.col j) := by
    apply he
    exact ⟨Pi.single j 1, by simp only [mulVec_single_one]⟩
  choose f hf using col
  choose g hg using fun i j => bitFactor _ _ (congrFun (hf j) i)
  exact ⟨of (fun i j => f j i), of g, Matrix.ext fun i j => hg i j⟩

lemma transition {S : M} (hf : frame A b P Q) (he : code S ⊆ code Q) :
    ∃ U : M, P * S = (2 : GaussianInt) • U := by
  obtain ⟨X,Y,h⟩ := lift_code he
  refine ⟨X + P * Y, ?_⟩
  rw [h, mul_add, ← mul_assoc, hf.2.1, Matrix.smul_mul, one_mul, Matrix.mul_smul, smul_add]

lemma cancel_two {X Y : M} (e : (2 : GaussianInt) • X = (2 : GaussianInt) • Y) : X = Y :=
  smul_right_injective M (show (2 : GaussianInt) ≠ 0 by norm_num) e

variable {B R S : M}

lemma matchFrames (ha : frame A b P Q) (hb : frame B b R S) (he : code Q = code S) :
    similar A B := by
  obtain ⟨U,hu⟩ := transition ha he.ge
  obtain ⟨V,hv⟩ := transition hb he.le
  have uv : U * V = 1 := by
    apply cancel_two
    apply cancel_two
    rw [← Matrix.smul_mul, ← hu, ← Matrix.mul_smul, ← hv, ← mul_assoc,
      mul_assoc P S R, hb.2.2, Matrix.mul_smul, mul_one, Matrix.smul_mul, ha.2.1]
  have hr : S * B = model b * bar S := by
    apply reverse_inter (d := 2) hb.1 (by decide) <;> norm_num [hb.2.1, hb.2.2]
  have intertwine : U * B = A * bar U := by
    apply cancel_two
    rw [← Matrix.smul_mul, ← hu, mul_assoc, hr, ← mul_assoc P, ← ha.1, mul_assoc, ← map_mul,
      hu, bar_scale, star_ofNat, Matrix.mul_smul]
  refine ⟨⟨U,V,uv,mul_eq_one_comm.mp uv⟩, ?_⟩
  change B = V * A * bar U
  rw [mul_assoc, ← intertwine, ← mul_assoc, mul_eq_one_comm.mp uv, one_mul]

lemma unitRight (U : Mˣ) : (U : M) * ↑(U⁻¹) = 1 := U.val_inv

lemma sameCode (Q : M) (U : Mˣ) : code (Q * ↑U) = code Q := by
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(U : M) *ᵥ v, by simp only [mulVec_mulVec]⟩
  · rintro ⟨v,rfl⟩
    exact ⟨(↑(U⁻¹) : M) *ᵥ v, by simp only [mulVec_mulVec, mul_assoc, unitRight U, mul_one]⟩

lemma transport (h : similar A B) : labels A ⊆ labels B := by
  obtain ⟨U,rfl⟩ := h
  rintro ⟨b,c⟩ ⟨P,Q,hf,rfl⟩
  refine ⟨(↑(U⁻¹) : M) * P, Q * (U : M), ⟨?_, ?_, ?_⟩, sameCode Q U⟩
  · rw [map_mul, ← mul_assoc, mul_assoc _ (bar ↑U), ← map_mul, unitRight U, map_one,
      mul_one, mul_assoc, hf.1, ← mul_assoc]
  · rw [← mul_assoc, mul_assoc _ P, hf.2.1, Matrix.mul_smul, mul_one, Matrix.smul_mul,
      (show (↑(U⁻¹) : M) * ↑U = 1 from U.inv_val)]
  · rw [← mul_assoc, mul_assoc Q, unitRight U, mul_one, hf.2.2]

lemma symmetric (h : similar A B) : similar B A := by
  obtain ⟨U,rfl⟩ := h
  refine ⟨U⁻¹, ?_⟩
  rw [inv_inv, ← mul_assoc, ← mul_assoc, unitRight U, one_mul, mul_assoc, ← map_mul,
    unitRight U, map_one, mul_one]

lemma common (h : (labels A ∩ labels B).Nonempty) : similar A B := by
  obtain ⟨⟨b,c⟩, ⟨P,Q,ha,e⟩, ⟨R,S,hb,f⟩⟩ := h
  exact matchFrames ha hb (e.trans f.symm)

/- 从二进制码还原整格。模 2 时乘 i 交换实虚位，共轭保持所有位。 -/

lemma bits_zero : bits 0 = 0 := by
  ext i <;> simp [bits]

lemma bits_add (v w : (Fin 4 → GaussianInt)) : bits (v + w) = bits v + bits w := by
  ext i <;> simp [bits]

lemma bits_scale (z : GaussianInt) (v : (Fin 4 → GaussianInt)) :
    bits (z • v) = (z.re : ZMod 2) • bits v + (z.im : ZMod 2) • swapBits (bits v) := by
  ext i <;> simp [bits, swapBits, Zsqrtd.re_mul, Zsqrtd.im_mul,
    ZMod.neg_eq_self_mod_two]

lemma bits_surj : Function.Surjective bits := by
  intro w
  refine ⟨fun i => ⟨(w i).1.val, (w i).2.val⟩, ?_⟩
  ext i <;> simp [bits]

lemma bits_model (b : Bool) (v : (Fin 4 → GaussianInt)) :
    bits (model b *ᵥ star v) = permute b (bits v) := by
  cases b <;> ext i <;> fin_cases i <;>
    simp [bits, model, permute, mulVec, dotProduct, Fin.sum_univ_four, one_apply,
      ZMod.neg_eq_self_mod_two]

lemma conjVec (Q : M) (v : (Fin 4 → GaussianInt)) :
    star (Q *ᵥ v) = bar Q *ᵥ star v := by
  funext i
  simp [mulVec, dotProduct]

lemma checkCode {A P Q : M} {b : Bool} (hf : frame A b P Q) :
    admissible b (code Q) := by
  constructor
  · refine ⟨{ carrier := code Q
              zero_mem' := ⟨0, by simp only [mulVec_zero, bits_zero]⟩
              add_mem' := ?_
              smul_mem' := ?_ }, rfl⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x+y, by simp only [mulVec_add, bits_add]⟩
    · rintro a _ ⟨x,rfl⟩
      exact ⟨(⟨a.val,0⟩ : GaussianInt) • x, by simp [mulVec_smul, bits_scale]⟩
  · rintro _ ⟨x,rfl⟩
    constructor
    · exact ⟨(⟨0, 1⟩ : GaussianInt) • x, by simp [mulVec_smul, bits_scale]⟩
    · have hq : Q * A = model b * bar Q := by
        apply reverse_inter (d := 2) hf.1 (by decide) <;> norm_num [hf.2.1, hf.2.2]
      refine ⟨A *ᵥ star x, ?_⟩
      simp only [← bits_model, conjVec, mulVec_mulVec, hq]

/- 码的原像包含 2L，因而满秩。利用 ℤ[i] 是主理想整环，选取原像的基。 -/
lemma latticeBasis (L : Submodule GaussianInt (Fin 4 → GaussianInt)) (h : ∀ v : (Fin 4 → GaussianInt), (2 : GaussianInt) • v ∈ L) :
    ∃ Q : M, Function.Injective Q.mulVec ∧ ∀ w, w ∈ L ↔ ∃ v, Q *ᵥ v = w := by
  let f : (Fin 4 → GaussianInt) →ₗ[GaussianInt] L := ((2 : GaussianInt) • (LinearMap.id : (Fin 4 → GaussianInt) →ₗ[GaussianInt] (Fin 4 → GaussianInt))).codRestrict L h
  have hi : Function.Injective f := by
    intro u v e
    exact smul_right_injective (Fin 4 → GaussianInt) (show (2 : GaussianInt) ≠ 0 by norm_num) (congrArg Subtype.val e)
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) L.finrank_le
  let e : (Fin 4 → GaussianInt) ≃ₗ[GaussianInt] L := LinearEquiv.ofFinrankEq (Fin 4 → GaussianInt) L he
  let Q : M := LinearMap.toMatrix' (L.subtype.comp e.toLinearMap)
  have q (v : (Fin 4 → GaussianInt)) : Q *ᵥ v = (e v).val := LinearMap.toMatrix'_mulVec _ _
  refine ⟨Q, fun x y hxy => e.injective (Subtype.ext ?_), fun w => ⟨?_, ?_⟩⟩
  · rwa [← q, ← q]
  · intro hw
    refine ⟨e.symm ⟨w,hw⟩, ?_⟩
    rw [q, e.apply_symm_apply]
  · rintro ⟨v,rfl⟩
    rw [q]
    exact (e v).property

lemma buildFrame {Q : M} {b : Bool} (hi : Function.Injective Q.mulVec)
    (h₂ : ∀ v : (Fin 4 → GaussianInt), ∃ w, Q *ᵥ w = (2 : GaussianInt) • v)
    (hs : ∀ v : (Fin 4 → GaussianInt), ∃ w, Q *ᵥ w = model b *ᵥ star (Q *ᵥ v)) :
    ∃ A P, Omega A ∧ frame A b P Q := by
  have cancel {X Y : M} (h : Q * X = Q * Y) : X = Y := by
    apply Matrix.ext_of_mulVec_single
    intro i
    apply hi
    rw [mulVec_mulVec, mulVec_mulVec, h]
  choose f hf using h₂
  let P : M := of fun i j => f (Pi.single j 1) i
  have hqp : Q * P = (2 : GaussianInt) • (1 : M) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, mulVec_single_one P, smul_mulVec, one_mulVec]
    exact hf _
  have hpq : P * Q = (2 : GaussianInt) • (1 : M) := by
    apply cancel
    rw [← mul_assoc, hqp, Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]
  choose g hg using hs
  let A : M := of fun i j => g (Pi.single j 1) i
  have hqa : Q * A = model b * bar Q := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, mulVec_single_one A, ← mulVec_mulVec, mulVec_single_one]
    have e := hg (Pi.single i 1)
    rw [mulVec_single_one] at e
    exact e
  have hap : A * bar P = P * model b := by
    apply cancel
    rw [← mul_assoc, hqa, mul_assoc, ← map_mul, hqp, bar_scale, star_ofNat,
      map_one, Matrix.mul_smul, mul_one, ← mul_assoc, hqp, Matrix.smul_mul, one_mul]
  have sq : A * bar A = if b then -1 else 1 := by
    apply cancel
    rw [← mul_assoc, hqa, mul_assoc, ← map_mul, hqa, map_mul, bar_bar, ← mul_assoc]
    cases b
    · simp [model]
    · rw [bar_J, JJ]
      simp
  have unit (B : M) (h : A * B = 1) : IsUnit A :=
    ⟨⟨A,B,h,mul_eq_one_comm.mp h⟩,rfl⟩
  refine ⟨A,P,?_,hap,hpq,hqp⟩
  cases b
  · exact ⟨unit (bar A) sq, Or.inl sq⟩
  · change A * bar A = -1 at sq
    exact ⟨unit (-bar A) (by rw [mul_neg, sq, neg_neg]), Or.inr sq⟩

lemma allCodes (b : Bool) (C : Set Word8) :
    admissible b C ↔ ∃ A, Omega A ∧ (b, C) ∈ labels A := by
  constructor
  · rintro ⟨⟨W,rfl⟩,hs⟩
    let L : Submodule GaussianInt (Fin 4 → GaussianInt) :=
      { carrier := {v | bits v ∈ W}
        zero_mem' := by change bits 0 ∈ W; rw [bits_zero]; exact W.zero_mem
        add_mem' := by
          intro x y hx hy
          change bits (x+y) ∈ W
          rw [bits_add]
          exact W.add_mem hx hy
        smul_mem' := by
          intro z x hx
          change bits (z • x) ∈ W
          rw [bits_scale]
          exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ (hs (bits x) hx).1) }
    have h₂ (v : (Fin 4 → GaussianInt)) : (2 : GaussianInt) • v ∈ L := by
      change bits ((2 : GaussianInt) • v) ∈ W
      rw [bits_scale, show (2 : GaussianInt) = ⟨2,0⟩ by decide]
      simp [show (2 : ZMod 2) = 0 by decide]
    obtain ⟨Q,hi,hq⟩ := latticeBasis L h₂
    have mem (x : (Fin 4 → GaussianInt)) : bits (Q *ᵥ x) ∈ W := (hq _).mpr ⟨x,rfl⟩
    have stable (x : (Fin 4 → GaussianInt)) : model b *ᵥ star (Q *ᵥ x) ∈ L := by
      change bits (model b *ᵥ star (Q *ᵥ x)) ∈ W
      rw [bits_model]
      exact (hs _ (mem x)).2
    obtain ⟨A,P,ha,hf⟩ := buildFrame hi (fun v => (hq _).mp (h₂ v))
      (fun v => (hq _).mp (stable v))
    refine ⟨A,ha,P,Q,hf,Set.ext fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨v,rfl⟩
      exact mem v
    · intro hw
      obtain ⟨v,rfl⟩ := bits_surj w
      obtain ⟨x,hx⟩ := (hq v).mp hw
      exact ⟨x,congrArg bits hx⟩
  · rintro ⟨A,_,P,Q,hf,he⟩
    change code Q = C at he
    rw [← he]
    exact checkCode hf

end Twisted

open Twisted in
theorem OMA.solution : type_of% @OMA.S_mo_139793_c2.main := by
  refine ⟨allCodes, existsLabel, fun A B ha _ => ?_⟩
  have eq (h : similar A B) := Set.Subset.antisymm (transport h) (transport (symmetric h))
  have meet (h : labels A = labels B) : (labels A ∩ labels B).Nonempty := by
    rw [← h, Set.inter_self]
    exact existsLabel A ha
  exact ⟨⟨eq, fun h => common (meet h)⟩, ⟨fun h => meet (eq h), common⟩⟩
