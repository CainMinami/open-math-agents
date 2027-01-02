import OMAStatements.S_mo_431996_c2

/-!
记 X = CAC，Y = CBC，则 X + Y = C²。先对 f(x) = 1 - (1+x)⁻¹ 证明
  Tr(X f(X) B) ≤ Tr(X T Y T) ≤ Tr(f(Y) X)，其中 T = (I+C²)^(-1/2)。
左侧估计使用 Schur 补和两次迹重排，右侧估计控制交换子产生的误差。
将 C 替换为 t^(-1/2) C，再用分数幂的积分表示。只需对加上单位阵后的
正定矩阵求逆，因此允许 A、B、C 奇异。
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal
open Matrix MeasureTheory Set
noncomputable section
namespace TraceBound

variable {n : ℕ}
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

private def tr (x : Mat n) := x.trace.re
private lemma sub (x y : Mat n) : tr (x - y) = tr x - tr y := by simp [tr]
private lemma add (x y : Mat n) : tr (x + y) = tr x + tr y := by simp [tr]
private lemma cyc (x y : Mat n) : tr (x * y) = tr (y * x) := by rw [tr, trace_mul_comm, tr]
private lemma pos {x : Mat n} (hx : 0 ≤ x) : 0 ≤ tr x :=
  (Complex.nonneg_iff.mp hx.posSemidef.trace_nonneg).1

private lemma sa {x : Mat n} (hx : 0 ≤ x) : star x = x := hx.isSelfAdjoint.star_eq

private lemma sand {x y : Mat n} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y * x := by
  simpa only [sa hx] using star_left_conjugate_nonneg hy x

private lemma pair {x y : Mat n} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ tr (x * y) := by
  obtain ⟨z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [mul_assoc, cyc]
  exact pos (star_right_conjugate_nonneg hy z)

private lemma quad {x y : Mat n} (hx : 0 ≤ x) (hy : 0 ≤ y) (z : Mat n) :
    0 ≤ tr (star z * x * z * y) := pair (star_left_conjugate_nonneg hx z) hy

private lemma traceSquare {x : Mat n} (h : star x = x) : 0 ≤ tr (x * x) := by
  simpa only [h] using pos (star_mul_self_nonneg x)

private lemma squareNonneg {x : Mat n} (hx : 0 ≤ x) : 0 ≤ x * x :=
  (Commute.refl x).mul_nonneg hx hx

private def res (x : Mat n) := Ring.inverse (1 + x)

private lemma shift {x : Mat n} (hx : 0 ≤ x) : IsStrictlyPositive (1 + x) :=
  (show IsStrictlyPositive (1 : Mat n) from ⟨zero_le_one, isUnit_one⟩).add_nonneg hx

private lemma resPos {x : Mat n} (hx : 0 ≤ x) : 0 ≤ res x :=
  (shift hx).ringInverse.nonneg

private lemma invL {x : Mat n} (hx : 0 ≤ x) : res x * (1 + x) = 1 :=
  Ring.inverse_mul_cancel _ (shift hx).isUnit

private lemma invR {x : Mat n} (hx : 0 ≤ x) : (1 + x) * res x = 1 :=
  Ring.mul_inverse_cancel _ (shift hx).isUnit

private lemma rcomm {x y : Mat n} (hx : 0 ≤ x) (h : Commute x y) : Commute (res x) y := by
  have e := ((Commute.one_left y).add_left h).eq
  show res x * y = y * res x
  apply (shift hx).isUnit.mul_right_cancel
  rw [mul_assoc, ← e, ← mul_assoc, invL hx, one_mul, mul_assoc, invL hx, mul_one]

private lemma scomm {x y : Mat n} (h : Commute x y) : Commute (CFC.sqrt x) y := by
  rw [CFC.sqrt_eq_cfc]
  exact h.cfc_nnreal _

private lemma post {x y z : Mat n} (h : x * y = z) (w : Mat n) : x * (y * w) = z * w := by
  rw [← mul_assoc, h]

private lemma rot (x y z : Mat n) : tr (x * (y * z)) = tr (y * (z * x)) := by
  rw [cyc, mul_assoc]

private lemma r1 (x y z w : Mat n) : tr (x * (y * (z * w))) = tr (y * (z * (w * x))) := by
  rw [cyc, mul_assoc, mul_assoc]

/- 展开 J - H H* 的平方，再用 H* H ≤ J 估计 Tr((H* H)²)。 -/
private lemma contraction {J H : Mat n} (hj : 0 ≤ J) (hh : 0 ≤ J - star H * H) :
    tr (J * (H * star H)) ≤ tr (J * J) := by
  have a := traceSquare (x := J - H * star H) (by simp only [star_sub, star_mul, star_star, sa hj])
  have b := pair hh hj
  have c := pair hh (star_mul_self_nonneg H)
  simp only [mul_sub, sub_mul, sub, mul_assoc] at a b c
  rw [rot H (star H) J, rot (star H) J H,
      r1 H (star H) H (star H)] at a
  rw [rot J (star H) H] at c
  linarith only [a, b, c]

/- 对角块为 J 和 1-J 的半正定分块矩阵给出 J ≥ V W V。 -/
private lemma schur {U C K J V W : Mat n} (hu : 0 ≤ U) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (ha : 0 ≤ 1 - U * U)
    (hck : Commute C K) (hj : J = U * (C * K * C) * U) (he : V = U * (C * K) * U)
    (hz : 1 - J = 1 - U * U + U * K * U) (hi : (1 - J) * W = 1) :
    0 ≤ J - V * W * V := by
  let Z := W * V
  have ez : (1 - J) * Z = V := by rw [show Z = W * V from rfl, ← mul_assoc, hi, one_mul]
  have p := add_nonneg (star_left_conjugate_nonneg hk (C * U - U * Z))
    (star_left_conjugate_nonneg ha Z)
  have e : star (C * U - U * Z) * K * (C * U - U * Z) +
      star Z * (1 - U * U) * Z =
      J - V * Z - star Z * V + star Z * ((1 - J) * Z) := by
    rw [hz, hj, he, star_sub, star_mul, star_mul, sa hu, sa hc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, mul_assoc, hck.symm.left_comm, hck.symm.eq]
    abel
  rw [e, ez, sub_add_cancel] at p
  simpa only [Z, mul_assoc] using p

private lemma loss {J V W : Mat n} (hj : 0 ≤ J) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hi : (1 - J) * W = 1) (hd : 0 ≤ J - V * W * V) :
    tr (V * W * V) ≤ tr (V * V) + tr (J * J) := by
  let D := CFC.sqrt W
  have dd : D * D = W := CFC.sqrt_mul_sqrt_self W hw
  have ds : star D = D := sa (CFC.sqrt_nonneg _)
  have jw : J * W = W - 1 := by
    rw [sub_mul, one_mul] at hi
    calc
      _ = W - (W - J * W) := (sub_sub_cancel _ _).symm
      _ = _ := by rw [hi]
  have wj : W * J = W - 1 := by
    simpa only [star_sub, star_one, star_mul, sa hw, sa hj] using congrArg star jw
  have dj : Commute D J := scomm (show Commute W J from wj.trans jw.symm)
  have h := contraction (H := D * V) hj (by
    simpa only [star_mul, ds, sa hv, mul_assoc, post dd] using hd)
  rw [star_mul, ds, sa hv] at h
  simp only [mul_assoc] at h ⊢
  have hh := cyc D (J * (D * (V * V)))
  simp only [mul_assoc] at hh
  rw [← hh] at h
  simp only [dj.left_comm, post dd, post jw, sub_mul, one_mul, sub] at h
  rw [rot V W V]
  linarith only [h]

/- 用 D 加权的平方范数估计 P 和 U² 的交换子，得到迹重排不等式。 -/
private lemma spread {D P U : Mat n} (hd : 0 ≤ D) (hp : 0 ≤ P) (hu : 0 ≤ U)
    (h : Commute P D) :
    tr ((U * (D * P) * U) * (U * (D * P) * U)) ≤
    tr ((U * D * U) * (U * (D * P * P) * U)) := by
  let B := U * U
  have hb : 0 ≤ B := squareNonneg hu
  have a := quad hd hd (P * B - B * P)
  simp only [star_sub, star_mul, sa hp, sa hb, sub_mul, mul_sub, sub, mul_assoc,
    h.eq] at a
  have e₁ := cyc P (B * (D * (P * (B * D))))
  have e₂ := cyc P (B * (D * (B * (D * P))))
  have e₃ := cyc (B * D) (B * (D * (P * P)))
  simp only [mul_assoc] at e₁ e₂ e₃
  have f (X Y : Mat n) :
      tr ((U * X * U) * (U * Y * U)) = tr (B * X * B * Y) := by
    unfold B
    simp only [mul_assoc]
    simpa only [mul_assoc] using (cyc U (U * X * U * U * Y)).symm
  rw [f, f]
  simp only [mul_assoc]
  linarith only [a, e₁, e₂, e₃]

private lemma middle {U C T : Mat n} (hu : 0 ≤ U) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (tc : Commute T C) (hz : C * C * (T * T) = 1 - T * T) :
    let Q := U * C * U
    let V := U * (C * (T * T)) * U
    let J := U * (C * (T * T) * C) * U
    let G := U * (C * (C * T)) * U
    tr (V * V) + tr (J * J) ≤ tr (Q * Q) - tr (G * G) := by
  dsimp only
  have tk := tc.mul_left tc
  have a := spread hc (tc.symm.mul_nonneg hc ht) hu
    ((Commute.refl C).mul_left tc)
  have b := spread (tk.symm.mul_nonneg hc (squareNonneg ht)) hc hu
    ((Commute.refl C).mul_right tk.symm)
  have e : C * (C * T) * (C * T) = C - C * (T * T) := by
    rw [mul_assoc, mul_assoc C T, tc.left_comm, ← mul_assoc C C (T * T), hz, mul_sub, mul_one]
  have f : C * (T * T) * C * C = C - C * (T * T) := by
    rw [mul_assoc, mul_assoc C (T * T), (tk.mul_right tk).eq, hz, mul_sub, mul_one]
  rw [e, mul_sub, sub_mul, mul_sub, sub] at a
  rw [f, mul_sub, sub_mul, mul_sub, sub, cyc (U * (C * (T * T)) * U) (U * C * U)] at b
  linarith only [a, b]

/- 由于 D 与 Y 交换，展开 A Z + Z D 的加权平方范数时，交叉项非负。 -/
private lemma sylvester {A D Y Z : Mat n} (ha : 0 ≤ A) (hd : 0 ≤ D)
    (hy : 0 ≤ Y) (hz : star Z = Z) (dy : Commute D Y) :
    tr (Z * Z * (D * D * Y)) ≤ tr (star (A * Z + Z * D) * (A * Z + Z * D) * Y) := by
  have p := quad (squareNonneg ha) hy Z
  have q := quad ha (dy.mul_nonneg hd hy) Z
  have e := cyc D (Z * A * Z * Y)
  have f := cyc D (Z * Z * D * Y)
  simp only [star_add, star_mul, sa ha, sa hd, hz, add_mul, mul_add, add, mul_assoc,
    dy.symm.eq] at p q e f ⊢
  linarith only [p, q, e, f]

private lemma commLoss {Y S T : Mat n} (hy : 0 ≤ Y) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (sy : Commute S Y) :
    tr (Y * Y * (T * T)) - tr (Y * T * Y * T) ≤
      tr ((S - T) * (S - T) * ((1 + Y) * Y)) := by
  have a := quad hy hy (S - T)
  have b := pair (show 0 ≤ (S - T) * (S - T) by
    simpa only [star_sub, sa hs, sa ht] using star_mul_self_nonneg (S - T)) hy
  have e := cyc (T * T) (Y * Y)
  have f := cyc T (Y * T * Y)
  have g := cyc S (Y * T * Y)
  have i := cyc S (T * Y * Y)
  simp only [star_sub, sa hs, sa ht, sub_mul, mul_sub, add_mul, mul_add, one_mul,
    add, sub, mul_assoc, sy.eq, sy.left_comm] at a b e f g i ⊢
  have j := cyc Y (S * T * Y)
  simp only [mul_assoc] at j
  linarith only [a, b, e, f, g, i, j]

private lemma resDiff {P N K L : Mat n} (hn : L * N = 1) (hp : P * K = 1) :
    L * (P - N) * K = L - K := by
  rw [mul_sub, sub_mul, mul_assoc, hp, hn, one_mul, mul_one]

/- 将 T X S 写成 A (S-T) + (S-T) D，借此控制 Y 与 T 的交换子。 -/
private lemma rightBound {X Y T S : Mat n} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ht : 0 ≤ T) (hs : 0 ≤ S) (sy : Commute S Y) (tp : Commute T (1 + (X + Y)))
    (ik : (1 + (X + Y)) * (T * T) = 1) (il : (S * S) * (1 + Y) = 1) :
    tr (X * (T * Y * T)) ≤ tr ((1 - S * S) * X) := by
  let P := 1 + (X + Y)
  let N := 1 + Y
  have hp : 0 ≤ P := add_nonneg zero_le_one (add_nonneg hx hy)
  have hn : 0 ≤ N := add_nonneg zero_le_one hy
  have sn : Commute S N := (Commute.one_right _).add_right sy
  have xp : X = P - N := by unfold P N; abel
  have it : T * P * T = 1 := by rw [tp.eq, mul_assoc]; exact ik
  have is' : S * (N * S) = 1 := by rw [sn.left_comm, show N * (S * S) = 1 from
      (sn.mul_left sn).symm.eq.trans il]
  have de : N * S * (N * S) = N := by rw [mul_assoc, is', mul_one]
  have te : T * X * S = T * P * (S - T) + (S - T) * (N * S) := by
    rw [xp, mul_sub, sub_mul, mul_sub, sub_mul, it, is', ← mul_assoc T N S]
    abel
  have p := sylvester (tp.mul_nonneg ht hp) (sn.symm.mul_nonneg hn hs) hy
    (show star (S - T) = S - T by rw [star_sub, sa hs, sa ht])
    (((Commute.one_left Y).add_left (Commute.refl Y)).mul_left sy)
  rw [de, ← te] at p
  have q := (commLoss hy hs ht sy).trans p
  have li : S * S * Y = 1 - S * S := by
    rw [mul_add, mul_one] at il
    exact eq_sub_of_add_eq' il
  have d : S * S * X * (T * T) = S * S - T * T := by
    rw [xp]; exact resDiff il ik
  have l : tr (star (T * X * S) * (T * X * S) * Y) =
      tr ((1 - S * S) * X) - tr (Y * (T * T) * X) := by
    have e := cyc (S * X * T * T * X) (S * Y)
    have g : Y * (S * S) = 1 - S * S := (sy.mul_left sy).symm.eq.trans li
    have h : Y * (S * S * X * (T * T) * X) =
        (1 - S * S) * X - Y * (T * T) * X := by
      rw [d, sub_mul, mul_sub, ← mul_assoc, g, mul_assoc Y]
    simp only [star_mul, sa ht, sa hx, sa hs, mul_assoc, sy.symm.left_comm] at e h ⊢
    rw [e, h, sub]
  rw [l] at q
  have k : tr (X * (T * Y * T)) =
      tr (Y * (T * T) * X) + tr (Y * Y * (T * T)) - tr (Y * T * Y * T) := by
    have j : Commute T (X + Y) := by
      have h := tp.eq
      rw [mul_add, add_mul, mul_one, one_mul] at h
      exact add_left_cancel h
    have a := cyc (X * T) (Y * T)
    have c := cyc (Y * (T * T)) Y
    have h := congrArg tr (congrArg (fun z => Y * T * z) j.eq)
    simp only [mul_add, add_mul, add, mul_assoc] at a c h ⊢
    linarith only [a, c, h]
  linarith only [q, k]

/- 移位逆矩阵的 Woodbury 恒等式，同时给出 W = (1-J)⁻¹。 -/
private lemma woodbury {K L X R Z : Mat n}
    (h : K * (1 + (X + R * Z)) = 1) (g : (1 + (X + R * Z)) * K = 1)
    (hl : (1 + X) * L = 1) (hr : L * (1 + X) = 1) :
    let W := 1 + Z * L * R
    (1 - Z * K * R) * W = 1 ∧ L = K + K * R * W * Z * K := by
  have a : K * R * Z * L = L - K := by
    have e := resDiff h hl
    rw [← neg_sub, show 1 + (X + R * Z) - (1 + X) = R * Z by abel,
      mul_neg, neg_mul, ← neg_sub L K] at e
    simpa only [mul_assoc] using neg_inj.mp e
  have b : L * R * Z * K = L - K := by
    have e := resDiff hr g
    rw [show 1 + (X + R * Z) - (1 + X) = R * Z by abel] at e
    simpa only [mul_assoc] using e
  have d : K * R * (1 + Z * L * R) = L * R := by
    rw [mul_add, mul_one, ← mul_assoc, ← mul_assoc, a, sub_mul]
    abel
  dsimp only
  constructor
  · rw [sub_mul, one_mul, mul_assoc Z K, mul_assoc Z (K * R), d, ← mul_assoc Z L]
    abel
  · rw [d, b]; abel

private lemma leftBound {U C X T : Mat n} (hu : 0 ≤ U) (hc : 0 ≤ C) (hx : 0 ≤ X)
    (ht : 0 ≤ T) (ha : 0 ≤ 1 - U * U) (tc : Commute T C)
    (cx : X + C * (U * U) * C = C * C) (tk : T * T = res (C * C)) :
    tr (X * (1 - res X) * (U * U)) ≤ tr (X * (T * (C * (U * U) * C) * T)) := by
  let K := T * T
  let L := res X
  let Q := U * C * U
  let J := U * (C * K * C) * U
  let V := U * (C * K) * U
  let G := U * (C * (C * T)) * U
  let W := 1 + U * C * L * (C * U)
  have kc : Commute K C := tc.mul_left tc
  have hk : 0 ≤ K := squareNonneg ht
  have hl : 0 ≤ L := resPos hx
  have hj : 0 ≤ J := sand hu (sand hc hk)
  have hv : 0 ≤ V := sand hu (kc.symm.mul_nonneg hc hk)
  have hw : 0 ≤ W := by
    simpa only [W, mul_assoc, star_mul, sa hc, sa hu] using
      add_nonneg (zero_le_one : (0 : Mat n) ≤ 1) (star_left_conjugate_nonneg hl (C * U))
  have cx' : X + C * U * (U * C) = C * C := by simpa only [mul_assoc] using cx
  have kr : (1 + C * C) * K = 1 := by unfold K; rw [tk, invR (squareNonneg hc)]
  have kl : K * (1 + C * C) = 1 := by unfold K; rw [tk, invL (squareNonneg hc)]
  have hz : C * C * K = 1 - K := by
    rw [add_mul, one_mul] at kr; exact eq_sub_of_add_eq' kr
  have ck : C * K * C = 1 - K := by rw [mul_assoc, kc.eq, ← mul_assoc, hz]
  have jw : (1 - J) * W = 1 ∧ L = K + K * (C * U) * W * (U * C) * K := by
    have h := woodbury (X := X) (R := C * U) (Z := U * C) (K := K)
      (by rw [cx']; exact kl) (by rw [cx']; exact kr) (invR hx) (invL hx)
    simpa only [J, W, L, mul_assoc] using h
  have ej : J = U * U - U * K * U := by unfold J; rw [ck, mul_sub, mul_one, sub_mul]
  have d := schur (J := J) (V := V) hu hc hk ha kc.symm rfl rfl
      (by rw [ej]; abel) jw.1
  have small := loss hj hv hw jw.1 d
  have mid : tr (V * V) + tr (J * J) ≤ tr (Q * Q) - tr (G * G) :=
    middle hu hc ht tc hz
  have vl : U * L * U = U * K * U + V * W * V := by
    rw [jw.2, mul_add, add_mul]
    simp only [V, mul_assoc, kc.left_comm]
  have xl : X * (1 - L) = X - (1 - L) := by
    have e : (1 + X) * L = 1 := invR hx
    rw [add_mul, one_mul] at e
    rw [mul_sub, mul_one, eq_sub_of_add_eq' e]
  have ux : U * X * U = U * (C * C) * U - Q * Q := by
    rw [show X = C * C - C * (U * U) * C from eq_sub_of_add_eq cx, mul_sub, sub_mul]
    simp only [Q, mul_assoc]
  have a : tr (X * (1 - L) * (U * U)) =
      tr (U * (C * C) * U) - tr (Q * Q) - tr J + tr (V * W * V) := by
    rw [← mul_assoc, cyc _ U, ← mul_assoc U, xl, mul_sub, sub_mul, ux,
      mul_sub, mul_one, sub_mul, vl, ej]
    simp only [add, sub]
    ring
  have e : U * C * T * X * (T * C * U) =
      U * (C * C) * U - J - G * G := by
    have h : C * T * (C * C) * (T * C) = C * C - C * K * C := by
      have ee : C * T * (C * C) * (T * C) = C * (C * C * K) * C := by
        simp only [K, mul_assoc, tc.left_comm, tc.eq]
      rw [ee, hz, mul_sub, mul_one, sub_mul]
    rw [show X = C * C - C * (U * U) * C from eq_sub_of_add_eq cx, mul_sub, sub_mul]
    have e' := congrArg (fun z => U * z * U) h
    simp only [J, G, sub_mul, mul_sub, mul_assoc, tc.left_comm, tc.eq] at e' ⊢
    rw [e']
  have b : tr (X * (T * (C * (U * U) * C) * T)) =
      tr (U * (C * C) * U) - tr J - tr (G * G) := by
    have z := cyc (X * (T * C * U)) (U * C * T)
    simp only [mul_assoc] at z e ⊢
    rw [z, e, sub, sub]
  change tr (X * (1 - L) * (U * U)) ≤ _
  linarith only [a, b, small, mid]

private lemma kernel {A B C : Mat n} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ab : A + B = 1) :
    let X := C * A * C
    let Y := C * B * C
    tr (X * (1 - res X) * B) ≤ tr ((1 - res Y) * X) := by
  let X := C * A * C
  let Y := C * B * C
  let U := CFC.sqrt B
  let T := CFC.sqrt (res (C * C))
  let S := CFC.sqrt (res Y)
  have hx : 0 ≤ X := sand hc ha
  have hy : 0 ≤ Y := sand hc hb
  have hu : 0 ≤ U := CFC.sqrt_nonneg _
  have ht : 0 ≤ T := CFC.sqrt_nonneg _
  have hs : 0 ≤ S := CFC.sqrt_nonneg _
  have uu : U * U = B := CFC.sqrt_mul_sqrt_self B hb
  have tt : T * T = res (C * C) := CFC.sqrt_mul_sqrt_self _ (resPos (squareNonneg hc))
  have ss : S * S = res Y := CFC.sqrt_mul_sqrt_self _ (resPos hy)
  have tc : Commute T C :=
    scomm (rcomm (squareNonneg hc) ((Commute.refl C).mul_left (Commute.refl C)))
  have eq : X + Y = C * C := by
    unfold X Y
    rw [← add_mul, ← mul_add, ab, mul_one]
  have p := leftBound hu hc hx ht (by rw [uu, ← ab, add_sub_cancel_right]; exact ha)
    tc (by rw [uu]; exact eq) tt
  rw [uu] at p
  have q := rightBound hx hy ht hs (scomm (rcomm hy (Commute.refl Y)))
    (by rw [eq]; exact (Commute.one_right T).add_right (tc.mul_right tc))
    (by rw [eq, tt]; exact invR (squareNonneg hc)) (by rw [ss]; exact invL hy)
  rw [ss] at q
  exact p.trans q

private lemma trSmul (t : ℝ) (x : Mat n) : tr (t • x) = t * tr x := by
  simp [tr, Complex.real_smul]

private lemma integrand {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t)
    {X : Mat n} (hx : 0 ≤ X) :
    cfcₙ (Real.rpowIntegrand₀₁ p t) X = t ^ (p - 1) • (1 - res (t⁻¹ • X)) := by
  rw [CFC.cfcₙ_rpowIntegrand₀₁_eq_cfcₙ_rpowIntegrand₀₁_one hp ht X hx]
  let Z := t⁻¹ • X
  have hz : 0 ≤ Z := smul_nonneg (inv_nonneg.mpr ht.le) hx
  have hq : ContinuousOn (Real.rpowIntegrand₀₁ p 1) (quasispectrum ℝ Z) :=
    (Real.continuousOn_rpowIntegrand₀₁_Ici hp zero_lt_one).mono (by
      intro r hr; exact quasispectrum_nonneg_of_nonneg _ hz _ hr)
  have hne : ∀ r ∈ spectrum ℝ Z, 1 + r ≠ 0 := by
    intro r hr; exact (add_pos_of_pos_of_nonneg zero_lt_one (spectrum_nonneg_of_nonneg hz hr)).ne'
  have hi : ContinuousOn (fun r : ℝ => (1 + r)⁻¹) (spectrum ℝ Z) := by
    fun_prop (disch := exact hne)
  congr 1
  change cfcₙ (Real.rpowIntegrand₀₁ p 1) Z = 1 - res Z
  rw [cfcₙ_eq_cfc hq (by simp [Real.rpowIntegrand₀₁])]
  rw [show Real.rpowIntegrand₀₁ p 1 = (fun r : ℝ => 1 - (1 + r)⁻¹) by
    funext r; simp [Real.rpowIntegrand₀₁]]
  have hk : ContinuousOn (fun r : ℝ => 1 + r) (spectrum ℝ Z) := by fun_prop
  rw [cfc_sub (fun _ : ℝ => 1) (fun r : ℝ => (1 + r)⁻¹) Z continuousOn_const hi,
    cfc_const _ _ hz.isSelfAdjoint, cfc_inv _ _ hne hk hz.isSelfAdjoint,
    cfc_const_add (1 : ℝ) (fun r : ℝ => r) Z (continuousOn_id' _) hz.isSelfAdjoint,
    cfc_id' ℝ Z hz.isSelfAdjoint, map_one, res]

private def functional (X B : Mat n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => tr (X * Z * B)
      map_add' := by intros; rw [mul_add, add_mul, add]
      map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, trSmul,
        RingHom.id_apply, smul_eq_mul] }

private lemma scaled {A B C : Mat n} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ab : A + B = 1) {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) :
    let X := C * A * C
    let Y := C * B * C
    functional X B (cfcₙ (Real.rpowIntegrand₀₁ p t) X) ≤
      functional X 1 (cfcₙ (Real.rpowIntegrand₀₁ p t) Y) := by
  let X := C * A * C
  let Y := C * B * C
  let u := Real.sqrt (t⁻¹)
  have iu : u * u = t⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr ht.le)
  have sc (H : Mat n) : (u • C) * H * (u • C) = t⁻¹ • (C * H * C) := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, iu]
  have h := kernel ha hb (smul_nonneg (Real.sqrt_nonneg (t⁻¹)) hc) ab
  dsimp only at h
  rw [sc A, sc B, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, trSmul, trSmul] at h
  have h' : tr (X * (1 - res (t⁻¹ • X)) * B) ≤ tr ((1 - res (t⁻¹ • Y)) * X) :=
    le_of_mul_le_mul_left h (inv_pos.mpr ht)
  change tr (X * cfcₙ (Real.rpowIntegrand₀₁ p t) X * B) ≤
      tr (X * cfcₙ (Real.rpowIntegrand₀₁ p t) Y * 1)
  rw [integrand hp ht (sand hc ha), integrand hp ht (sand hc hb), mul_one,
    mul_smul_comm, smul_mul_assoc, mul_smul_comm, trSmul, trSmul, cyc X (1 - res (t⁻¹ • Y))]
  exact mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg ht.le _)

/- 两个线性泛函分别作用于同一测度下的积分。 -/
private lemma fractional {A B C : Mat n} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ab : A + B = 1) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    let X := C * A * C
    let Y := C * B * C
    tr (X ^ (1 + s) * B) ≤ tr (Y ^ s * X) := by
  let X := C * A * C
  let Y := C * B * C
  let p : ℝ≥0 := ⟨s, hs.le⟩
  have hp : p ∈ Ioo 0 1 := ⟨hs, hs'⟩
  have hx : 0 ≤ X := sand hc ha
  have hy : 0 ≤ Y := sand hc hb
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁
    (Mat n) hp
  obtain ⟨ix, ex⟩ := hμ X hx
  obtain ⟨iy, ey⟩ := hμ Y hy
  have h : functional X B (X ^ p) ≤ functional X 1 (Y ^ p) := by
    rw [ex, ey, ← (functional X B).integral_comp_comm ix,
      ← (functional X 1).integral_comp_comm iy]
    apply integral_mono_ae ((functional X B).integrable_comp ix)
      ((functional X 1).integrable_comp iy)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact scaled ha hb hc ab (p := s) (t := t) ⟨hs, hs'⟩ ht
  have xp : X ^ (1 + s) = X * X ^ p := by
    have hp1 : 0 < 1 + p := add_pos zero_lt_one hp.1
    have eq := CFC.nnrpow_eq_rpow (a := X) hp1
    rw [CFC.nnrpow_add zero_lt_one hp.1, CFC.nnrpow_one X hx,
      NNReal.coe_add, NNReal.coe_one] at eq
    exact eq.symm
  change tr (X * X ^ p * B) ≤ tr (X * Y ^ p * 1) at h
  rw [mul_one, cyc X (Y ^ p), CFC.nnrpow_eq_rpow (a := Y) hp.1] at h
  change tr (X ^ (1 + s) * B) ≤ tr (Y ^ s * X)
  rw [xp]
  exact h

end TraceBound

theorem OMA.solution : type_of% @OMA.S_mo_431996_c2.main := by
  intro n A B C s ha hb hc ab hs hs'
  exact TraceBound.fractional ha.nonneg hb.nonneg hc.nonneg ab hs hs'

end
