import OMAStatements.S_mo_14489_c2

noncomputable section
open OMA.S_mo_14489_c2

namespace CurveLimit

variable {k : Type} [Field k] {d : ℕ}

private lemma congrIdeal {p q : Plane k} {J : Ideal (Plane k)} (h : p - q ∈ J) :
    equations d p ⊔ J ≤ equations d q ⊔ J := by
  refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
  rintro z (rfl | hz)
  · have e : (x k ^ 2 + p) * y k ^ d =
        (x k ^ 2 + q) * y k ^ d + y k ^ d * (p - q) := by ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.subset_span (by simp)))
      (Submodule.mem_sup_right (J.mul_mem_left _ h))
  · obtain rfl := Set.mem_singleton_iff.mp hz
    have e : y k + (x k ^ 2 + p) - algebraMap (PowerSeries k) (Plane k) PowerSeries.X =
        y k + (x k ^ 2 + q) - algebraMap (PowerSeries k) (Plane k) PowerSeries.X +
          (p - q) := by ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.subset_span (by simp)))
      (Submodule.mem_sup_right h)

private lemma convergesPow (p : ℕ → ℕ) (hp : ∀ n, n - 2 ≤ p n) :
    Converges d (fun n => y k ^ p n) 0 := by
  intro m
  refine ⟨m + 2, fun n hn => ?_⟩
  let I := Ideal.span ({x k, y k} : Set (Plane k))
  have hy : y k ∈ I := Ideal.subset_span (by simp)
  have hm : m ≤ p n := le_trans (by omega : m ≤ n - 2) (hp n)
  have h : y k ^ p n ∈ I ^ m :=
    Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hy _)
  exact le_antisymm (congrIdeal (by simpa only [sub_zero] using h))
    (congrIdeal (by simpa only [zero_sub] using (I ^ m).neg_mem h))

private lemma limitRelations (k : Type) [Field k] (d : ℕ) :
    let X := cx d (0 : Plane k)
    let Y := cy d (0 : Plane k)
    X ^ 2 * Y ^ d = 0 ∧
      Y + X ^ 2 = algebraMap (PowerSeries k) (Curve d (0 : Plane k)) PowerSeries.X := by
  let π := Ideal.Quotient.mkₐ (PowerSeries k) (equations d (0 : Plane k))
  have van : ∀ p ∈ equations d (0 : Plane k), π p = 0 :=
    fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h
  have f := van ((x k ^ 2 + 0) * y k ^ d) (Ideal.subset_span (by simp))
  have g := van (y k + (x k ^ 2 + 0) - algebraMap (PowerSeries k) (Plane k) PowerSeries.X)
    (Ideal.subset_span (by simp))
  rw [add_zero, map_mul, map_pow, map_pow] at f
  rw [add_zero, map_sub, sub_eq_zero, map_add, map_pow, π.commutes] at g
  exact ⟨f, g⟩

private lemma xyZero {R : Type} [Ring R] {X Y : R} (hd : d ≤ 1)
    (h : X ^ 2 * Y ^ d = 0) : X ^ 2 * Y = 0 := by
  interval_cases d
  · simp only [pow_zero, mul_one] at h
    rw [h, zero_mul]
  · simpa using h

private lemma finiteLimit (k : Type) [Field k] (hd : d ≤ 1) :
    Module.Finite (PowerSeries k) (Curve d (0 : Plane k)) := by
  let X := cx d (0 : Plane k)
  let Y := cy d (0 : Plane k)
  let t : PowerSeries k := PowerSeries.X
  obtain ⟨hf, hg⟩ := limitRelations k d
  have hxy : X ^ 2 * Y = 0 := xyZero hd hf
  have hy : IsIntegral (PowerSeries k) Y := by
    refine ⟨(Polynomial.X - Polynomial.C t) * Polynomial.X,
      (Polynomial.monic_X_sub_C t).mul Polynomial.monic_X, ?_⟩
    change Polynomial.aeval Y ((Polynomial.X - Polynomial.C t) * Polynomial.X) = 0
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, show t = PowerSeries.X from rfl, ← hg]
    change (Y - (Y + X ^ 2)) * Y = 0
    rw [show Y - (Y + X ^ 2) = -(X ^ 2) by abel, neg_mul (X ^ 2) Y, hxy, neg_zero]
  have hx : IsIntegral (PowerSeries k) X := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    have e : X ^ 2 = algebraMap (PowerSeries k) (Curve d (0 : Plane k)) t - Y :=
      eq_sub_of_add_eq' hg
    rw [e]
    exact IsIntegral.sub (A := Curve d (0 : Plane k)) (R := PowerSeries k) isIntegral_algebraMap hy
  refine (Algebra.finite_iff_isIntegral_and_finiteType (R := PowerSeries k)
    (A := Curve d (0 : Plane k))).mpr ⟨⟨?_⟩, inferInstance⟩
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C a => exact isIntegral_algebraMap (R := PowerSeries k) (A := Curve d (0 : Plane k)) (x := a)
  | add f g ih jh => rw [map_add]; exact IsIntegral.add (A := Curve d (0 : Plane k)) ih jh
  | mul_X f i ih =>
    rw [map_mul]
    refine IsIntegral.mul (A := Curve d (0 : Plane k)) ih ?_
    fin_cases i
    · exact hx
    · exact hy

variable {M : Type} [AddCommGroup M] [Module (PowerSeries k) M]

private lemma tower {q : Plane k}
    (ρ : Curve d q →ₐ[PowerSeries k] Module.End (PowerSeries k) M) :
    letI := Module.compHom M ρ.toRingHom
    IsScalarTower (PowerSeries k) (Curve d q) M := by
  let _ := Module.compHom M ρ.toRingHom
  refine IsScalarTower.of_algebraMap_smul (R := PowerSeries k) (A := Curve d q) (M := M) ?_
  intro r v
  change ρ (algebraMap (PowerSeries k) (Curve d q) r) v = r • v
  rw [ρ.commutes]
  rfl

private lemma finiteModule (hd : d ≤ 1)
    (ρ : Curve d (0 : Plane k) →ₐ[PowerSeries k] Module.End (PowerSeries k) M)
    (h : MCM ρ) : Module.Finite (PowerSeries k) M := by
  let _ := Module.compHom M ρ.toRingHom
  have := tower ρ
  have : Module.Finite (Curve d (0 : Plane k)) M := h.1
  have := finiteLimit k hd
  exact Module.Finite.trans (Curve d (0 : Plane k)) M

private lemma torsionFree (ht : ∀ v : M, (PowerSeries.X : PowerSeries k) • v = 0 → v = 0) :
    Module.IsTorsionFree (PowerSeries k) M := by
  have hp (n : ℕ) (v : M) (h : (PowerSeries.X : PowerSeries k) ^ n • v = 0) : v = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [pow_succ', mul_smul] at h
      exact ih (ht _ h)
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r v h
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := r), mul_smul] at h
  exact (PowerSeries.isUnit_divided_by_X_pow_order hr).smul_eq_zero.mp (hp _ _ h)

/- 若 t 消去 v，则 Yv 同时被 X² 和 Y 消去。连续两次用零化子条件便得到 v = 0。 -/
private lemma regularity (X Y : Module.End (PowerSeries k) M)
    (hc : Commute X Y) (hf : X ^ 2 * Y = 0)
    (hg : Y + X ^ 2 = algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X)
    (hs : ∀ v, X v = 0 → Y v = 0 → v = 0) :
    Module.IsTorsionFree (PowerSeries k) M := by
  have eqn (v : M) : Y v + X (X v) = (PowerSeries.X : PowerSeries k) • v := by
    have e := DFunLike.congr_fun hg v
    rw [pow_two] at e
    exact e
  have hxy (v : M) : X (X (Y v)) = 0 := by
    rw [pow_two] at hf
    exact DFunLike.congr_fun hf v
  have kill (w : M) (hx : X (X w) = 0) (hy : Y w = 0) : w = 0 := by
    refine hs w (hs (X w) hx ?_) hy
    change (Y * X) w = 0
    rw [← hc.eq, Module.End.mul_apply, hy, map_zero]
  apply torsionFree
  intro v hv
  have hyv : Y v = 0 := by
    apply kill _ (hxy v)
    have e := eqn (Y v)
    rw [hxy, add_zero, ← map_smul, hv, map_zero] at e
    exact e
  apply kill _ _ hyv
  simpa only [hyv, zero_add, hv] using eqn v

/- X 的像是 DVR 上有限无挠模，故可选线性截面。由此得到一个在 ker X 上
为恒等、在所选补空间上为负恒等的对合。 -/
private lemma reflection [Module.Finite (PowerSeries k) M]
    [Module.IsTorsionFree (PowerSeries k) M] (X : Module.End (PowerSeries k) M) :
    ∃ J : Module.End (PowerSeries k) M,
      (∀ v, J (J v) = v) ∧ (∀ v, X (J v) = -X v) ∧ (∀ v, X v = 0 → J v = v) := by
  obtain ⟨s, hs⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  let P := s.comp X.rangeRestrict
  have hx (v : M) : X (P v) = X v :=
    congrArg Subtype.val (DFunLike.congr_fun hs (X.rangeRestrict v))
  have hp (v : M) : P (P v) = P v :=
    congrArg s (Subtype.ext (hx v) : X.rangeRestrict (P v) = X.rangeRestrict v)
  let J := (LinearMap.id : Module.End (PowerSeries k) M) - (P + P)
  have hj (v : M) : J v = v - (P v + P v) := rfl
  refine ⟨J, ?_, ?_, ?_⟩
  · intro v
    rw [hj, hj, map_sub, map_add, hp]
    abel
  · intro v
    rw [hj, map_sub, map_add, hx]
    abel
  · intro v hv
    have he : X.rangeRestrict v = 0 := Subtype.ext hv
    have hz : P v = 0 := by change s (X.rangeRestrict v) = 0; rw [he, map_zero]
    rw [hj, hz, add_zero, sub_zero]

/- 在 im Y 上 X² 消失，Y 的作用等于 t。故 JY 与 Y 交换，且与 X 反交换。 -/
private lemma direction [Module.Finite (PowerSeries k) M]
    [Module.IsTorsionFree (PowerSeries k) M]
    (X Y : Module.End (PowerSeries k) M) (hc : Commute X Y)
    (hf : X ^ 2 * Y = 0)
    (hg : Y + X ^ 2 = algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X) :
    ∃ U : Module.End (PowerSeries k) M,
      Commute U Y ∧ X * U + U * X = 0 ∧ U * U = Y * Y := by
  obtain ⟨J, hj, hx, hk⟩ := reflection X
  have hz (v : M) : X (X (Y v)) = 0 := by
    rw [pow_two] at hf
    exact DFunLike.congr_fun hf v
  have hy (v : M) (hv : X (X v) = 0) : Y v = (PowerSeries.X : PowerSeries k) • v := by
    have he : Y v + X (X v) = (PowerSeries.X : PowerSeries k) • v := by
      rw [pow_two] at hg
      exact DFunLike.congr_fun hg v
    rwa [hv, add_zero] at he
  have he (v : M) : Y (J (Y v)) = J (Y (Y v)) := by
    rw [hy (J (Y v)) (by rw [hx, map_neg, hz, neg_zero]), hy (Y v) (hz v), map_smul]
  refine ⟨J * Y, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun v => (he v).symm
  · apply LinearMap.ext
    intro v
    change X (J (Y v)) + J (Y (X v)) = 0
    have hcomm : Y (X v) = X (Y v) := DFunLike.congr_fun hc.eq.symm v
    rw [hx, hcomm, hk _ (hz v), neg_add_cancel]
  · apply LinearMap.ext
    intro v
    change J (Y (J (Y v))) = Y (Y v)
    rw [he, hj]

private lemma powerShift (X Y : Module.End (PowerSeries k) M)
    (hf : X ^ 2 * Y = 0)
    (hg : Y + X ^ 2 = algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X)
    (n : ℕ) : Y ^ (n + 2) = (PowerSeries.X : PowerSeries k) ^ n • (Y * Y) := by
  have h : Y * Y = (PowerSeries.X : PowerSeries k) • Y := by
    rw [Algebra.smul_def, ← hg, add_mul, hf, add_zero]
  induction n with
  | zero => rw [pow_zero, one_smul, zero_add, pow_two]
  | succ n ih =>
    rw [Nat.succ_add, pow_succ', ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      smul_smul, pow_succ, h]

/- 取 i² = -1。反交换性使一次项为零，二次项恰好消去曲线方程中的扰动。 -/
private lemma deformedSquare (X Y U : Module.End (PowerSeries k) M)
    (hanti : X * U + U * X = 0) (hu : U * U = Y * Y)
    (hp : ∀ n : ℕ, Y ^ (n + 2) = (PowerSeries.X : PowerSeries k) ^ n • (Y * Y))
    (i : PowerSeries k) (hi : i ^ 2 = -1) (h : ℕ) (a : PowerSeries k) :
    (X + (a * PowerSeries.X ^ h) • (i • U)) ^ 2 +
      (a ^ 2) • Y ^ (2 * h + 2) = X ^ 2 := by
  let b := a * PowerSeries.X ^ h * i
  have cross : X * (b • U) + (b • U) * X = 0 := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hanti, smul_zero]
  have sq : (b • U) * (b • U) = -((a ^ 2) • Y ^ (2 * h + 2)) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two, hu, hp, smul_smul]
    dsimp [b]
    rw [mul_pow, hi, mul_pow, ← pow_mul, Nat.mul_comm h 2, mul_neg_one, neg_smul]
  rw [smul_smul]
  change (X + b • U) ^ 2 + _ = X ^ 2
  rw [pow_two, add_mul, mul_add, mul_add, sq, pow_two X]
  have e := eq_neg_of_add_eq_zero_left cross
  rw [e]
  abel

/- 从交换算子得到多项式环的表示。值域的整个自同态环一般不交换。 -/
open scoped IsMulCommutative in
private lemma evaluatePair {R : Type} [Ring R] [Algebra (PowerSeries k) R]
    (X Y : R) (hc : Commute X Y) :
    ∃ F : Plane k →ₐ[PowerSeries k] R, F (x k) = X ∧ F (y k) = Y := by
  let A := Algebra.adjoin (PowerSeries k) ({X, Y} : Set R)
  have : IsMulCommutative A := by
    apply Algebra.isMulCommutative_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl) v (rfl | rfl)
    · rfl
    · exact hc.eq
    · exact hc.eq.symm
    · rfl
  let u : A := ⟨X, Algebra.subset_adjoin (by simp)⟩
  let v : A := ⟨Y, Algebra.subset_adjoin (by simp)⟩
  let f : Fin 2 → A := ![u, v]
  refine ⟨A.val.comp (MvPolynomial.aeval f), ?_, ?_⟩
  · rw [AlgHom.comp_apply, x, MvPolynomial.aeval_X]
    rfl
  · rw [AlgHom.comp_apply, y, MvPolynomial.aeval_X]
    rfl

private lemma represent (Z Y : Module.End (PowerSeries k) M)
    (a : PowerSeries k) (n : ℕ) (hc : Commute Z Y)
    (hf : (Z ^ 2 + a ^ 2 • Y ^ n) * Y ^ d = 0)
    (hg : Y + (Z ^ 2 + a ^ 2 • Y ^ n) =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X) :
    let r := scale a (y k ^ n)
    ∃ σ : Curve d r →ₐ[PowerSeries k] Module.End (PowerSeries k) M,
      σ (cy d r) = Y ∧ σ (cx d r) = Z := by
  let r := scale a (y k ^ n)
  obtain ⟨F, hX, hY⟩ := evaluatePair (k := k) Z Y hc
  have hr : F r = a ^ 2 • Y ^ n := by
    unfold r scale
    rw [map_mul, F.commutes, map_pow F, hY, Algebra.smul_def]
  have hker : equations d r ≤ RingHom.ker F := by
    refine Ideal.span_le.mpr ?_
    rintro p (rfl | hp)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_mul, map_add, map_pow, map_pow, hX, hY, hr]
      exact hf
    · obtain rfl := Set.mem_singleton_iff.mp hp
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_add, map_add, map_pow,
        F.commutes, hX, hY, hr, sub_eq_zero]
      exact hg
  exact ⟨Ideal.Quotient.liftₐ (equations d r) F (fun _ hp => RingHom.mem_ker.mp (hker hp)),
    hY, hX⟩

/- 同一格上的 t 作用保持不变，所以变形后的有限阶段模仍然是 MCM 模。 -/
private lemma stageMCM [Module.Finite (PowerSeries k) M]
    [Module.IsTorsionFree (PowerSeries k) M]
    {q : Plane k} (σ : Curve d q →ₐ[PowerSeries k] Module.End (PowerSeries k) M)
    (a : PowerSeries k) (n : ℕ)
    (hg : σ (cy d q) + (σ (cx d q) ^ 2 + a ^ 2 • σ (cy d q) ^ (n + 1)) =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X) :
    MCM σ := by
  let _ := Module.compHom M σ.toRingHom
  have := tower σ
  refine ⟨Module.Finite.of_restrictScalars_finite (PowerSeries k) (Curve d q) M, ?_⟩
  intro v hx hy
  have e : (PowerSeries.X : PowerSeries k) • v = 0 := by
    change (algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X) v = 0
    rw [← hg, pow_two (σ (cx d q)), pow_succ (σ (cy d q))]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, hx, hy,
      map_zero, smul_zero, add_zero]
  exact (smul_eq_zero.mp e).resolve_left PowerSeries.X_ne_zero

private lemma specialize [IsAlgClosed k] (hd : d ≤ 1)
    (q : ℕ → Plane k) (stage : ℕ → ℕ) (he : ∀ h, q (stage h) = y k ^ (2 * h + 2)) :
    Specializes d q stage := by
  intro M _ _ ρ hm
  let X := ρ (cx d 0)
  let Y := ρ (cy d 0)
  have hc : Commute X Y := by
    change ρ _ * ρ _ = ρ _ * ρ _
    rw [← map_mul, ← map_mul, mul_comm (cx d (0 : Plane k))]
  have hf : X ^ 2 * Y ^ d = 0 := by
    have e := congrArg ρ (limitRelations k d).1
    rw [map_mul, map_pow, map_pow, map_zero] at e
    exact e
  have hg : Y + X ^ 2 = algebraMap (PowerSeries k) (Module.End (PowerSeries k) M)
      PowerSeries.X := by
    have e := congrArg ρ (limitRelations k d).2
    rw [map_add, map_pow, ρ.commutes] at e
    exact e
  have hz := xyZero hd hf
  have hfin := finiteModule hd ρ hm
  have htf := regularity X Y hc hz hg hm.2
  obtain ⟨U, hcomm, hanti, hu⟩ := direction X Y hc hz hg
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
  let i : PowerSeries k := PowerSeries.C j
  have hi : i ^ 2 = -1 := by
    unfold i
    rw [← map_pow, hj, map_neg, map_one]
  refine ⟨hfin, inferInstance, i • U, ?_⟩
  intro h a
  rw [he]
  let Z := X + (a * PowerSeries.X ^ h) • (i • U)
  have hzy : Commute Z Y := hc.add_left ((hcomm.smul_left i).smul_left _)
  have hsq : Z ^ 2 + a ^ 2 • Y ^ (2 * h + 2) = X ^ 2 :=
    deformedSquare X Y U hanti hu (powerShift X Y hz hg) i hi h a
  have hstage : Y + (Z ^ 2 + a ^ 2 • Y ^ (2 * h + 2)) =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) M) PowerSeries.X := by
    rw [hsq, hg]
  obtain ⟨σ, hY, hX⟩ := represent (d := d) Z Y a (2 * h + 2) hzy
    (by rw [hsq, hf]) hstage
  refine ⟨σ, stageMCM σ a (2 * h + 1) ?_, hY, hX⟩
  rw [hY, hX]
  exact hstage

end CurveLimit

open CurveLimit

theorem OMA.solution : type_of% @OMA.S_mo_14489_c2.main := by
  intro k _
  refine ⟨convergesPow _ (by intro n; omega), convergesPow _ (by intro n; omega), ?_⟩
  intro hclosed
  refine ⟨specialize (by decide) _ _ ?_, specialize (by decide) _ _ ?_⟩
  · intro h
    rw [show max (2 * h + 1) 1 + 1 = 2 * h + 2 by omega]
  · intro h
    rw [show max (2 * h + 4) 4 - 2 = 2 * h + 2 by omega]
