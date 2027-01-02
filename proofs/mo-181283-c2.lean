import OMAStatements.S_mo_181283_c2
open OMA.S_mo_181283_c2 MvPolynomial
open TrivSqZeroExt
open scoped nonZeroDivisors
noncomputable section

private theorem smoothField (F K : Type) [Field F] [CharZero F] [Field K] [Algebra F K] :
    Algebra.FormallySmooth F K := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' F K
  let := hv.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hv.1

private theorem smoothInj (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] : Algebra.FormallySmooth R K := by
  let := FractionRing.liftAlgebra R K
  let := FractionRing.isScalarTower_liftAlgebra R K
  let : Algebra.FormallySmooth R (FractionRing R) :=
    Algebra.FormallySmooth.of_isLocalization R⁰
  let := smoothField (FractionRing R) K
  exact Algebra.FormallySmooth.comp R (FractionRing R) K

/- 借助形式光滑性，将系数上的任意一阶变化提升到对偶数环，取第二分量得到导子。 -/
private theorem vary {σ K : Type} [Field K] [CharZero K]
    (e : MvPolynomial σ ℚ →+* K) (he : Function.Injective e) (v : σ → K) :
    ∃ D : Derivation ℤ K K, ∀ j, D (e (X j)) = v j := by
  let R := MvPolynomial σ ℚ
  let t : R →+* (TrivSqZeroExt K K) := (aeval (R := ℚ) (S₁ := TrivSqZeroExt K K) (fun j => (⟨e (X j), v j⟩ : TrivSqZeroExt K K))).toRingHom
  have ht (j : σ) : t (X j) = (⟨e (X j), v j⟩ : TrivSqZeroExt K K) :=
    aeval_X (R := ℚ) (S₁ := TrivSqZeroExt K K) (fun i => ⟨e (X i), v i⟩) j
  let f := (fstHom ℚ K K).toRingHom
  have hf : f.comp t = e := by
    ext j
    · simp [f, t]
    · exact congrArg TrivSqZeroExt.fst (ht j)
  let : Algebra R K := e.toAlgebra
  let : Algebra R (TrivSqZeroExt K K) := t.toAlgebra
  let : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr he
  let := smoothInj R K
  let g : (TrivSqZeroExt K K) →ₐ[R] K := { f with commutes' := fun r => DFunLike.congr_fun hf r }
  have gs : Function.Surjective g := fun x => ⟨⟨x,0⟩, rfl⟩
  have gn : IsNilpotent (RingHom.ker g) := by
    refine ⟨2, ?_⟩
    refine (pow_two (RingHom.ker g)).trans ?_
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    change a * b = (0 : TrivSqZeroExt K K)
    exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha,hb])
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R K) g gs gn
  have first (x : K) : (l x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R K) g gs gn x
  let d : K →+ K := { toFun := fun x => (l x).snd
                      map_zero' := by simp
                      map_add' := by intros; simp }
  have hd (x y : K) : d.toIntLinearMap (x*y) = x • d.toIntLinearMap y + y • d.toIntLinearMap x := by
    change (l (x*y)).snd = x • (l y).snd + y • (l x).snd
    simp [first, mul_comm]
  refine ⟨Derivation.mk' d.toIntLinearMap hd, fun j => ?_⟩
  change (l (e (X j))).snd = _
  have h : l (e (X j)) = t (X j) := l.commutes (X j)
  rw [h]
  exact congrArg TrivSqZeroExt.snd (ht j)

private theorem diffMode {n : ℕ} {K : Type} [Field K] (D : Derivation ℤ K K)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0) (k : Fin n → ℤ) (s : Finset (Fin n)) :
    D (∏ i ∈ s, z i ^ k i) = (∏ i ∈ s, z i ^ k i) *
      ∑ i ∈ s, (k i : K) * (D (z i) / z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, ih, D.leibniz_zpow,
      zpow_sub₀ (hz i), zpow_one, zsmul_eq_mul]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring

/- 让一个正频率系数变化，其余项的系数保持不变。
对函数值求导时，所有涉及坐标变化的项都由梯度方程消去。 -/
private theorem impossible {n m : ℕ} (j₀ : Fin m) (k : Fin m → Fin n → ℤ)
    {K : Type} [Field K] [CharZero K] (e : MvPolynomial (Bool × Fin m) ℚ →+* K)
    (he : Function.Injective e) (u : K) (hu : u * u = -1)
    (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (w a b : Fin m → K) (hw : ∀ j, w j = ∏ i, z i ^ k j i)
    (ha : ∀ j, a j = e (X (false,j)) - u * e (X (true,j)))
    (hb : ∀ j, b j = e (X (false,j)) + u * e (X (true,j)))
    (h : (∑ j, (a j * w j + b j * (w j)⁻¹)) = 0)
    (hg : ∀ i, (∑ j, (k j i : K) * (a j * w j - b j * (w j)⁻¹)) = 0) : False := by
  obtain ⟨D,hD⟩ := vary e he (fun p => if p.2 = j₀ then (if p.1 then u else 1) else 0)
  have un : u ≠ 0 := by intro H; simp [H] at hu
  have du : D u = 0 := by
    have H := congrArg D hu
    simp only [D.leibniz, smul_eq_mul, map_neg, Derivation.map_one_eq_zero, neg_zero] at H
    exact (mul_eq_zero.mp (show (2 * u) * D u = 0 by linear_combination H)).resolve_left
      (mul_ne_zero two_ne_zero un)
  have da (j) : D (a j) = if j = j₀ then 2 else 0 := by
    rw [ha, map_sub, D.leibniz, du, hD, hD]
    by_cases hj : j = j₀ <;> simp [hj,hu]; ring
  have db (j) : D (b j) = 0 := by
    rw [hb, map_add, D.leibniz, du, hD, hD]
    by_cases hj : j = j₀ <;> simp [hj,hu]
  let L := fun i => D (z i) / z i
  have wn (j) : w j ≠ 0 := by
    rw [hw]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz i)
  have dw (j) : D (w j) = w j * ∑ i, (k j i : K) * L i := by
    rw [hw]
    exact diffMode D z hz _ _
  have term (j) : D (a j * w j + b j * (w j)⁻¹) =
      (if j = j₀ then 2 * w j else 0) +
      ∑ i, ((k j i : K) * (a j * w j - b j * (w j)⁻¹)) * L i := by
    rw [map_add, D.leibniz, D.leibniz, D.leibniz_inv, da, db, dw]
    simp only [smul_eq_mul]
    have aux : ∑ i, ((k j i : K) * (a j * w j - b j * (w j)⁻¹)) * L i =
        (a j * w j - b j * (w j)⁻¹) * ∑ i, (k j i : K) * L i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [aux]
    split <;> field_simp [wn j] <;> ring
  have H := congrArg D h
  rw [map_sum, map_zero] at H
  simp_rw [term] at H
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun j i =>
    ((k j i : K) * (a j * w j - b j * (w j)⁻¹)) * L i)] at H
  simp_rw [← Finset.sum_mul, hg, zero_mul] at H
  simp [wn] at H

/- 若奇点对应的系数集 Zariski 稠密，则在解集的函数环中选取避开所有
非零系数多项式的素理想。商环的分式域给出系数代数独立的解。 -/
private theorem torusGenericPoint {σ S : Type} (c : S → σ → ℂ)
    (dense : ∀ p : MvPolynomial σ ℚ, p ≠ 0 → ∃ s, aeval (c s) p ≠ 0) :
    ∃ (K : Type) (_ : Field K) (f : (S → ℂ) →+* K)
      (e : MvPolynomial σ ℚ →+* K), Function.Injective e ∧ ∀ j, e (X j) = f (fun s => c s j) := by
  let E : MvPolynomial σ ℚ →+* (S → ℂ) := RingHom.pi fun s => (aeval (c s)).toRingHom
  let U := (nonZeroDivisors (MvPolynomial σ ℚ)).map E
  have hU : Disjoint (↑(⊥ : Ideal (S → ℂ)) : Set (S → ℂ)) ↑U := by
    rw [Set.disjoint_left]
    rintro _ h ⟨p,hp,rfl⟩
    obtain ⟨s,hs⟩ := dense p (mem_nonZeroDivisors_iff_ne_zero.mp hp)
    exact hs (congrFun (show E p = 0 from h) s)
  obtain ⟨P,hP,_,hd⟩ := Ideal.exists_le_prime_disjoint _ U hU
  let K := FractionRing ((S → ℂ) ⧸ P)
  let f := (algebraMap ((S → ℂ) ⧸ P) K).comp (Ideal.Quotient.mk P)
  refine ⟨K, inferInstance, f, f.comp E, ?_, ?_⟩
  · intro p q h
    by_contra hp
    have h0 : f (E (p-q)) = 0 := by rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
    have h1 : Ideal.Quotient.mk P (E (p-q)) = 0 :=
      IsFractionRing.injective _ K (h0.trans (map_zero _).symm)
    exact Set.disjoint_left.mp hd (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      ⟨p-q, mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hp), rfl⟩
  · intro j
    apply congrArg f
    funext s
    exact aeval_X (c s) j

private theorem transferInv {S K : Type} [Field K] (f : (S → ℂ) →+* K)
    (x : S → ℂ) (hx : ∀ s, x s ≠ 0) :
    f x ≠ 0 ∧ f (fun s => (x s)⁻¹) = (f x)⁻¹ := by
  have h : f x * f (fun s => (x s)⁻¹) = 1 := by
    rw [← map_mul, ← map_one f]
    apply congrArg f
    funext s
    exact mul_inv_cancel₀ (hx s)
  exact ⟨left_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_right h⟩

private theorem transferPow {S K : Type} [Field K] (f : (S → ℂ) →+* K)
    (x : S → ℂ) (hx : ∀ s, x s ≠ 0) (d : ℤ) :
    f (fun s => x s ^ d) = f x ^ d := by
  cases d with
  | ofNat a => simpa only [Int.ofNat_eq_natCast, zpow_natCast, ← Pi.pow_apply] using map_pow f x a
  | negSucc a =>
    simp only [show Int.negSucc a = -((a+1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    rw [(transferInv f (fun s => x s ^ (a+1)) (fun s => pow_ne_zero _ (hx s))).2]
    exact congrArg Inv.inv (map_pow f x (a+1))

private theorem eliminate : ∀ (n m : ℕ), 0 < m → ∀ k : Fin m → Fin n → ℤ,
    ∃ P : MvPolynomial (Bool × Fin m) ℚ, P ≠ 0 ∧
      ∀ c : Bool × Fin m → ℂ, aeval c P ≠ 0 → ¬ ∃ z, singular k c z := by
  intro n m hm k
  classical
  let S := {p : ((Bool × Fin m → ℂ) × (Fin n → ℂ)) // singular k p.1 p.2}
  let c : S → Bool × Fin m → ℂ := fun s => s.val.1
  let x : Fin n → S → ℂ := fun i s => s.val.2 i
  let w : Fin m → S → ℂ := fun j s => mode (k j) s.val.2
  let u : S → ℂ := fun _ => Complex.I
  let a : Fin m → S → ℂ := fun j => (fun s => c s (false,j)) - u * (fun s => c s (true,j))
  let b : Fin m → S → ℂ := fun j => (fun s => c s (false,j)) + u * (fun s => c s (true,j))
  have hx (i) (s : S) : x i s ≠ 0 := s.property.1 i
  have hw (j) (s : S) : w j s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i s)
  by_contra! bad
  have dense (p : MvPolynomial (Bool × Fin m) ℚ) (hp : p ≠ 0) :
      ∃ s, aeval (c s) p ≠ 0 := by
    obtain ⟨d,hd,z,hz⟩ := bad p hp
    exact ⟨⟨(d,z),hz⟩, hd⟩
  obtain ⟨K,F,f,e,he,hX⟩ := torusGenericPoint c dense
  let : CharZero K := ⟨fun i j H => by
    apply Nat.cast_injective (R := MvPolynomial (Bool × Fin m) ℚ)
    apply he
    simp only [map_natCast]
    exact H⟩
  have invw (j) : f ((w j)⁻¹) = (f (w j))⁻¹ := (transferInv f _ (hw j)).2
  refine impossible ⟨0,hm⟩ k e he (f u) ?_ (fun i => f (x i))
    (fun i => (transferInv f _ (hx i)).1) (fun j => f (w j)) (fun j => f (a j))
    (fun j => f (b j)) ?_ ?_ ?_ ?_ ?_
  · have hu : u * u = -1 := funext fun _ => Complex.I_mul_I
    rw [← map_mul, hu, map_neg, map_one]
  · intro j
    have W : w j = ∏ i, (fun s => x i s ^ k j i) := by
      funext s
      rw [Finset.prod_apply]
      rfl
    rw [W, map_prod]
    exact Finset.prod_congr rfl fun i _ => transferPow f _ (hx i) _
  · intro j
    simp only [a, map_sub, map_mul, hX]
  · intro j
    simp only [b, map_add, map_mul, hX]
  · have H : (∑ j, (a j * w j + b j * (w j)⁻¹)) = 0 := by
      funext s
      rw [Finset.sum_apply]
      exact s.property.2.1
    simpa only [map_sum, map_add, map_mul, invw, map_zero] using congrArg f H
  · intro i
    have H : (∑ j, (k j i : S → ℂ) * (a j * w j - b j * (w j)⁻¹)) = 0 := by
      funext s
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, Pi.sub_apply, Pi.inv_apply,
        Pi.zero_apply]
      exact s.property.2.2 i
    simpa only [map_sum, map_sub, map_mul, map_intCast, invw, map_zero] using congrArg f H

private theorem modeExp {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) :
    mode k (fun i => Complex.exp (x i * Complex.I)) =
    Complex.exp (phase k x * Complex.I) := by
  simp only [mode, phase, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
    Finset.sum_mul, mul_assoc, Complex.exp_sum, Complex.exp_int_mul]

private theorem eulerPair (a b t : ℝ) :
    ((a : ℂ) - Complex.I * b) * Complex.exp (t * Complex.I) +
      (a + Complex.I * b) * (Complex.exp (t * Complex.I))⁻¹ =
      2 * ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) ∧
    ((a : ℂ) - Complex.I * b) * Complex.exp (t * Complex.I) -
      (a + Complex.I * b) * (Complex.exp (t * Complex.I))⁻¹ =
      (-2 * Complex.I) * ((b * Real.cos t - a * Real.sin t : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.sin_neg, Complex.cos_neg, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · linear_combination -2 * (b : ℂ) * Complex.sin t * Complex.I_sq
  · ring

theorem OMA.solution : type_of% @OMA.S_mo_181283_c2.main := by
  intro n m hm k
  obtain ⟨P,hP,H⟩ := eliminate n m hm k
  refine ⟨P,hP,H,?_⟩
  rintro c hc ⟨x,hx,hg⟩
  apply H _ hc
  refine ⟨fun i => Complex.exp (x i * Complex.I), fun _ => Complex.exp_ne_zero _, ?_, ?_⟩
  · have h := congrArg (fun r : ℝ => 2 * (r : ℂ)) hx
    simp only [T, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_zero, mul_zero] at h
    simp_rw [modeExp, fun a b t => (eulerPair a b t).1]
    exact h
  · intro i
    have h := congrArg (fun r : ℝ => (-2 * Complex.I) * (r : ℂ)) (hg i)
    simp only [partialT, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_zero, mul_zero] at h
    simp_rw [modeExp, fun a b t => (eulerPair a b t).2]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    rw [Complex.ofReal_mul, Complex.ofReal_intCast]
    ring

end
