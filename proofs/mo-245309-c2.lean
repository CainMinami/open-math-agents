import OMAStatements.S_mo_245309_c2
open OMA.S_mo_245309_c2 Matrix Polynomial

private theorem factor {n : ℕ} (hn : 2 ≤ n) {R : Type} [CommRing R]
    (B : GL (Fin (n+1)) R) (h : PreservesStandardFlag B) :
    minor 3 (by omega) B =
      B ⟨2, by omega⟩ ⟨2, by omega⟩ * minor 2 (by omega) B := by
  let s := Fin.castLE (by omega : 3 ≤ n+1)
  have h0 := h.1 (s 2) (s 0) (by exact le_rfl) (by exact Nat.zero_lt_succ _)
  have h1 := h.1 (s 2) (s 1) (by exact le_rfl) (by exact Nat.lt_succ_self 1)
  unfold minor
  erw [det_fin_three, det_fin_two]
  erw [h0, h1]
  change _ = B (s 2) (s 2) * (B (s 0) (s 0) * B (s 1) (s 1) -
    B (s 0) (s 1) * B (s 1) (s 0))
  ring

-- 以下初等矩阵的构造沿用 mo-245309 的证明，改为任意维数及任意特征。
private def shear {m : ℕ} {R : Type} [CommRing R] {i j : Fin m} (h : i ≠ j)
    (a : R) : GL (Fin m) R :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h a)

private theorem shear_map {m : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {i j : Fin m} (h : i ≠ j) (a : R) :
    GeneralLinearGroup.map f (shear h a) = shear h (f a) := by
  apply GeneralLinearGroup.ext
  intro x y
  change f (Matrix.transvection i j a x y) = Matrix.transvection i j (f a) x y
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

private theorem rowOp {m : ℕ} {R : Type} [CommRing R] {i j : Fin m}
    (h : i ≠ j) (a : R) (M : GL (Fin m) R) (x y : Fin m) :
    (shear h a * M : GL (Fin m) R) x y =
      M x y + if i = x then a * M j y else 0 := by
  change (Matrix.transvection i j a * (M : Matrix (Fin m) (Fin m) R)) x y = _
  rw [Matrix.transvection, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases e : i = x
  · subst x
    simp [Matrix.single_apply]
  · simp [e]

private def path {m : ℕ} {R : Type} [CommRing R] {i j : Fin m} (h : i ≠ j)
    (a b t : R) : GL (Fin m) R :=
  shear h.symm t * (shear h (a*t) * (shear h.symm (b*t) * 1))

private theorem endpoint {m : ℕ} {K : Type} [Field K] {i j : Fin m} (h : i ≠ j)
    (a : K) (ha : a ≠ 0) (x y : Fin m) :
    path h (a-1) (-a⁻¹) 1 x y =
      if x = i then (if y = i then a⁻¹ else if y = j then a-1 else 0)
      else if x = j then (if y = j then a else 0)
      else if x = y then 1 else 0 := by
  simp only [path, rowOp, GeneralLinearGroup.coe_one, Matrix.one_apply]
  by_cases xi : x = i
  · subst x
    by_cases yi : y = i
    · subst y; simp [h.symm]; field_simp; ring
    · by_cases yj : y = j
      · subst y; simp [h, h.symm]
      · simp [yi, yj, Ne.symm yi, Ne.symm yj, h.symm]
  by_cases xj : x = j
  · subst x
    by_cases yi : y = i
    · subst y; simp [h, h.symm]; field_simp; ring
    · by_cases yj : y = j
      · subst y; simp [h, h.symm]
      · simp [yj, Ne.symm yi, Ne.symm yj, h, h.symm]
  simp [xi, xj, Ne.symm xi, Ne.symm xj]


private theorem obstruction (k K : Type) [Field k] [Field K] [Algebra k K] [Infinite K]
    (n : ℕ) (hn : 2 ≤ n) (hn' : 3 ≤ n)
    (iso : RelativeIso k n hn (fun _ => 1)) : False := by
  classical
  obtain ⟨c, nat, equiv⟩ := iso
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let i : Fin (n+1) := ⟨2, by omega⟩
  let j : Fin (n+1) := ⟨3, by omega⟩
  have h : i ≠ j := by simp [i,j]
  let A := path h (C (a-1)) (C (-a⁻¹)) X
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (c K[X] A).isUnit
  have const (t : K) : (c K (path h (a-1) (-a⁻¹) t) : K) = r := by
    let f := (aeval t : K[X] →ₐ[K] K).restrictScalars k
    have H := congrArg Units.val (nat K[X] K f A)
    change (c K (GeneralLinearGroup.map f.toRingHom A) : K) =
      (aeval t : K[X] →ₐ[K] K) (c K[X] A : K[X]) at H
    have hm : GeneralLinearGroup.map f.toRingHom A = path h (a-1) (-a⁻¹) t := by
      have fc (z : K) : f.toRingHom (C z) = z := aeval_C _ _
      have fx : f.toRingHom X = t := aeval_X _
      simp only [A, path, map_mul, map_one, shear_map, fc, fx]
    rw [hm, ← hr, aeval_C] at H
    exact H
  have z : path h (a-1) (-a⁻¹) 0 = 1 := by
    apply GeneralLinearGroup.ext
    intro x y
    simp only [path, rowOp]; simp
  let B := path h (a-1) (-a⁻¹) 1
  have hb (x y) := endpoint h a ha.1 x y
  have hf : PreservesStandardFlag B := by
    have vi : i.val = 2 := rfl
    have vj : j.val = 3 := rfl
    constructor <;> intro x y hx hy <;> unfold B <;> rw [hb] <;>
      split_ifs <;> first | rfl | omega
  have hd : minor 2 (by omega) B = 1 := by
    unfold minor
    erw [det_fin_two]
    let u : Fin (n+1) := ⟨0, by omega⟩
    let v : Fin (n+1) := ⟨1, by omega⟩
    change B u u * B v v - B u v * B v u = 1
    unfold B
    rw [hb, hb, hb, hb]
    simp [u,v,i,j]
  have eq := equiv K 1 B hf
  change (c K (1 * B) : K) * 1 = B i i * minor 2 _ B * (c K 1 : K) at eq
  have hi : B i i = a⁻¹ := by unfold B; rw [hb]; simp
  have eqc : (c K B : K) = (c K 1 : K) := (const 1).trans (by rw [← z]; exact (const 0).symm)
  rw [one_mul, mul_one, hd, mul_one, hi, eqc] at eq
  exact ha.2 (inv_eq_one.mp (mul_right_cancel₀ (c K 1).ne_zero
    (eq.symm.trans (one_mul _).symm)))

theorem OMA.solution : type_of% @OMA.S_mo_245309_c2.main := by
  intro k _ n hn
  constructor
  · refine ⟨fun _ _ _ _ => 1, ?_, ?_⟩
    · intros; simp
    · intro R _ _ A B h
      simp [factor hn B h]
  constructor
  · intro iso
    by_contra ne
    let K := FractionRing k[X]
    let _ : Infinite K := Infinite.of_injective (algebraMap k[X] K)
      (IsFractionRing.injective k[X] K)
    exact obstruction k K n hn (by omega) iso
  · rintro rfl
    refine ⟨fun _ _ _ A => GeneralLinearGroup.det A, ?_, ?_⟩
    · intro R S _ _ _ _ f A
      exact GeneralLinearGroup.map_det f.toRingHom A
    · intro R _ _ A B h
      dsimp only
      rw [map_mul, Units.val_mul, mul_one, ← factor hn B h, mul_comm]
      rfl
