import OMAStatements.S_mo_92098_c2

open OMA.S_mo_92098_c2

private noncomputable def rot (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private theorem rot_mem (t : ℝ) : rot t ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

private theorem radial (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ContDiff ℝ 2 (fun v : ℝ × ℝ × ℝ => f v.1 v.2.1 v.2.2))
    (hi : IsInvariant f) (a b : ℝ) (hab : a ≠ b) :
    deriv (deriv (fun t => f a b t)) 0 =
      2 * ((deriv (fun s => f s b 0) a - deriv (fun t => f a t 0) b) / (a-b)) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun v => f v.1 v.2.1 v.2.2
  let D := fderiv ℝ F
  have hD : Differentiable ℝ D := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hF : Differentiable ℝ F := hf.differentiable (by norm_num)
  have hx (x y z : ℝ) : deriv (fun s => f s y z) x = D (x,y,z) (1,0,0) := by
    have h := ((hF (x,y,z)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x (y,z)))).deriv
    exact h
  have hy (x y z : ℝ) : deriv (fun s => f x s z) y = D (x,y,z) (0,1,0) := by
    have h := ((hF (x,y,z)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y z)))).deriv
    exact h
  have hz (x y z : ℝ) : deriv (fun s => f x y s) z = D (x,y,z) (0,0,1) := by
    have h := ((hF (x,y,z)).hasFDerivAt.comp_hasDerivAt z
      ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))).deriv
    exact h
  have he (z : ℝ) : deriv (fun s => f a b s) z =
      z * ((2 / (a-b)) * (D (a,b,z) (1,0,0) - D (a,b,z) (0,1,0))) := by
    let X := fun t : ℝ => a * Real.cos t ^ 2 + b * Real.sin t ^ 2 - 2*z*Real.sin t*Real.cos t
    let Y := fun t : ℝ => a * Real.sin t ^ 2 + b * Real.cos t ^ 2 + 2*z*Real.sin t*Real.cos t
    let Z := fun t : ℝ => (a-b)*Real.sin t*Real.cos t + z*(Real.cos t^2-Real.sin t^2)
    have hc : ∀ t, F (X t,Y t,Z t) = f a b z := by
      intro t
      apply hi (rot t) (rot_mem t)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot, sym, X, Y, Z, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    have hs := Real.hasDerivAt_sin (0:ℝ)
    have ht := Real.hasDerivAt_cos (0:ℝ)
    have hX : HasDerivAt X (-2*z) 0 := by
      have h := (((ht.pow 2).const_mul a).add ((hs.pow 2).const_mul b)).sub
        ((hs.const_mul (2*z)).mul ht)
      change HasDerivAt X _ 0 at h
      norm_num at h
      simpa only [neg_mul] using h
    have hY : HasDerivAt Y (2*z) 0 := by
      have h := (((hs.pow 2).const_mul a).add ((ht.pow 2).const_mul b)).add
        ((hs.const_mul (2*z)).mul ht)
      change HasDerivAt Y _ 0 at h
      norm_num at h
      exact h
    have hZ : HasDerivAt Z (a-b) 0 := by
      have h := ((hs.const_mul (a-b)).mul ht).add
        (((ht.pow 2).sub (hs.pow 2)).const_mul z)
      change HasDerivAt Z _ 0 at h
      norm_num at h
      exact h
    have hv : (X 0,Y 0,Z 0) = (a,b,z) := by simp [X,Y,Z]
    have h := ((hF (X 0,Y 0,Z 0)).hasFDerivAt.comp_hasDerivAt 0
      (hX.prodMk (hY.prodMk hZ))).deriv
    have hc' : (fun t => F (X t,Y t,Z t)) = fun _ => f a b z := funext hc
    change deriv (fun t => F (X t,Y t,Z t)) 0 = D (X 0,Y 0,Z 0) (-2*z,2*z,a-b) at h
    rw [hc', deriv_const, hv] at h
    have hv' : ((-2*z,2*z,a-b) : ℝ × ℝ × ℝ) =
        (-2*z) • (1,0,0) + (2*z) • (0,1,0) + (a-b) • (0,0,1) := by
      ext <;> simp
    rw [hv', map_add, map_add, map_smul, map_smul, map_smul] at h
    rw [hz]
    field_simp [sub_ne_zero.mpr hab]
    simp only [smul_eq_mul] at h
    linarith
  have hv : Differentiable ℝ (fun z : ℝ => (a,b,z)) :=
    (differentiable_const a).prodMk ((differentiable_const b).prodMk differentiable_id)
  have hd (v : ℝ × ℝ × ℝ) : Differentiable ℝ (fun z : ℝ => D (a,b,z) v) :=
    (hD.comp hv).clm_apply (differentiable_const v)
  let G := fun z : ℝ => (2 / (a-b)) * (D (a,b,z) (1,0,0) - D (a,b,z) (0,1,0))
  have hG : Differentiable ℝ G := ((hd (1,0,0)).sub (hd (0,1,0))).const_mul _
  have h := (hasDerivAt_id (0:ℝ)).mul (hG 0).hasDerivAt
  have he' : deriv (fun t => f a b t) = (fun t => t * G t) := funext he
  change HasDerivAt (fun t => t * G t) _ 0 at h
  rw [he', h.deriv, hx, hy]
  simp [G]
  ring

private theorem sym_det (x y z : ℝ) : (sym x y z).det = x*y-z*z := by
  simp [sym, Matrix.det_fin_two]

private theorem cayley (k : ℕ) (hk : 1 ≤ k) (x y z : ℝ) :
    detOp (fun x y z => (sym x y z).det ^ k) x y z =
        k * (k + 1 / 2) * (sym x y z).det ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp only [detOp, sym_det, Nat.succ_sub_one]
  have dx (s : ℝ) : HasDerivAt (fun t : ℝ => t*y-z*z) y s := by
    simpa using (((hasDerivAt_id s).mul_const y).sub_const (z*z))
  have dy (s : ℝ) : HasDerivAt (fun t : ℝ => s*t-z*z) s y := by
    simpa using (((hasDerivAt_id y).const_mul s).sub_const (z*z))
  have dz (s : ℝ) : HasDerivAt (fun t : ℝ => x*y-t*t) (-2*s) s := by
    have h := (((hasDerivAt_id s).mul (hasDerivAt_id s)).const_sub (x*y))
    have e : -(1 * id s + id s * 1) = -2*s := by simp; ring
    rw [e] at h
    exact h
  have ey (s : ℝ) : deriv (fun t => (s*t-z*z)^m.succ) y =
      (m.succ : ℝ) * (s*y-z*z)^m * s := by
    have h := ((dy s).pow m.succ).deriv
    change deriv (fun t => (s*t-z*z)^m.succ) y = _ at h
    simpa only [Nat.succ_sub_one] using h
  have ez (s : ℝ) : deriv (fun t => (x*y-t*t)^m.succ) s =
      (m.succ : ℝ) * (x*y-s*s)^m * (-2*s) := by
    have h := ((dz s).pow m.succ).deriv
    change deriv (fun t => (x*y-t*t)^m.succ) s = _ at h
    simpa only [Nat.succ_sub_one] using h
  change deriv (fun s => deriv (fun t => (s*t-z*z)^m.succ) y) x -
    1/4 * deriv (fun s => deriv (fun t => (x*y-t*t)^m.succ) s) z = _
  simp_rw [ey, ez]
  have hneg (s : ℝ) : HasDerivAt (fun t : ℝ => -2*t) (-2) s := by
    have h := (hasDerivAt_id s).const_mul (-2:ℝ)
    change HasDerivAt (fun t : ℝ => -2*t) _ s at h
    simpa only [mul_one] using h
  have Hx := (((dx x).pow m).const_mul (m.succ:ℝ)).mul (hasDerivAt_id x)
  have Hz := (((dz z).pow m).const_mul (m.succ:ℝ)).mul (hneg z)
  change HasDerivAt (fun s => (m.succ : ℝ) * (s*y-z*z)^m * s) _ x at Hx
  change HasDerivAt (fun s => (m.succ : ℝ) * (x*y-s*s)^m * (-2*s)) _ z at Hz
  rw [Hx.deriv, Hz.deriv]
  cases m with
  | zero => norm_num <;> ring
  | succ n =>
    simp only [Pi.pow_apply, Nat.succ_sub_one, Nat.cast_succ, Nat.cast_add, Nat.cast_one, id_eq, pow_succ (x*y-z*z) n]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_92098_c2.main := by
  constructor
  · intro f hf hi g hg a b hab
    simp_rw [hg]
    have h := radial f hf hi a b hab
    unfold detOp lapOp
    rw [h]
    constructor <;> ring
  · intro k hk
    refine ⟨?_, cayley k hk⟩
    intro R hR x y z x' y' z' he
    have h : R * R.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (A := R)).mp hR
    have hd : R.det * R.transpose.det = 1 := by
      rw [← Matrix.det_mul, h, Matrix.det_one]
    change (sym x' y' z').det ^ k = (sym x y z).det ^ k
    rw [← he, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, one_mul]
