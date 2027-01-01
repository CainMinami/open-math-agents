import OMAStatements.S_mo_248017_c2

open OMA.S_mo_248017_c2
open scoped Matrix
noncomputable section
namespace Projection

lemma frames (p : P2) (i : I) (hi : onChart p i) :
    Function.Injective (frame (liftAt p i)) ∧
    LinearMap.range (frame (liftAt p i)) = plane p := by
  change p.rep i ≠ 0 at hi
  have hx : liftAt p i ≠ 0 := smul_ne_zero (inv_ne_zero hi) p.rep_nonzero
  constructor
  · intro u v h
    have h₀ := congrArg (fun z : W => z.1 0) h
    have h₁ := congrArg (fun z : W => z.1 1) h
    have h₂ : u 2 = v 2 := smul_left_injective ℂ hx (congrArg Prod.snd h)
    funext j
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h₂
  · ext z
    change (∃ u, frame (liftAt p i) u = z) ↔ z.2 ∈ p.submodule
    rw [p.submodule_eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u 2 * (p.rep i)⁻¹, mul_smul _ _ _⟩
    · rintro ⟨a, ha⟩
      refine ⟨![z.1 0, z.1 1, a * p.rep i], Prod.ext ?_ ?_⟩
      · funext j
        fin_cases j <;> rfl
      · change (a * p.rep i) • ((p.rep i)⁻¹ • p.rep) = z.2
        rw [← mul_smul, mul_assoc, mul_inv_cancel₀ hi, mul_one, ha]

lemma scaleFrame (x : V) (t : ℂ) (ht : t ≠ 0) (u : V) :
    frame (t • x) (Matrix.diagonal ![1,1,t⁻¹] *ᵥ u) = frame x u := by
  simp [frame, Matrix.mulVec_diagonal, ← mul_smul, mul_comm t⁻¹, ht]

lemma scaleChart (p : P2) (i j : I) (hi : onChart p i) (_hj : onChart p j) :
    liftAt p j = H p i j • liftAt p i := by
  unfold liftAt H
  rw [← mul_smul, div_eq_mul_inv, mul_comm (p.rep i), mul_assoc,
    mul_inv_cancel₀ hi, mul_one]

lemma hn (p : P2) (i j : I) (hi : onChart p i) (hj : onChart p j) :
    H p i j ≠ 0 := div_ne_zero hi hj

lemma changeFrame (p : P2) (i j : I) (hi : onChart p i) (hj : onChart p j) (u : V) :
    frame (liftAt p j) (E p i j *ᵥ u) = frame (liftAt p i) u := by
  rw [scaleChart p i j hi hj]
  exact scaleFrame _ _ (hn p i j hi hj) u

lemma determinant (p : P2) (i j : I) : detE p i j = (H p i j)⁻¹ := by
  simp [detE, E, Matrix.det_diagonal, Fin.prod_univ_succ]

lemma ratio (t : ℂ) (ht : t ≠ 0) :
    ∃ p : P2, onChart p 0 ∧ onChart p 1 ∧ H p 0 1 = t := by
  let v : V := ![t,1,0]
  have hv : v ≠ 0 := fun h => ht (congrFun h 0)
  refine ⟨Projectivization.mk ℂ v hv, ?_⟩
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold onChart H
  rw [← ha]
  change (a : ℂ) * t ≠ 0 ∧ (a : ℂ) * 1 ≠ 0 ∧ (a : ℂ) * t / ((a : ℂ) * 1) = t
  simp [ht, mul_comm (a : ℂ) t]

/- 在 U₀ ∩ U₁ 上先取比值 1 消去标架常数，再取 2 检验指数唯一性。 -/
lemma class_of_power (g : LineData) (k : ℤ)
    (hg : ∀ p i j, onChart p i → onChart p j → g p i j = H p i j ^ k) (d : ℤ) :
    HasC1 g d ↔ d = k := by
  constructor
  · rintro ⟨a, ha⟩
    have test (t : ℂ) (ht : t ≠ 0) : t ^ k * (a 0 : ℂ) = t ^ d * (a 1 : ℂ) := by
      obtain ⟨p, hi, hj, he⟩ := ratio t ht
      simpa only [hg p 0 1 hi hj, he] using ha p 0 1 hi hj
    have h : (a 0 : ℂ) = (a 1 : ℂ) := by simpa using test 1 one_ne_zero
    have h2 := test 2 (by norm_num)
    rw [h] at h2
    have heq := congrArg (fun z : ℂ => ‖z‖) (mul_right_cancel₀ (a 1).ne_zero h2.symm)
    apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    simpa only [norm_zpow, Complex.norm_ofNat] using heq
  · rintro rfl
    exact ⟨fun _ => 1, fun p i j hi hj => by rw [hg p i j hi hj]⟩

lemma cE (d : ℤ) : HasC1 detE d ↔ d = -1 :=
  class_of_power detE (-1) (by intros; simp [determinant]) d

lemma cH (d : ℤ) : HasC1 H d ↔ d = 1 :=
  class_of_power H 1 (by intros; simp) d

/- 判别式线丛的特征标来自目标线丛的三次幂和源丛行列式的负二次幂。 -/
lemma det_power (t : ℂ) : t ^ 3 / (t⁻¹) ^ 2 = t ^ (5 : ℤ) := by
  rw [inv_pow, div_inv_eq_mul, ← pow_add]
  norm_num

lemma cD (d : ℤ) : HasC1 detLine d ↔ d = 5 := by
  apply class_of_power
  intro p i j hi hj
  rw [detLine, determinant, det_power]

/- 将三次型的三个槽依次从中心提升到平面。 -/
def normal (x : V) : W := (0,x)

def divided (T : Cubic) (x : V) : Form :=
  LinearMap.mk₂ ℂ (fun u v =>
    T (normal x) (frame x u) (frame x v) +
    T (frame 0 u) (normal x) (frame x v) +
    T (frame 0 u) (frame 0 v) (normal x))
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

def residual (T : Cubic) (x : V) : Form :=
  (2 : ℂ)⁻¹ • (divided T x + (divided T x).flip)

lemma res_apply (T : Cubic) (x u v : V) :
    residual T x u v = (2 : ℂ)⁻¹ * (divided T x u v + divided T x v u) := rfl

lemma splitFrame (x u : V) : frame x u = frame 0 u + u 2 • normal x := by
  simp [frame, normal, Prod.smul_mk, Prod.mk_add_mk]

lemma factorization (T : Cubic) (hT : ContainsCenter T) (x u : V) :
    T (frame x u) (frame x u) (frame x u) = u 2 * residual T x u u := by
  have h : T (frame 0 u) (frame 0 u) (frame 0 u) = 0 := by
    simpa [frame] using hT ![u 0, u 1]
  rw [res_apply]
  simp only [divided, LinearMap.mk₂_apply, splitFrame x u, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h]
  ring

lemma scaleDiv (T : Cubic) (x : V) (t : ℂ) (ht : t ≠ 0) (u v : V) :
    divided T (t • x) (Matrix.diagonal ![1,1,t⁻¹] *ᵥ u)
      (Matrix.diagonal ![1,1,t⁻¹] *ᵥ v) = t * divided T x u v := by
  have hz (w : V) : frame 0 (Matrix.diagonal ![1,1,t⁻¹] *ᵥ w) = frame 0 w := by
    simpa using scaleFrame 0 t ht w
  have hm : normal (t • x) = t • normal x := by simp [normal, Prod.smul_mk]
  simp only [divided, LinearMap.mk₂_apply, scaleFrame x t ht, hz, hm, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

lemma scaleRes (T : Cubic) (x : V) (t : ℂ) (ht : t ≠ 0) (u v : V) :
    residual T (t • x) (Matrix.diagonal ![1,1,t⁻¹] *ᵥ u)
      (Matrix.diagonal ![1,1,t⁻¹] *ᵥ v) = t * residual T x u v := by
  simp only [res_apply, scaleDiv T x t ht]
  ring

lemma rconst (c : ℂ) : Regular (fun _ => c) :=
  ⟨MvPolynomial.C c, fun x => by simp⟩

lemma radd {f g : V → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => by simp only [map_add, ha, hb]⟩

lemma rmul {f g : V → ℂ} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a*b, fun x => by simp only [map_mul, ha, hb]⟩

/- 逐槽使用线性性来检验正则性，不需写出三次曲面的方程。 -/
def PolyVec (f : V → W) : Prop :=
  ∀ A : V → W →ₗ[ℂ] ℂ, (∀ w, Regular (fun x => A x w)) →
    Regular (fun x => A x (f x))

lemma pconst (v : W) : PolyVec (fun _ => v) := fun _ h => h v

lemma padd {f g : V → W} (hf : PolyVec f) (hg : PolyVec g) :
    PolyVec (fun x => f x + g x) := by
  intro A h
  simp only [map_add]
  exact radd (hf A h) (hg A h)

lemma psmul {f : V → ℂ} {g : V → W} (hf : Regular f) (hg : PolyVec g) :
    PolyVec (fun x => f x • g x) := by
  intro A h
  simp only [map_smul, smul_eq_mul]
  exact rmul hf (hg A h)

lemma pnormal : PolyVec normal := by
  let e : I → W := fun i => normal (Pi.single i 1)
  have h (i : I) : PolyVec (fun x : V => x i • e i) :=
    psmul (f := fun x => x i) ⟨MvPolynomial.X i, fun x => by simp⟩ (pconst (e i))
  have he : normal = fun x : V => x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    funext x
    apply Prod.ext
    · simp [normal, e]
    · funext i
      fin_cases i <;> simp [e, normal]
  rw [he]
  exact padd (padd (h 0) (h 1)) (h 2)

lemma pframe (u : V) : PolyVec (fun x => frame x u) := by
  rw [show (fun x => frame x u) = (fun x => frame 0 u + u 2 • normal x) from
    funext (fun x => splitFrame x u)]
  exact padd (pconst _) (psmul (rconst _) pnormal)

lemma regTri (T : Cubic) {f g h : V → W} (hf : PolyVec f) (hg : PolyVec g)
    (hh : PolyVec h) : Regular (fun x => T (f x) (g x) (h x)) := by
  apply hh (fun x => T (f x) (g x))
  intro w
  apply hg (fun x => (T (f x)).flip w)
  intro v
  apply hf (fun _ => (T.flip v).flip w)
  intro u
  exact rconst _

lemma regDiv (T : Cubic) (u v : V) : Regular (fun x => divided T x u v) :=
  radd (radd (regTri T pnormal (pframe u) (pframe v))
    (regTri T (pconst (frame 0 u)) pnormal (pframe v)))
    (regTri T (pconst (frame 0 u)) (pconst (frame 0 v)) pnormal)

lemma regRes (T : Cubic) (u v : V) : Regular (fun x => residual T x u v) :=
  rmul (rconst (2 : ℂ)⁻¹) (radd (regDiv T u v) (regDiv T v u))

lemma regDet (T : Cubic) : Regular (disc (residual T)) := by
  have h (i j : I) : ∃ P : MvPolynomial I ℂ, ∀ x,
      (residual T x).toMatrix' i j = MvPolynomial.eval x P := by
    simp only [LinearMap.BilinForm.toMatrix'_apply]
    exact regRes T _ _
  choose P hP using h
  refine ⟨(Matrix.of P).det, fun x => ?_⟩
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  exact hP i j x

/- 对整张双线性映射取行列式。两个标架变换分别贡献 det M，
目标线丛的标量因子贡献三次幂。 -/
lemma det_transport (B C : Form) (M : Mat) (t : ℂ) (hm : M.det ≠ 0)
    (h : ∀ u v, C (M *ᵥ u) (M *ᵥ v) = t * B u v) :
    C.toMatrix'.det = t ^ 3 / M.det ^ 2 * B.toMatrix'.det := by
  have he : C.comp M.toLin' M.toLin' = t • B := by
    exact LinearMap.ext fun u => LinearMap.ext fun v => h u v
  have hd := congrArg (fun b : Form => b.toMatrix'.det) he
  simp only [LinearMap.BilinForm.toMatrix'_comp, LinearMap.toMatrix'_toLin',
    map_smul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hd
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hm)]
  convert hd using 1
  ring

lemma glue (T : Cubic) (p : P2) (i j : I) (hi : onChart p i) (hj : onChart p j)
    (u v : V) : residual T (liftAt p j) (E p i j *ᵥ u) (E p i j *ᵥ v) =
      H p i j * residual T (liftAt p i) u v := by
  rw [scaleChart p i j hi hj]
  exact scaleRes T _ _ (hn p i j hi hj) u v

lemma glueDisc (T : Cubic) (p : P2) (i j : I) (hi : onChart p i) (hj : onChart p j) :
    disc (residual T) (liftAt p j) = detLine p i j * disc (residual T) (liftAt p i) := by
  have h : detE p i j ≠ 0 := by rw [determinant]; exact inv_ne_zero (hn _ _ _ hi hj)
  exact det_transport _ _ _ _ h (glue T p i j hi hj)

lemma radical (q : V → Form) (p : P2) : singular q p ↔ disc q p.rep = 0 := by
  unfold singular disc
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have ev (u v : V) : q p.rep v u = v ⬝ᵥ (q p.rep).toMatrix' *ᵥ u := by
    rw [← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u, hu, ?_⟩
    funext i
    simpa only [ev, single_dotProduct, one_mul, Pi.zero_apply] using h (Pi.single i 1)
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, fun v => by rw [ev, h, dotProduct_zero]⟩

lemma singular_chart (T : Cubic) (p : P2) (i : I) (hi : onChart p i) :
    singular (residual T) p ↔ disc (residual T) (liftAt p i) = 0 := by
  let t := (p.rep i)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hi
  let M : Mat := Matrix.diagonal ![1,1,t⁻¹]
  have hm : M.det ≠ 0 := by simp [M, Matrix.det_diagonal, Fin.prod_univ_succ, ht]
  have he : disc (residual T) (liftAt p i) = t ^ 3 / M.det ^ 2 * disc (residual T) p.rep :=
    det_transport _ _ M t hm (scaleRes T p.rep t ht)
  rw [radical, he, mul_eq_zero, or_iff_right (div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hm))]

lemma cover (p : P2) : ∃ i, onChart p i := by
  by_contra! h
  exact p.rep_nonzero (funext fun i => not_not.mp (h i))

lemma cocycle (p : P2) (i j k : I) (hi : onChart p i) (hj : onChart p j)
    (hk : onChart p k) :
    E p j k * E p i j = E p i k ∧ H p j k * H p i j = H p i k := by
  have hh : H p j k * H p i j = H p i k := by
    unfold H
    unfold onChart at hi hj hk
    field_simp
  refine ⟨?_, hh⟩
  unfold E
  rw [Matrix.diagonal_mul_diagonal, ← hh]
  congr 1
  funext a
  fin_cases a <;> simp [mul_comm]

lemma components_change (p : P2) (i j : I) (hi : onChart p i) (hj : onChart p j)
    (B C : Form) (h : ∀ u v, C (E p i j *ᵥ u) (E p i j *ᵥ v) = H p i j * B u v) :
    components C = formsChange p i j *ᵥ components B := by
  let m : V := ![1,1,(H p i j)⁻¹]
  have hm (a : I) : m a ≠ 0 := by
    fin_cases a <;> simp [m, hn p i j hi hj]
  have entry (a b : I) :
      C.toMatrix' a b = H p i j / (m a * m b) * B.toMatrix' a b := by
    have hs := h (Pi.single a 1) (Pi.single b 1)
    change C (Matrix.diagonal m *ᵥ _) (Matrix.diagonal m *ᵥ _) = _ at hs
    rw [Matrix.diagonal_mulVec_single, Matrix.diagonal_mulVec_single,
      show (Pi.single a (m a * 1) : V) = m a • Pi.single a 1 from
        Pi.single_smul' a (m a) (1 : ℂ),
      show (Pi.single b (m b * 1) : V) = m b • Pi.single b 1 from
        Pi.single_smul' b (m b) (1 : ℂ)] at hs
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hs
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (hm a) (hm b))]
    simp only [LinearMap.BilinForm.toMatrix'_apply]
    convert hs using 1
    ring
  funext k
  simp only [formsChange, components, Matrix.mulVec_diagonal, E, Matrix.diagonal_apply_eq]
  exact entry _ _

lemma forms_class (d : ℤ) : HasC1 (fun p i j => (formsChange p i j).det) d ↔ d = 10 := by
  apply class_of_power
  intro p i j hi hj
  simp [formsChange, Matrix.det_diagonal, Fin.prod_univ_succ, pairs, E, div_eq_mul_inv]
  ring

lemma unique_residual {T : Cubic} {q r : V → Form}
    (hr : IsResidual T r) (hq : IsResidual T q) : r = q := by
  funext x
  have away (u : V) (hu : u 2 ≠ 0) : r x u u = q x u u :=
    mul_left_cancel₀ hu ((hr.2 x u).symm.trans (hq.2 x u))
  have diag (u : V) : r x u u = q x u u := by
    by_cases hu : u 2 = 0
    · let e : V := ![0,0,1]
      have hp := away (e+u) (by simp [e, hu])
      have hm := away (e-u) (by simp [e, hu])
      have he := away e (by simp [e])
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at hp hm
      linear_combination (hp + hm) / 2 - he
    exact away u hu
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have h := diag (u + v)
  simp only [map_add, LinearMap.add_apply] at h
  linear_combination (h - diag u - diag v + hr.1 x u v - hq.1 x u v) / 2

lemma weight (T : Cubic) (x : V) (t : ℂ) (ht : t ≠ 0) :
    disc (residual T) (t • x) = t ^ (5 : ℤ) * disc (residual T) x := by
  let M : Mat := Matrix.diagonal ![1,1,t⁻¹]
  have hm : M.det = t⁻¹ := by simp [M, Matrix.det_diagonal, Fin.prod_univ_succ]
  have h := det_transport _ _ M t (by rw [hm]; exact inv_ne_zero ht) (scaleRes T x t ht)
  rw [hm, det_power] at h
  exact h

lemma degree (T : Cubic) (hp : ∃ p, ¬ singular (residual T) p) (d : ℤ) :
    DivisorDegree (disc (residual T)) d ↔ d = 5 := by
  obtain ⟨p, h⟩ := hp
  have hnz : disc (residual T) p.rep ≠ 0 := mt (radical _ _).mpr h
  constructor
  · intro hd
    have hs := (hd.2.2 p.rep p.rep_nonzero 2 (by norm_num)).symm.trans
      (weight T p.rep 2 (by norm_num))
    have heq := congrArg (fun z : ℂ => ‖z‖) (mul_right_cancel₀ hnz hs)
    apply (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    simpa only [norm_zpow, Complex.norm_ofNat] using heq
  · rintro rfl
    exact ⟨regDet T, ⟨p.rep, p.rep_nonzero, hnz⟩, fun x _ => weight T x⟩

end Projection

open Projection

theorem OMA.solution : type_of% @OMA.S_mo_248017_c2.main := by
  refine ⟨cover, cocycle, frames, changeFrame, cE, cH, ?_, components_change, forms_class, ?_⟩
  · intro e h d he hh
    rw [(cE e).mp he, (cH h).mp hh, cD]
    norm_num
  intro T hT
  have hr : IsResidual T (residual T) := by
    refine ⟨?_, factorization T hT⟩
    intro x u v
    rw [res_apply, res_apply, add_comm]
  exact ⟨residual T, hr, fun _ h => unique_residual h hr, regRes T, glue T, regDet T,
    glueDisc T, singular_chart T, degree T⟩

end
