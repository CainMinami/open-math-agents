import OMAStatements.S_mo_314075_c2

/-!
The proof uses the jet identity proposed in the follow-up to MathOverflow 314075.
We derive it from actual solutions in `to_law`.

Write c = ℏ/(2m) and U = Re w where wₜ = c i wₓₓ. On complex spatial jets
the space and normalized time directions are X and T = i X². Every finite
list of entries is attained by a finite sum of waves. Pulling back the
density and dividing the flux by c gives the identity Dp(Tz) + Dj(Xz) = 0.

* Twice varying this identity shows that the highest diagonal block of
  the Hessian of p is a constant scalar matrix.
* At a wave of wave number s and amplitude r, vary in modes s+d and s−d.
  Phase integration cancels the flux. The mismatch of the time frequencies
  is 2d², so the averaged radial and tangential Hessians agree as d tends
  to zero. The phase average F therefore satisfies r F'' = F'.
* Consequently the unit-amplitude condition fixes the averaged Hessian at
  zero for every s. Sending s to infinity kills its leading block. Global
  nonnegativity eliminates affine dependence in that block, allowing descent.
-/

open OMA.S_mo_314075_c2 Complex Filter MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace Charge

abbrev V := ℕ → ℂ
variable {k : ℕ}

def X : V →ₗ[ℝ] V where
  toFun z n := z (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def R : V →ₗ[ℝ] V where
  toFun z n := I * z n
  map_add' a b := by ext1; simp [mul_add]
  map_smul' a b := by ext1; simp [real_smul, mul_left_comm]

@[simp] lemma RR (u : V) : R (R u) = -u := by
  ext1; simp [R, ← mul_assoc]

@[simp] lemma XR (u : V) : X (R u) = R (X u) := rfl

def T : V →ₗ[ℝ] V := R.comp (X.comp X)

-- Normalized jets, with the time variable scaled by ℏ/(2m).
def L (k : ℕ) : V →ₗ[ℝ] Jet k where
  toFun z := (fun i => (z i).re, fun i => -(z (i.val+2)).im)
  map_add' a b := by ext <;> simp [add_comm]
  map_smul' a b := by ext <;> simp [real_smul]

lemma onto (a : Jet k) : ∃ z, L k z = a := by
  refine ⟨fun n => (if h : n < k+1 then (a.1 ⟨n,h⟩ : ℂ) else 0) -
    (if h : 2 ≤ n ∧ n-2 < k+1 then (a.2 ⟨n-2,h.2⟩ : ℂ) else 0) * I, ?_⟩
  ext i <;> have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  all_goals simp [L, hi]; split <;> simp

structure Field (k : ℕ) where
  f : Jet k → ℝ
  smooth : ContDiff ℝ ∞ f

namespace Field
variable (p : Field k)
def P (z : V) := p.f (L k z)
def D (z u : V) := fderiv ℝ p.f (L k z) (L k u)
def H (z u v : V) := fderiv ℝ (fderiv ℝ p.f) (L k z) (L k u) (L k v)
def K (z w u v : V) :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ p.f)) (L k z) (L k w) (L k u) (L k v)

lemma sm1 : ContDiff ℝ ∞ (fderiv ℝ p.f) := p.smooth.fderiv_right (by simp)
lemma sm2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ p.f)) := p.sm1.fderiv_right (by simp)

lemma symm (z u v : V) : p.H z u v = p.H z v u :=
  (p.smooth.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq _ _

lemma symm3 (z w u v : V) : p.K z w u v = p.K z u w v :=
  congrArg (fun f : Jet k →L[ℝ] ℝ => f (L k v))
    ((p.sm1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq _ _)

variable {z u v : ℝ → V} {z' u' v' : V} {t : ℝ}

lemma dP (hz : HasDerivAt (fun s => L k (z s)) (L k z') t) :
    HasDerivAt (fun s => p.P (z s)) (p.D (z t) z') t :=
  ((p.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz)

lemma dD (hz : HasDerivAt (fun s => L k (z s)) (L k z') t)
    (hu : HasDerivAt (fun s => L k (u s)) (L k u') t) :
    HasDerivAt (fun s => p.D (z s) (u s)) (p.H (z t) z' (u t) + p.D (z t) u') t :=
  ((p.sm1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz).clm_apply hu

lemma dH (hz : HasDerivAt (fun s => L k (z s)) (L k z') t)
    (hu : HasDerivAt (fun s => L k (u s)) (L k u') t)
    (hv : HasDerivAt (fun s => L k (v s)) (L k v') t) :
    HasDerivAt (fun s => p.H (z s) (u s) (v s))
      (p.K (z t) z' (u t) (v t) + p.H (z t) u' (v t) + p.H (z t) (u t) v') t := by
  simpa only [K, H, add_apply, Function.comp_apply] using
    (((p.sm2.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hz).clm_apply hu).clm_apply hv

@[simp] lemma Hzero (a b : V) : p.H a 0 b = 0 := by simp [H]
@[simp] lemma Hzero' (a b : V) : p.H a b 0 = 0 := by simp [H]
@[simp] lemma Dzero (a : V) : p.D a 0 = 0 := by simp [D]
@[simp] lemma Hneg (a b c : V) : p.H a (-b) c = -p.H a b c := by simp [H]
@[simp] lemma Hneg' (a b c : V) : p.H a b (-c) = -p.H a b c := by simp [H]
@[simp] lemma Hsmul (a b c : V) (r : ℝ) : p.H a (r • b) c = r * p.H a b c := by simp [H]
@[simp] lemma Hsmul' (a b c : V) (r : ℝ) : p.H a b (r • c) = r * p.H a b c := by simp [H]
@[simp] lemma Ksmul (a b c d : V) (r : ℝ) : p.K a (r • b) c d = r * p.K a b c d := by simp [K]

end Field

def lineV (a b : V) (t : ℝ) := a + t • b

lemma dline (k : ℕ) (a b : V) (t : ℝ) :
    HasDerivAt (fun s => L k (lineV a b s)) (L k b) t := by
  simpa [lineV] using (((hasDerivAt_id' t).smul_const (L k b)).const_add (L k a))

lemma dmap (k : ℕ) (a b : V) (M : V →ₗ[ℝ] V) (t : ℝ) :
    HasDerivAt (fun s => L k (M (lineV a b s))) (L k (M b)) t := by
  simpa [lineV] using dline k (M a) (M b) t

lemma dconst (k : ℕ) (a : V) (t : ℝ) :
    HasDerivAt (fun _ => L k a) (L k 0) t := by
  rw [map_zero]; exact hasDerivAt_const _ _

lemma dzero {f : ℝ → ℝ} {x y : ℝ} (h : HasDerivAt f y x) (e : ∀ t, f t = 0) : y = 0 := by
  rw [show f = fun _ => 0 from funext e] at h
  exact h.unique (hasDerivAt_const _ _)

variable {p j : Field k}
def Law (p j : Field k) := ∀ z, p.D z (T z) + j.D z (X z) = 0

lemma vary (h : Law p j) (z u : V) :
    p.H z (T z) u + p.D z (T u) + (j.H z (X z) u + j.D z (X u)) = 0 := by
  have e := dzero ((p.dD (dline k z u 0) (dmap k z u T 0)).add
    (j.dD (dline k z u 0) (dmap k z u X 0))) (fun t => h _)
  simpa [lineV, p.symm z u, j.symm z u] using e

lemma vary2 (h : Law p j) (z u v : V) :
    p.K z (T z) u v + p.H z (T u) v + p.H z u (T v) +
    (j.K z (X z) u v + j.H z (X u) v + j.H z u (X v)) = 0 := by
  have a := dline k z u 0
  have e := dzero (((p.dH a (dmap k z u T 0) (dconst k v 0)).add
    (p.dD a (dconst k (T v) 0))).add ((j.dH a (dmap k z u X 0) (dconst k v 0)).add
    (j.dD a (dconst k (X v) 0)))) (fun t => vary h _ v)
  simpa [lineV, p.symm3 z u, j.symm3 z u] using e

lemma Field.dHline (f : Field k) (z w u v : V) :
    HasDerivAt (fun s => f.H (lineV z w s) u v) (f.K z w u v) 0 := by
  simpa [lineV] using f.dH (dline k z w 0) (dconst k u 0) (dconst k v 0)

def Tail (n : ℕ) (u : V) := ∀ i, i < n → u i = 0
def Y (u : V) : V := fun i => Nat.casesOn i 0 u
@[simp] lemma XY (u : V) : X (Y u) = u := rfl
@[simp] lemma TY (u : V) : T (Y u) = R (X u) := rfl

variable {n : ℕ} {u : V}
lemma Tail.rot (h : Tail n u) : Tail n (R u) := by
  intro i hi; simp [R, h i hi]

lemma Tail.up (h : Tail n u) : Tail (n+1) (Y u) := by
  rintro (_|i) hi
  · rfl
  · exact h i (by omega)

lemma Tail.weaken {m : ℕ} (h : Tail n u) (e : m ≤ n) : Tail m u :=
  fun i hi => h i (lt_of_lt_of_le hi e)

lemma Tail.proj (h : Tail (k+3) u) : L k u = 0 := by
  ext i <;> simp [L, h i.val (by omega), h (i.val+2) (by omega)]

lemma stationary {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (a b : ℝ) : f a = f b :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) a b

-- A finite-order function invariant under total space differentiation
-- is constant. A change in the first unused coordinate lets us vary
-- the preceding component of Xz freely.
lemma shift_constant {F : V → ℝ} {G : V → V → ℝ}
    (df : ∀ z a t, HasDerivAt (fun s => F (lineV z a s)) (G (lineV z a t) a) t)
    (add : ∀ z a b, G z (a+b) = G z a + G z b)
    (dx : ∀ z, G z (X z) = 0)
    (dep : ∀ z a, Tail n a → F (z+a) = F z) (z a : V) : F (z+a) = F z := by
  induction n generalizing z a with
  | zero => exact dep z a (fun i hi => by omega)
  | succ n ih =>
    apply ih
    intro b w hw
    have eg (c v : V) : G (c + Y w) v = G c v := by
      have e : (fun t => F (lineV (c + Y w) v t)) = (fun t => F (lineV c v t)) := by
        ext1 t
        unfold lineV
        rw [add_right_comm, dep _ _ hw.up]
      have hh := df (c + Y w) v 0
      rw [e] at hh
      simpa [lineV] using hh.unique (df c v 0)
    have h : ∀ t, HasDerivAt (fun s => F (lineV b w s)) 0 t := by
      intro t
      have hh := dx (lineV b w t + Y w)
      rw [eg, map_add, XY, add, dx, zero_add] at hh
      exact hh ▸ df b w t
    simpa [lineV] using stationary h 1 0

-- Bound p n means that the Hessian only uses variations of orders < n.
def Bound (p : Field k) (n : ℕ) := ∀ z u v, Tail n u → p.H z u v = 0

lemma finite_bound (p : Field k) : Bound p (k+3) := by
  intro z u v hu
  simp [Field.H, hu.proj]

lemma Bound.third (hp : Bound p n) (z w u v : V) (hu : Tail n u) : p.K z w u v = 0 :=
  dzero (p.dHline z w u v) fun _ => hp _ _ _ hu

lemma flux_bound (h : Law p j) (hp : Bound p (n+1)) : Bound j (n+2) := by
  suffices aux : ∀ m, Bound j (n+2+m) → Bound j (n+2) by
    apply aux (k+3)
    exact fun z u v hu => finite_bound j z u v (hu.weaken (by omega))
  intro m
  induction m with
  | zero => exact id
  | succ m ih =>
    intro hj
    apply ih
    intro z u v hu
    have e := vary2 h z (Y u) v
    have hx : Tail (n+1) (X u) := fun i hi => hu (i+1) (by omega)
    have hy := hu.up.weaken (show n+1 ≤ n+2+m+1 by omega)
    rw [hp.third _ _ _ _ hy, TY, hp _ _ _ hx.rot, hp _ _ _ hy,
      hj.third _ _ _ _ hu.up, XY, hj _ _ _ hu.up] at e
    simpa using e

lemma highest (h : Law p j) (hp : Bound p (n+1)) (hu : Tail n u) (z v : V) :
    j.H z (Y u) v = -p.H z (R u) v := by
  have hj := flux_bound h hp
  have e := vary2 h z (Y (Y u)) v
  have hy := hu.up.up.weaken (show n+1 ≤ n+2 by omega)
  rw [hp.third _ _ _ _ hy, TY, XY, hp _ _ _ hy, hj.third _ _ _ _ hu.up.up,
    XY, hj _ _ _ hu.up.up] at e
  linarith only [e]

lemma top_orth (h : Law p j) (hp : Bound p (n+1)) (hu : Tail n u) (z : V) :
    p.H z (R u) u = 0 := by
  have e := vary2 h z (Y u) (Y u)
  rw [hp.third _ _ _ _ hu.up, p.symm z (T _), hp _ _ _ hu.up,
    XY, j.symm z u, highest h hp hu] at e
  have e' := dzero (j.dHline z (X z) (Y u) (Y u)) (fun t => by
    rw [highest h hp hu, p.symm, hp _ _ _ hu.up, neg_zero])
  linarith only [e,e']

-- On the top block, the spatial derivative of the Hessian is expressed
-- through the flux. Rotating the variation reverses its sign.
lemma top_x (h : Law p j) (hp : Bound p (n+1)) (hu : Tail n u) (z : V) :
    p.K z (X z) (R u) (R u) = j.H z u (R u) := by
  have e := vary2 h z (Y u) (R u)
  rw [hp.third _ _ _ _ hu.up, TY, hp _ _ _ hu.up, XY, XR, highest h hp hu,
    p.symm z (R u)] at e
  have g := j.dHline z (X z) (Y u) (R u)
  simp_rw [highest h hp hu] at g
  have e' := g.unique (p.dHline z (X z) (R u) (R u)).neg
  linarith only [e,e']

lemma top_rot (h : Law p j) (hp : Bound p (n+1)) (hu : Tail n u) (z : V) :
    p.H z (R u) (R u) = p.H z u u := by
  have hh : Tail n (u + R u) := by
    intro i hi; simp [hu _ hi, hu.rot _ hi]
  have e := top_orth h hp hh z
  rw [map_add, RR] at e
  have s := p.symm z u (R u)
  have q := top_orth h hp hu z
  simp only [Field.H, map_add, map_neg, add_apply, neg_apply] at e s q ⊢
  linarith only [e,s,q]

lemma top_constant (h : Law p j) (hp : Bound p (n+1)) (hu : Tail n u) (z : V) :
    p.H z u u = p.H 0 u u := by
  have dx (b : V) : p.K b (X b) u u = 0 := by
    have e := top_x h hp hu b
    have f := top_x h hp hu.rot b
    rw [RR, j.symm, Field.Hneg] at f
    have g := p.dHline b (X b) (R u) (R u)
    simp_rw [top_rot h hp hu] at g
    have d := g.unique (p.dHline b (X b) u u)
    simp only [Field.K, map_neg, neg_apply, neg_neg] at e f d ⊢
    linarith only [e,f,d]
  have df (b a : V) (t : ℝ) :
      HasDerivAt (fun s => p.H (lineV b a s) u u) (p.K (lineV b a t) a u u) t := by
    simpa using p.dH (dline k b a t) (dconst k u t) (dconst k u t)
  have dep : ∀ b a, Tail (k+3) a → p.H (b+a) u u = p.H b u u := by
    intro b a ha
    simp [Field.H, ha.proj]
  simpa using shift_constant (F := fun b => p.H b u u) (G := fun b a => p.K b a u u)
    df (by intros; simp [Field.K]) dx dep 0 z

-- Eliminate a null direction of the Hessian using global nonnegativity.
lemma lower_grad (pos : ∀ z, 0 ≤ p.P z) (hu : ∀ z, p.H z u u = 0) :
    ∀ z, p.D z u = 0 := by
  intro z
  have a (t : ℝ) : HasDerivAt (fun r => p.D (lineV z u r) u) 0 t := by
    simpa [hu] using p.dD (dline k z u t) (dconst k u t)
  have b (t : ℝ) : p.D (lineV z u t) u = p.D z u := by
    simpa [lineV] using stationary a t 0
  have c (t : ℝ) : HasDerivAt (fun r => p.P (lineV z u r) - r * p.D z u) 0 t := by
    simpa [b] using! (p.dP (dline k z u t)).sub ((hasDerivAt_id' t).mul_const (p.D z u))
  by_contra hh
  let t := -(p.P z + 1) / p.D z u
  have e := stationary c t 0
  have he : t * p.D z u = -(p.P z + 1) := div_mul_cancel₀ _ hh
  rw [he, show lineV z u 0 = z by simp [lineV]] at e
  linarith only [e, pos (lineV z u t)]

lemma lower_dir (pos : ∀ z, 0 ≤ p.P z) (hu : ∀ z, p.H z u u = 0) :
    ∀ z v, p.H z u v = 0 := by
  have hd := lower_grad pos hu
  intro z v
  rw [p.symm]
  simpa [lineV] using dzero (p.dD (dline k z v 0) (dconst k u 0)) (fun _ => hd _)

lemma reduce_bound (h : Law p j) (hp : Bound p (n+1)) (pos : ∀ z, 0 ≤ p.P z)
    (hu : Tail n u) (hne : u n ≠ 0) (hz : p.H 0 u u = 0) : Bound p n := by
  have a := lower_dir pos (u := u) fun z => (top_constant h hp hu z).trans hz
  have b := lower_dir pos (u := R u) fun z =>
    (top_rot h hp hu z).trans ((top_constant h hp hu z).trans hz)
  intro z w v hw
  let c := w n / u n
  have hh : Tail (n+1) (w - c.re • u - c.im • R u) := by
    intro i hi
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hlt
    · simp only [Pi.sub_apply, Pi.smul_apply, real_smul, R, LinearMap.coe_mk,
        AddHom.coe_mk]
      have e : c * u i = w i := div_mul_cancel₀ _ hne
      linear_combination -e - congrArg (fun r : ℂ => r * u i) (Complex.re_add_im c)
    · simp [hu _ hlt, hu.rot _ hlt, hw _ hlt]
  have e := hp z _ v hh
  have ha := a z v
  have hb := b z v
  simp only [Field.H, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at e ha hb ⊢
  rwa [ha, hb, mul_zero, mul_zero, sub_zero, sub_zero] at e

-- Fourier directions and their rotation under space and time translations.
def mode (s θ : ℝ) : V := fun i => (I * (s:ℂ))^i * Complex.exp (I * (θ:ℂ))
def period : ℝ := 2 * Real.pi

@[simp] lemma mode_per (s : ℝ) : mode s period = mode s 0 := by
  ext1 i
  simp [mode, period, mul_comm I (2 * (Real.pi : ℂ)), Complex.exp_two_pi_mul_I]

@[simp] lemma Xmode (s θ : ℝ) : X (mode s θ) = s • R (mode s θ) := by
  ext1 i
  simp [X, mode, R, pow_succ, real_smul]
  ring

@[simp] lemma Tmode (s θ : ℝ) : T (mode s θ) = (-s^2) • R (mode s θ) := by
  change R (X (X (mode s θ))) = _
  rw [Xmode, map_smul, XR, Xmode, map_smul, RR]
  simp [smul_smul, sq]

@[simp] lemma TR (v : V) : T (R v) = R (T v) := rfl

lemma dProj {a : ℝ → V} {b : V} {x : ℝ} (k : ℕ)
    (h : ∀ i, HasDerivAt (fun r => a r i) (b i) x) :
    HasDerivAt (fun r => L k (a r)) (L k b) x := by
  change HasDerivAt (fun r => ((fun i : Fin (k+1) => (a r i).re),
    fun i : Fin (k+1) => -(a r (i.val+2)).im)) _ _
  apply HasDerivAt.prodMk
  · apply hasDerivAt_pi.mpr
    intro i
    exact reCLM.hasFDerivAt.comp_hasDerivAt _ (h _)
  · apply hasDerivAt_pi.mpr
    intro i
    exact (imCLM.hasFDerivAt.comp_hasDerivAt _ (h _)).neg

lemma mode_deriv (s θ : ℝ) (i : ℕ) :
    HasDerivAt (fun t => mode s t i) (R (mode s θ) i) θ := by
  have e := (((hasDerivAt_id' θ).ofReal_comp.const_mul I).cexp).const_mul ((I * (s:ℂ))^i)
  simp only [ofReal_one, mul_one] at e
  rw [show (R (mode s θ)) i = (I * (s:ℂ))^i * (Complex.exp (I * (θ:ℂ)) * I) by
    simp [R, mode]; ring]
  exact e

lemma dmode (k : ℕ) (s θ : ℝ) :
    HasDerivAt (fun t => L k (mode s t)) (L k (R (mode s θ))) θ := by
  exact dProj k (mode_deriv s θ)

lemma dRmode (k : ℕ) (s θ : ℝ) :
    HasDerivAt (fun t => L k (R (mode s t))) (L k (-mode s θ)) θ := by
  apply dProj
  intro i
  have e := ((((hasDerivAt_id' θ).ofReal_comp.const_mul I).cexp).const_mul
    ((I * (s:ℂ))^i)).const_mul I
  simp only [ofReal_one, mul_one] at e
  rw [show (-mode s θ) i = I * ((I * (s:ℂ))^i * (Complex.exp (I * (θ:ℂ)) * I)) by
    simp [mode]
    linear_combination -((I * (s:ℂ))^i * Complex.exp (I * (θ:ℂ))) * I_sq]
  exact e

lemma drmode (k : ℕ) (s r θ : ℝ) :
    HasDerivAt (fun t => L k (r • mode s t)) (L k (R (r • mode s θ))) θ := by
  simpa only [map_smul] using! (dmode k s θ).const_smul r

lemma dampl (k : ℕ) (u : V) (r : ℝ) :
    HasDerivAt (fun t => L k (t • u)) (L k u) r := by
  simpa using (hasDerivAt_id' r).smul_const (L k u)

lemma contL (k : ℕ) : Continuous (L k) := by
  change Continuous (fun z : V => ((fun i : Fin (k+1) => (z i).re),
    fun i : Fin (k+1) => -(z (i.val+2)).im))
  fun_prop

lemma cmode : Continuous (Function.uncurry mode) := by
  unfold Function.uncurry mode
  fun_prop

lemma cR : Continuous R := by
  change Continuous (fun z : V => fun i => I * z i)
  fun_prop

variable {A : Type} [TopologicalSpace A] {a b c : A → V}
lemma Field.cP (p : Field k) (ha : Continuous a) :
    Continuous fun x => p.P (a x) := p.smooth.continuous.comp ((contL k).comp ha)
lemma Field.cD (p : Field k) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => p.D (a x) (b x) :=
  (p.sm1.continuous.comp ((contL k).comp ha)).clm_apply ((contL k).comp hb)
lemma Field.cH (p : Field k) (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun x => p.H (a x) (b x) (c x) :=
  ((p.sm2.continuous.comp ((contL k).comp ha)).clm_apply ((contL k).comp hb)).clm_apply
    ((contL k).comp hc)

lemma mode_cont {f g : A → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => mode (f x) (g x) := cmode.comp (hf.prodMk hg)

def avg (f : ℝ → ℝ) := ∫ θ in (0:ℝ)..period, f θ

lemma avg_cont {f : ℝ → ℝ → ℝ} (hf : Continuous (fun x : ℝ × ℝ => f x.1 x.2)) :
    Continuous (fun x => avg (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf 0 period

lemma avg_deriv {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (fun x : ℝ × ℝ => f x.1 x.2))
    (hg : Continuous (fun x : ℝ × ℝ => g x.1 x.2))
    (hd : ∀ r θ, HasDerivAt (fun t => f t θ) (g r θ) r) (r : ℝ) :
    HasDerivAt (fun t => avg (f t)) (avg (g r)) r := by
  have cf (x : ℝ) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have cg (x : ℝ) : Continuous (g x) := hg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := r-1) (b := r+1) |>.prod
    (isCompact_uIcc (a := (0:ℝ)) (b := period))).exists_bound_of_continuousOn hg.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) (bound := fun _ => C)
    (Icc_mem_nhds (show r-1 < r by linarith) (show r < r+1 by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (cf x).aestronglyMeasurable
  · exact (cf r).intervalIntegrable _ _
  · exact (cg r).aestronglyMeasurable
  · exact Eventually.of_forall fun θ hθ x hx => hC (x,θ) ⟨hx, Set.uIoc_subset_uIcc hθ⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ x _ => hd x θ

lemma avg_zero {f g : ℝ → ℝ} (hper : f period = f 0) (hg : Continuous g)
    (hd : ∀ t, HasDerivAt f (g t) t) : avg g = 0 := by
  unfold avg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hg.intervalIntegrable _ _), hper, sub_self]

lemma avg_mul (c : ℝ) (f : ℝ → ℝ) : avg (fun t => c * f t) = c * avg f :=
  intervalIntegral.integral_const_mul _ _

lemma avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t - g t) = avg f - avg g :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

def mix (p : Field k) (s r a b θ : ℝ) :=
  p.H (r • mode s θ) (mode a θ) (R (mode b θ)) +
  p.H (r • mode s θ) (R (mode a θ)) (mode b θ)

def dif (p : Field k) (s r a b θ : ℝ) :=
  p.H (r • mode s θ) (mode a θ) (mode b θ) -
  p.H (r • mode s θ) (R (mode a θ)) (R (mode b θ))

-- The sum of the two mixed variations has matching space frequencies.
-- What remains after taking a phase derivative is precisely 2d² times dif.
set_option maxHeartbeats 800000 in
lemma mix_deriv (h : Law p j) (s r d θ : ℝ) :
    HasDerivAt (fun t => s^2 * mix p s r (s+d) (s-d) t - s * mix j s r (s+d) (s-d) t)
      (2*d^2 * dif p s r (s+d) (s-d) θ) θ := by
  have a := dmode k (s+d) θ
  have b := dmode k (s-d) θ
  have c := dRmode k (s+d) θ
  have e := dRmode k (s-d) θ
  have z := drmode k s r θ
  have da := (((p.dH z a e).add (p.dH z c b)).const_mul (s^2)).sub
    (((j.dH z a e).add (j.dH z c b)).const_mul s)
  have ha := vary2 h (r • mode s θ) (mode (s+d) θ) (R (mode (s-d) θ))
  have hb := vary2 h (r • mode s θ) (R (mode (s+d) θ)) (mode (s-d) θ)
  unfold mix dif
  convert da using 1 <;> try rfl
  simp only [map_smul, Xmode, Tmode, TR, XR, RR, Field.Hneg, Field.Hneg', Field.Ksmul,
    Field.Hsmul, Field.Hsmul'] at ha hb ⊢
  linear_combination ha + hb

lemma right_zero {f : ℝ → ℝ} (hc : Continuous f) (h : ∀ d, 0 < d → f d = 0) : f 0 = 0 := by
  apply tendsto_nhds_unique (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
  exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx => (h x hx).symm)

lemma dif_cont (p : Field k) (s r : ℝ) {a b t : A → ℝ}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous fun x => dif p s r (a x) (b x) (t x) := by
  have hz : Continuous fun x => r • mode s (t x) :=
    (mode_cont continuous_const ht).const_smul r
  exact (p.cH hz (mode_cont ha ht) (mode_cont hb ht)).sub
    (p.cH hz (cR.comp (mode_cont ha ht)) (cR.comp (mode_cont hb ht)))

lemma harmonic (h : Law p j) (s r : ℝ) :
    avg (fun t => p.H (r • mode s t) (mode s t) (mode s t)) =
    avg (fun t => p.H (r • mode s t) (R (mode s t)) (R (mode s t))) := by
  have e : avg (dif p s r s s) = 0 := by
    have e' : avg (dif p s r (s+0) (s-0)) = 0 := by
      apply right_zero (f := fun d => avg (dif p s r (s+d) (s-d)))
      · apply avg_cont (f := fun d => dif p s r (s+d) (s-d))
        exact dif_cont p s r (continuous_const.add continuous_fst)
          (continuous_const.sub continuous_fst) continuous_snd
      intro d hd
      have hh := avg_zero (f := fun t =>
        s^2 * mix p s r (s+d) (s-d) t - s * mix j s r (s+d) (s-d) t)
        (g := fun t => 2*d^2 * dif p s r (s+d) (s-d) t)
        (by simp [mix]) (continuous_const.mul
          (dif_cont p s r continuous_const continuous_const continuous_id)) (mix_deriv h s r d)
      rw [avg_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by positivity)
    simpa using e'
  unfold dif at e
  have c : Continuous (mode s) := mode_cont continuous_const continuous_id
  have cr := cR.comp c
  exact sub_eq_zero.mp ((avg_sub (p.cH (c.const_smul r) c c)
    (p.cH (c.const_smul r) cr cr)).symm.trans e)

def F (p : Field k) (s r : ℝ) := avg fun t => p.P (r • mode s t)
def G (p : Field k) (s r : ℝ) := avg fun t => p.D (r • mode s t) (mode s t)
def B (p : Field k) (s r : ℝ) := avg fun t => p.H (r • mode s t) (mode s t) (mode s t)

lemma dF (p : Field k) (s r : ℝ) : HasDerivAt (F p s) (G p s r) r := by
  exact avg_deriv (f := fun a t => p.P (a • mode s t))
    (g := fun a t => p.D (a • mode s t) (mode s t))
    (p.cP (continuous_fst.smul (mode_cont continuous_const continuous_snd)))
    (p.cD (continuous_fst.smul (mode_cont continuous_const continuous_snd))
      (mode_cont continuous_const continuous_snd)) (fun a t => p.dP (dampl k _ _)) r

lemma dG (p : Field k) (s r : ℝ) : HasDerivAt (G p s) (B p s r) r := by
  refine avg_deriv (f := fun a t => p.D (a • mode s t) (mode s t))
    (g := fun a t => p.H (a • mode s t) (mode s t) (mode s t))
    (p.cD (continuous_fst.smul (mode_cont continuous_const continuous_snd))
      (mode_cont continuous_const continuous_snd))
    (p.cH (continuous_fst.smul (mode_cont continuous_const continuous_snd))
      (mode_cont continuous_const continuous_snd) (mode_cont continuous_const continuous_snd)) ?_ r
  intro a t
  simpa using p.dD (dampl k (mode s t) a) (dconst k (mode s t) a)

lemma radial (h : Law p j) (s r : ℝ) : r * B p s r = G p s r := by
  have hd (t : ℝ) : HasDerivAt (fun θ => p.D (r • mode s θ) (R (mode s θ)))
      (r * p.H (r • mode s t) (R (mode s t)) (R (mode s t)) -
       p.D (r • mode s t) (mode s t)) t := by
    have a := p.dD (drmode k s r t) (dRmode k s t)
    simp only [map_smul, Field.Hsmul, Field.D, map_neg, sub_eq_add_neg] at a ⊢
    exact a
  have c : Continuous (mode s) := mode_cont continuous_const continuous_id
  have c1 : Continuous (fun t => r * p.H (r • mode s t) (R (mode s t)) (R (mode s t))) :=
    continuous_const.mul (p.cH (c.const_smul r) (cR.comp c) (cR.comp c))
  have c2 := p.cD (c.const_smul r) c
  have e := avg_zero (by simp) (c1.sub c2) hd
  have e' := (avg_sub c1 c2).symm.trans e
  rw [avg_mul, ← harmonic h s r] at e'
  exact sub_eq_zero.mp e'

lemma quadratic (h : Law p j) (s : ℝ) : B p s 0 = 2 * F p s 1 - 2 * F p s 0 := by
  have hd (r : ℝ) : HasDerivAt (fun t => 2 * F p s t - t * G p s t) 0 r := by
    have e := ((dF p s r).const_mul 2).sub ((hasDerivAt_id' r).mul (dG p s r))
    rw [show 2 * G p s r - (1 * G p s r + r * B p s r) = 0 by
      rw [radial h]; ring] at e
    exact e
  have hq (r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => G p s t / t) 0 r := by
    have e := (dG p s r).div (hasDerivAt_id' r) hr.ne'
    simpa [mul_comm (B p s r), radial h] using! e
  have hc : Continuous (B p s) := by
    apply avg_cont (f := fun r t => p.H (r • mode s t) (mode s t) (mode s t))
    have c : Continuous (fun x : ℝ × ℝ => mode s x.2) :=
      mode_cont continuous_const continuous_snd
    exact p.cH (continuous_fst.smul c) c c
  have hb : B p s 0 - G p s 1 = 0 := by
    apply right_zero (f := fun r => B p s r - G p s 1) (hc.sub continuous_const)
    intro r hr
    have e := isOpen_Ioi.is_const_of_deriv_eq_zero (f := fun t => G p s t / t)
      isPreconnected_Ioi (fun x hx => (hq x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hq x hx).deriv) hr (show (0:ℝ) < 1 by norm_num)
    rw [← radial h s r, mul_div_cancel_left₀ _ hr.ne', div_one] at e
    exact sub_eq_zero.mpr e
  linarith only [hb, stationary hd 1 0]

def Waves (p : Field k) :=
  ∀ s : ℝ, 0 < s → ∀ θ, p.P (mode s θ) = p.P (mode 1 θ)

lemma same_symbol (h : Law p j) (hw : Waves p) (s : ℝ) (hs : 0 < s) :
    B p s 0 = B p 1 0 := by
  have e := hw s hs
  rw [quadratic h, quadratic h]
  simp [F,e]

-- Rescale the mode by s⁻ⁿ and put t = 1/s. Higher coordinates
-- do not contribute once the Hessian has order at most n.
def scaled (n : ℕ) (t θ : ℝ) : V := fun i =>
  if i ≤ n then (t : ℂ)^(n-i) * Complex.I ^ i * Complex.exp (I * (θ:ℂ)) else 0

lemma scaled_cont (n : ℕ) : Continuous (fun x : ℝ × ℝ => scaled n x.1 x.2) := by
  apply continuous_pi
  intro i
  unfold scaled
  split <;> fun_prop

lemma scaled_tail (n : ℕ) (θ : ℝ) : Tail n (scaled n 0 θ) := by
  intro i hi
  simp [scaled, hi.le, zero_pow (Nat.sub_ne_zero_of_lt hi)]

lemma scaled_eq (n : ℕ) (t θ : ℝ) (ht : 0 < t) :
    Tail (n+1) (scaled n t θ - t^n • mode t⁻¹ θ) := by
  intro i hi
  have hn : i ≤ n := by omega
  have h : (t:ℂ)^n * ((t:ℂ)⁻¹)^i = (t:ℂ)^(n-i) := by
    rw [inv_pow, ← pow_sub₀ _ (show (t:ℂ) ≠ 0 by exact_mod_cast ht.ne') hn]
  simp [scaled, mode, hn, real_smul, mul_pow]
  linear_combination -(Complex.I ^ i * Complex.exp (I * (θ:ℂ))) * h

lemma Bound.congr (hp : Bound p (n+1)) {a b : V} (hh : Tail (n+1) (a-b)) :
    p.H 0 a a = p.H 0 b b := by
  have e := hp 0 _ a hh
  have f := hp 0 _ b hh
  have g := p.symm 0 a b
  simp only [Field.H, map_sub, sub_apply] at e f g ⊢
  linarith

lemma at_infinity (h : Law p j) (hw : Waves p) (hp : Bound p (n+1)) (hn : 0 < n) :
    avg (fun θ => p.H 0 (scaled n 0 θ) (scaled n 0 θ)) = 0 := by
  let f := fun t θ => p.H 0 (scaled n t θ) (scaled n t θ)
  have cf : Continuous (fun t => avg (f t)) :=
    avg_cont (f := f) (p.cH continuous_const (scaled_cont n) (scaled_cont n))
  have e : avg (f 0) - (0:ℝ)^n * (0^n * B p 1 0) = 0 := by
    apply right_zero (f := fun t => avg (f t) - t^n * (t^n * B p 1 0)) (by fun_prop)
    intro t ht
    rw [← same_symbol h hw (t⁻¹) (by positivity)]
    unfold B
    rw [← avg_mul, ← avg_mul]
    apply sub_eq_zero.mpr
    congr 1
    ext1 θ
    unfold f
    rw [hp.congr (scaled_eq n t θ ht)]
    simp
  simpa [zero_pow hn.ne'] using e

lemma pure_mode (n : ℕ) (θ : ℝ) :
    scaled n 0 θ = Real.cos θ • scaled n 0 0 + Real.sin θ • R (scaled n 0 0) := by
  ext1 i
  simp only [Pi.add_apply, Pi.smul_apply, real_smul, R, LinearMap.coe_mk, AddHom.coe_mk,
    scaled, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  split
  · rw [mul_comm I (θ : ℂ), Complex.exp_mul_I]
    simp
    ring
  · simp

lemma top_vanish (h : Law p j) (hw : Waves p) (hp : Bound p (n+1)) :
    p.H 0 (scaled n 0 0) (scaled n 0 0) = 0 := by
  let v := scaled n 0 0
  have hv : Tail n v := scaled_tail n 0
  by_cases hn : n = 0
  · subst n
    rw [← top_rot h hp hv]
    have e : L k (R v) = 0 := by
      ext i <;> simp [v, L, R, scaled]
      split <;> simp [*]
    simp [Field.H, e]
  have hvv (θ : ℝ) : p.H 0 (scaled n 0 θ) (scaled n 0 θ) = p.H 0 v v := by
    rw [pure_mode]
    have e := top_rot h hp hv 0
    have a := top_orth h hp hv 0
    have b := (p.symm 0 v (R v)).trans a
    change p.H 0 (Real.cos θ • v + Real.sin θ • R v)
      (Real.cos θ • v + Real.sin θ • R v) = _
    simp only [Field.H, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at e a b ⊢
    rw [e,a,b]
    have trig := congrArg (fun x => x * p.H 0 v v) (Real.sin_sq_add_cos_sq θ)
    simp only [Field.H] at trig
    linarith only [trig]
  have q := at_infinity h hw hp (Nat.pos_of_ne_zero hn)
  simp_rw [hvv] at q
  simp [avg, period, Real.pi_ne_zero] at q
  exact q

lemma no_charge (h : Law p j) (hw : Waves p) (pos : ∀ z, 0 ≤ p.P z) (a b : Jet k) :
    p.f a = p.f b := by
  have descend (m : ℕ) : Bound p m → Bound p 0 := by
    induction m with
    | zero => exact id
    | succ m ih =>
      intro hp
      exact ih (reduce_bound h hp pos (scaled_tail m 0)
        (by simp [scaled, I_ne_zero]) (top_vanish h hw hp))
  have hp := descend _ (finite_bound p)
  obtain ⟨x,rfl⟩ := onto a
  obtain ⟨y,rfl⟩ := onto b
  have c (z : V) : p.P z = p.P 0 := by
    have hd (t : ℝ) : HasDerivAt (fun r => p.P (r • z)) 0 t := by
      have hz : ∀ w, p.H w z z = 0 := fun w => hp w z z (by intro i hi; omega)
      simpa only [lower_grad pos hz] using p.dP (dampl k z t)
    simpa using stationary hd 1 0
  exact (c x).trans (c y).symm

-- Realization of finite jets. A complex solution of wₜ = c i wₓₓ
-- gives a real solution U = Re w. Here W stores all the x derivatives.
abbrev Family := ℝ → ℝ → V
structure Flow (c : ℝ) (W : Family) : Prop where
  smooth : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2 0)
  dx : ∀ x t i, HasDerivAt (fun y => W y t i) (X (W x t) i) x
  dt : ∀ x t i, HasDerivAt (fun r => W x r i) ((c • T (W x t)) i) t

variable {W : Family} {c m hbar : ℝ}

def train (c s : ℝ) : Family := fun x t => mode s (s*x - c*s^2*t)

lemma train_flow (c s : ℝ) : Flow c (train c s) := by
  constructor
  · change ContDiff ℝ ∞ (fun q : ℝ × ℝ => (I * (s:ℂ))^0 *
      Complex.exp (I * ofRealCLM (s*q.1 - c*s^2*q.2)))
    fun_prop
  · intro x t i
    unfold train
    rw [Xmode]
    have hd := (((hasDerivAt_id' x).const_mul s).sub_const (c*s^2*t))
    rw [mul_one] at hd
    exact (mode_deriv s _ i).scomp x hd
  · intro x t i
    unfold train
    rw [Tmode, smul_smul, show c * (-s^2) = -(c*s^2) by ring]
    have hd := (((hasDerivAt_id' t).const_mul (c*s^2)).const_sub (s*x))
    rw [mul_one] at hd
    exact (mode_deriv s _ i).scomp t hd

def rePart (W : Family) (x t : ℝ) := (W x t 0).re

def scale (k : ℕ) (c : ℝ) : Jet k →L[ℝ] Jet k :=
  (ContinuousLinearMap.fst ℝ _ _).prod (c • ContinuousLinearMap.snd ℝ _ _)

lemma scale_onto (hc : 0 < c) (a : Jet k) : ∃ b, scale k c b = a := by
  refine ⟨(a.1,c⁻¹ • a.2), ?_⟩
  change (a.1, c • c⁻¹ • a.2) = a
  rw [smul_inv_smul₀ hc.ne']

lemma Flow.re_dx (h : Flow c W) (x t : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => rePart W y t) x = (W x t n).re := by
  induction n generalizing x with
  | zero => simp [rePart]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (reCLM.hasFDerivAt.comp_hasDerivAt x (h.dx x t n)).deriv

lemma Flow.re_dt (h : Flow c W) (x t : ℝ) :
    deriv (rePart W x) t = -c * (W x t 2).im := by
  have e := (reCLM.hasFDerivAt.comp_hasDerivAt t (h.dt x t 0)).deriv
  change deriv (rePart W x) t = _ at e
  rw [e]
  simp [T, X, R, real_smul]

lemma Flow.im_dx (h : Flow c W) (x t : ℝ) (n : ℕ) :
    iteratedDeriv n (fun y => deriv (rePart W y) t) x = -c * (W x t (n+2)).im := by
  induction n generalizing x with
  | zero => simpa using h.re_dt x t
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact ((imCLM.hasFDerivAt.comp_hasDerivAt x (h.dx x t (n+2))).const_mul (-c)).deriv

lemma Flow.to_jet (h : Flow c W) (k : ℕ) (x t : ℝ) :
    jet k (rePart W) x t = scale k c (L k (W x t)) := by
  change _ = ((L k (W x t)).1, c • (L k (W x t)).2)
  ext i
  · exact h.re_dx x t _
  · simpa [L, jet] using h.im_dx x t i.val

lemma Flow.solution (h : Flow c W) (hc : c = hbar/(2*m)) :
    Solution m hbar (rePart W) := by
  refine ⟨reCLM.contDiff.comp h.smooth, ?_⟩
  intro x t
  rw [h.re_dx, funext (h.re_dt x)]
  have e := ((imCLM.hasFDerivAt.comp_hasDerivAt t (h.dt x t 2)).const_mul (-c)).deriv
  change deriv (fun r => -c * (W x r 2).im) t = _ at e
  rw [e]
  simp [T, X, R, real_smul]
  rw [hc]
  ring

-- Interpolate by adjoining one new wave number at a time. Subtracting iℓ
-- from the shift kills the new mode and is invertible on every old mode.
inductive Packet (l : ℝ) : V → Prop
  | single (s : ℝ) (hs : l ≤ s) (a : ℂ) : Packet l (a • mode s 0)
  | add {u v} : Packet l u → Packet l v → Packet l (u+v)

def shift (l : ℝ) (u : V) := X u - (I * (l:ℂ)) • u

lemma shift_add (l : ℝ) (u v : V) : shift l (u+v) = shift l u + shift l v := by
  simp only [shift, map_add, smul_add]
  abel

lemma shift_single (l s : ℝ) (a : ℂ) :
    shift l (a • mode s 0) = (I * ((s:ℂ) - l) * a) • mode s 0 := by
  ext1 i
  simp [shift, X, mode, pow_succ]
  ring

lemma lift_packet {l : ℝ} (h : Packet (l+1) u) :
    ∃ v, Packet l v ∧ shift l v = u := by
  induction h with
  | single s hs a =>
    have hne : I * ((s:ℂ) - l) ≠ 0 :=
      mul_ne_zero I_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show s ≠ l by linarith)))
    refine ⟨_, Packet.single s (by linarith) (a / (I * ((s:ℂ) - l))), ?_⟩
    rw [shift_single, mul_div_cancel₀ _ hne]
  | add _ _ ihv ihw =>
    obtain ⟨v,hv,rfl⟩ := ihv
    obtain ⟨w,hw,rfl⟩ := ihw
    exact ⟨_, .add hv hw, shift_add l v w⟩

lemma interpolate (n : ℕ) (l : ℝ) (z : V) :
    ∃ v, Packet l v ∧ ∀ i, i < n → v i = z i := by
  induction n generalizing l z with
  | zero => exact ⟨_, .single l le_rfl 0, by intro i hi; omega⟩
  | succ n ih =>
    obtain ⟨u,hu,hz⟩ := ih (l+1) (shift l z)
    obtain ⟨v,hv,rfl⟩ := lift_packet hu
    let w := v + (z 0 - v 0) • mode l 0
    refine ⟨w, .add hv (.single l le_rfl _), ?_⟩
    have hw : shift l w = shift l v := by simp [w, shift_add, shift_single]
    intro i
    induction i with
    | zero => intro; simp [w,mode]
    | succ i hi =>
      intro hii
      have e := (congrFun hw i).trans (hz i (by omega))
      change w (i+1) - I * (l:ℂ) * w i = z (i+1) - I * (l:ℂ) * z i at e
      rw [hi (by omega)] at e
      linear_combination e

lemma Packet.flow {l : ℝ} (h : Packet l u) (c : ℝ) : ∃ W, Flow c W ∧ W 0 0 = u := by
  induction h with
  | single s hs a =>
    have g := train_flow c s
    refine ⟨fun x t => a • train c s x t, ⟨?_, ?_, ?_⟩, by simp [train]⟩
    · exact contDiff_const.mul g.smooth
    · intro x t i
      exact (g.dx x t i).const_mul a
    · intro x t i
      have e : (c • T (a • train c s x t)) i = a * ((c • T (train c s x t)) i) := by
        simp [T,X,R,real_smul]
        ring
      rw [e]
      exact (g.dt x t i).const_mul a
  | add _ _ ihv ihw =>
    obtain ⟨v,hv,rfl⟩ := ihv
    obtain ⟨w,hw,rfl⟩ := ihw
    refine ⟨fun x t => v x t + w x t, ⟨hv.smooth.add hw.smooth, ?_, ?_⟩, rfl⟩
    · intro x t i
      exact (hv.dx x t i).add (hw.dx x t i)
    · intro x t i
      rw [map_add, smul_add]
      exact (hv.dt x t i).add (hw.dt x t i)

def pull (p : Field k) (c a : ℝ) : Field k :=
  ⟨fun z => a * p.f (scale k c z), contDiff_const.mul (p.smooth.comp (scale k c).contDiff)⟩

lemma law_on_flow (hc : c = hbar/(2*m)) (hc' : 0 < c)
    (h : Conserved m hbar p.f j.f) (g : Flow c W) :
    (pull p c 1).D (W 0 0) (T (W 0 0)) + (pull j c c⁻¹).D (W 0 0) (X (W 0 0)) = 0 := by
  have e := h _ (g.solution hc) 0 0
  simp_rw [g.to_jet] at e
  have dt := (pull p c 1).dP
    (dProj (a := W 0) (b := c • T (W 0 0)) k (g.dt 0 0))
  have dx := (pull j c c⁻¹).dP
    (dProj (a := fun x => W x 0) (b := X (W 0 0)) k (g.dx 0 0))
  have ep : deriv (fun t => p.f (scale k c (L k (W 0 t)))) 0 =
      c * (pull p c 1).D (W 0 0) (T (W 0 0)) := by
    simpa [pull, Field.P, Field.D] using dt.deriv
  have ej : deriv (fun x => j.f (scale k c (L k (W x 0)))) 0 =
      c * (pull j c c⁻¹).D (W 0 0) (X (W 0 0)) := by
    have d := dx.const_mul c
    simp only [Field.P, pull, ← mul_assoc, mul_inv_cancel₀ hc'.ne', one_mul] at d
    exact d.deriv
  rw [ep,ej, ← mul_add] at e
  exact (mul_eq_zero.mp e).resolve_left hc'.ne'

lemma to_law (hc : c = hbar/(2*m)) (hc' : 0 < c)
    (h : Conserved m hbar p.f j.f) : Law (pull p c 1) (pull j c c⁻¹) := by
  intro z
  obtain ⟨u,hu,e⟩ := interpolate (k+5) 0 z
  obtain ⟨W,g,rfl⟩ := hu.flow c
  have a : L k (W 0 0) = L k z := by
    ext i <;> simp [L, e i.val (by omega), e (i.val+2) (by omega)]
  have b : L k (T (W 0 0)) = L k (T z) := by
    ext i <;> simp [L,T,R,X, e (i.val+2) (by omega), e (i.val+4) (by omega)]
  have d : L k (X (W 0 0)) = L k (X z) := by
    ext i <;> simp [L,X, e (i.val+1) (by omega), e (i.val+3) (by omega)]
  simpa only [Field.D,a,b,d] using law_on_flow hc hc' h g

lemma train_re (hm : 0 < m) (hh : 0 < hbar) (hc : c = hbar/(2*m))
    {s : ℝ} (hs : 0 < s) : wave m hbar (c*s^2) = rePart (train c s) := by
  have he : 2*m*(c*s^2)/hbar = s^2 := by
    rw [hc]
    field_simp
  funext x t
  unfold wave
  rw [he, Real.sqrt_sq hs.le]
  simp [rePart, train, mode, Complex.exp_re, ← Complex.ofReal_pow]

lemma to_waves (hm : 0 < m) (hh : 0 < hbar) (hc : c = hbar/(2*m)) (hc' : 0 < c)
    (hw : ∀ x t w v : ℝ, 0 < w → 0 < v →
        p.f (jet k (wave m hbar w) x t) = p.f (jet k (wave m hbar v) x t)) :
    Waves (pull p c 1) := by
  intro s hs θ
  let x := (s+1)*θ/s
  let t := θ/(c*s)
  have e := hw x t (c*s^2) (c*1^2) (by positivity) (by positivity)
  rw [train_re hm hh hc hs, train_re hm hh hc (by norm_num),
    (train_flow c s).to_jet, (train_flow c 1).to_jet] at e
  unfold train at e
  rw [show s*x - c*s^2*t = θ by unfold x t; field_simp; ring,
    show 1*x - c*1^2*t = θ by unfold x t; field_simp; ring] at e
  simpa only [Field.P, pull, one_mul] using e

end Charge
open Charge

theorem OMA.solution : type_of% @OMA.S_mo_314075_c2.main := by
  intro m hbar hm hh
  rintro ⟨k, f, g, hf, hg, pos, ⟨a,b,hab⟩, hc, hw⟩
  let c := hbar / (2*m)
  have hpos : 0 < c := by unfold c; positivity
  let p : Charge.Field k := ⟨f,hf⟩
  let j : Charge.Field k := ⟨g,hg⟩
  have law := to_law (p := p) (j := j) rfl hpos hc
  have waves := to_waves (p := p) hm hh rfl hpos hw
  have nonneg : ∀ z, 0 ≤ (pull p c 1).P z := fun z => by
    simp only [Field.P, pull, one_mul]; exact pos _
  obtain ⟨x,rfl⟩ := scale_onto hpos a
  obtain ⟨y,rfl⟩ := scale_onto hpos b
  apply hab
  simpa only [pull, p, one_mul] using no_charge law waves nonneg x y

