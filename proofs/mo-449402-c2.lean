import OMAStatements.S_mo_449402_c2

/-!
取 H = Q₈，用两个独立的二次特征 x、y 构造一个 64 阶群 C。
C 的元素记录四元数、对 i 的作用以及两个四次根各自的符号。
Q₈ 中 a 1、xa 0 和 xa 1 的平方相同。若截面存在，比较这三个像的平方，
会迫使它们都将 i 变成 -i，这与第三个元素为前两个元素逆序的乘积矛盾。

给定任意带标记的 Q₈ 扩张，用 Hilbert 90 为这两个特征各取一个非零特征向量。
再对它们开平方就得到了所需的两个四次根。记录绝对 Galois 群的作用给出提升，
复共轭保证其满射性。
-/

noncomputable section
namespace QCover
open QuaternionGroup
abbrev Q := QuaternionGroup 2
abbrev A := ↥(algebraicClosure ℚ ℂ)
abbrev Γ := Gal(A/ℚ)

local instance alg : IsAlgClosure ℚ A := algebraicClosure.isAlgClosure ℚ ℂ
local instance closed : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ

def x : Q → Bool
  | a j | xa j => j.val % 2 == 1

def y : Q → Bool
  | a _ => false
  | xa _ => true

theorem xm : ∀ p q : Q, x (p*q) = xor (x p) (x q) := by decide
theorem ym : ∀ p q : Q, y (p*q) = xor (y p) (y q) := by decide
theorem cent : ∀ p : Q, p*p = 1 → x p = false ∧ y p = false ∧
    (∀ q, p*q = q*p) ∧ ∃ q, q*q = p := by decide

/- t 表示是否将 i 变成 -i。符号的乘法同时考虑 i² = -1 和左因子对 i 的作用。 -/
def mix (t b d u v : Bool) : Bool := xor (xor u v) ((xor t b) && d)

theorem mix_assoc : ∀ (t s b d e u v w : Bool),
    mix (xor t s) (xor b d) e (mix t b d u v) w =
      mix t b (xor d e) u (mix s d e v w) := by decide

structure C where
  q : Q
  t : Bool
  u : Bool
  v : Bool
  deriving Fintype, DecidableEq

theorem C.ext {g h : C} (hq : g.q = h.q) (ht : g.t = h.t) (hu : g.u = h.u)
    (hv : g.v = h.v) : g = h := by
  cases g
  cases h
  simp_all

instance : Mul C where
  mul g h := ⟨g.q * h.q, xor g.t h.t, mix g.t (x g.q) (x h.q) g.u h.u,
    mix g.t (y g.q) (y h.q) g.v h.v⟩
instance : One C where
  one := ⟨1,false,false,false⟩
instance : Inv C where
  inv g := ⟨g.q⁻¹, g.t, mix g.t (x g.q) (x g.q) g.u false,
    mix g.t (y g.q) (y g.q) g.v false⟩
theorem mq (g h : C) : (g*h).q = g.q * h.q := rfl
theorem mt (g h : C) : (g*h).t = xor g.t h.t := rfl
theorem mu (g h : C) : (g*h).u = mix g.t (x g.q) (x h.q) g.u h.u := rfl
theorem mv (g h : C) : (g*h).v = mix g.t (y g.q) (y h.q) g.v h.v := rfl
theorem oq : (1 : C).q = 1 := rfl
theorem ot : (1 : C).t = false := rfl
theorem ou : (1 : C).u = false := rfl
theorem ov : (1 : C).v = false := rfl
theorem iq (g : C) : (g⁻¹).q = g.q⁻¹ := rfl
theorem it' (g : C) : (g⁻¹).t = g.t := rfl
theorem iu (g : C) : (g⁻¹).u = mix g.t (x g.q) (x g.q) g.u false := rfl
theorem iv (g : C) : (g⁻¹).v = mix g.t (y g.q) (y g.q) g.v false := rfl

instance : Group C where
  mul_assoc g h k := by
    have B : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by decide
    apply C.ext <;> simp only [mq, mt, mu, mv, mul_assoc, B, xm, ym, mix_assoc]
  one_mul g := by
    have B : ∀ a : Bool, xor false a = a := by decide
    have D : ∀ a u : Bool, mix false false a false u = u := by decide
    apply C.ext <;> simp only [mq, mt, mu, mv, oq, ot, ou, ov, one_mul, B, show x 1 = false from rfl, show y 1 = false from rfl, D]
  mul_one g := by
    have B : ∀ a : Bool, xor a false = a := by decide
    have D : ∀ t a u : Bool, mix t a false u false = u := by decide
    apply C.ext <;> simp only [mq, mt, mu, mv, oq, ot, ou, ov, mul_one, B, show x 1 = false from rfl, show y 1 = false from rfl, D]
  inv_mul_cancel g := by
    have X : ∀ p : Q, x p⁻¹ = x p := by decide
    have Y : ∀ p : Q, y p⁻¹ = y p := by decide
    have B : ∀ a : Bool, xor a a = false := by decide
    have D : ∀ t a u : Bool, mix t a a (mix t a a u false) u = false := by decide
    apply C.ext <;> simp only [mq, mt, mu, mv, iq, it', iu, iv, oq, ot, ou, ov, inv_mul_cancel, X, Y, B, D]

def π : C →* Q := MonoidHom.mk' C.q (fun _ _ => rfl)

theorem nonsplit : ¬ ∃ σ : Q →* C, π.comp σ = MonoidHom.id Q := by
  rintro ⟨σ,hσ⟩
  have h (p : Q) : (σ p).q = p := DFunLike.congr_fun hσ p
  have hu (p : Q) : (σ (p*p)).u = mix (σ p).t (x p) (x p) (σ p).u (σ p).u := by
    rw [map_mul]
    change mix _ (x (σ p).q) (x (σ p).q) _ _ = _
    rw [h]
  have hv (p : Q) : (σ (p*p)).v = mix (σ p).t (y p) (y p) (σ p).v (σ p).v := by
    rw [map_mul]
    change mix _ (y (σ p).q) (y (σ p).q) _ _ = _
    rw [h]
  have z1 : (a 1 : Q) * a 1 = xa 0 * xa 0 := by decide
  have z2 : (a 1 : Q) * a 1 = xa 1 * xa 1 := by decide
  have z3 : (xa 0 : Q) * a 1 = xa 1 := by decide
  have ht : (σ (xa 1)).t = xor (σ (xa 0)).t (σ (a 1)).t := by
    rw [← z3, map_mul]; rfl
  have h1 := (hu (a 1)).symm.trans ((congrArg (fun p => (σ p).u) z1).trans (hu (xa 0)))
  have h2 := (hv (a 1)).symm.trans ((congrArg (fun p => (σ p).v) z1).trans (hv (xa 0)))
  have h3 := (hu (a 1)).symm.trans ((congrArg (fun p => (σ p).u) z2).trans (hu (xa 1)))
  rw [ht] at h3
  simp only [mix, show x (a 1) = true from rfl, show x (xa 0) = false from rfl,
    show x (xa 1) = true from rfl, show y (a 1) = false from rfl, show y (xa 0) = true from rfl,
    Bool.xor_self] at h1 h2 h3
  revert h1 h2 h3
  cases (σ (a 1)).t <;> cases (σ (xa 0)).t <;> decide

/- 复共轭给出 t = true 的对合。它的交换子给出两个独立的符号变换，
且它的四元数分量是一个平方。 -/
theorem full (S : Subgroup C) (h : ∀ p : Q, ∃ g ∈ S, g.q = p)
    (c : C) (hc : c ∈ S) (hs : c.q * c.q = 1) (ht : c.t = true) :
    ∀ g : C, g ∈ S := by
  obtain ⟨hx,hy,hz,p,hp⟩ := cent c.q hs
  have sign (u v : Bool) : (⟨1,false,u,v⟩ : C) ∈ S := by
    obtain ⟨q,hq,hq'⟩ : ∃ q : Q, x q = u ∧ y q = v := by
      cases u <;> cases v <;> decide
    obtain ⟨g,hg,rfl⟩ := h q
    have E : (⟨1,false,u,v⟩ : C) * (g*c) = c*g := by
      have B : ∀ a : Bool, xor false (xor a true) = xor true a := by decide
      have D : ∀ b t i j : Bool, mix false false (xor b false) b
          (mix t b false i j) = mix true false b j i := by decide
      subst u v
      apply C.ext
      · change 1 * (g.q * c.q) = c.q * g.q
        rw [one_mul, hz]
      · change xor false (xor g.t c.t) = xor c.t g.t
        rw [ht]; apply B
      · simp only [mu, mq, xm, hx, ht]; exact D _ _ _ _
      · simp only [mv, mq, ym, hy, ht]; exact D _ _ _ _
    exact (S.mul_mem_cancel_right (S.mul_mem hg hc)).mp (E.symm ▸ S.mul_mem hc hg)
  obtain ⟨b,hb,hbp⟩ := h p
  let d := c * (b*b)
  have hd : d ∈ S := S.mul_mem hc (S.mul_mem hb hb)
  have dq : d.q = 1 := by simp only [d, mq, hbp, hp, hs]
  have dt : d.t = true := by simp [d, mt, ht]
  intro a
  obtain ⟨g,hg,hgq⟩ := h a.q
  obtain ⟨w,hw,hwq,hwt⟩ : ∃ w ∈ S, w.q = a.q ∧ w.t = a.t := by
    by_cases he : g.t = a.t
    · exact ⟨g,hg,hgq,he⟩
    · refine ⟨g*d,S.mul_mem hg hd,by rw [mq,dq,mul_one,hgq],?_⟩
      rw [mt,dt]
      revert he
      cases g.t <;> cases a.t <;> decide
  let r : C := ⟨1,false,xor a.u w.u,xor a.v w.v⟩
  have E : r * w = a := by
    have D : ∀ i j b : Bool, mix false false b (xor i j) j = i := by decide
    apply C.ext
    · change 1 * w.q = _
      rw [one_mul,hwq]
    · change xor false w.t = _
      simp [hwt]
    · exact D _ _ _
    · exact D _ _ _
  exact E ▸ S.mul_mem (show r ∈ S from sign _ _) hw

def pm {R : Type} [Neg R] (b : Bool) (z : R) := if b then -z else z

theorem pm_inj {z : A} (hz : z ≠ 0) {a b : Bool} (h : pm a z = pm b z) :
    a = b := by
  have ne : z ≠ -z := by
    intro e
    apply hz
    exact (show (2 : A) ≠ 0 by norm_num).isUnit.mul_right_inj.mp
      (by rw [mul_zero,two_mul]; exact add_eq_zero_iff_eq_neg.mpr e)
  cases a <;> cases b <;> simp_all [pm, Ne.symm ne]

theorem pm_map (s : Γ) (b : Bool) (z : A) : s (pm b z) = pm b (s z) := by
  cases b <;> simp [pm]

theorem pm_pm (b d : Bool) (z : A) : pm d (pm b z) = pm (xor b d) z := by
  cases b <;> cases d <;> simp [pm]

/- 对每个二次特征应用 Hilbert 90，再在代数闭包中取平方根。 -/
theorem eigen (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (e : Gal(K/ℚ) ≃* Q) (b : Q → Bool)
    (hb : ∀ p q, b (p*q) = xor (b p) (b q)) :
    ∃ w : Kˣ, ∀ s : Gal(K/ℚ), s (w : K) = pm (b (e s)) (w : K) := by
  let f : Gal(K/ℚ) → Kˣ := fun s => pm (b (e s)) 1
  have hf : groupCohomology.IsMulCocycle₁ f := by
    intro g h
    apply Units.ext
    simp only [f, map_mul, hb, AlgEquiv.smul_units_def, Units.val_mul,
      Units.coe_map, MonoidHom.coe_coe]
    cases b (e g) <;> cases b (e h) <;> simp [pm]
  obtain ⟨w,hw⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hf
  have hw' (s : Gal(K/ℚ)) : s (w : K) = pm (b (e s)) (w : K) := by
    have E := congrArg Units.val (div_eq_iff_eq_mul.mp (hw s))
    change s (w : K) = ((pm (b (e s)) (1 : Kˣ) : Kˣ) : K) * (w : K) at E
    cases h : b (e s) <;> simp [h, pm] at E ⊢ <;> exact E
  exact ⟨w,hw'⟩

theorem radical (K : IntermediateField ℚ A) [FiniteDimensional ℚ K] [hK : Normal ℚ K]
    (e : Gal(K/ℚ) ≃* Q) (b : Q → Bool)
    (hb : ∀ p q, b (p*q) = xor (b p) (b q)) :
    ∃ z : A, z ≠ 0 ∧ ∀ s : Γ, s (z^2) = pm (b (e (s.restrictNormal K))) (z^2) := by
  obtain ⟨w,hw'⟩ := eigen K e b hb
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((w : K) : A) (n := 2) (by decide)
  refine ⟨z, ?_, fun s => ?_⟩
  · intro he
    have hn := (map_ne_zero_iff (algebraMap K A) (algebraMap K A).injective).mpr w.ne_zero
    exact hn (hz.symm.trans (by simp [he]))
  · rw [hz]
    refine (AlgEquiv.restrictNormal_commutes s K (w : K)).symm.trans ?_
    rw [hw']
    cases b (e (s.restrictNormal K)) <;> simp [pm]

def cc : Γ := (Complex.conjAe.restrictScalars ℚ).restrictNormal A

theorem cc_apply (z : A) : (cc z : ℂ) = starRingEnd ℂ (z : ℂ) :=
  AlgEquiv.restrictNormal_apply (algebraicClosure ℚ ℂ) (Complex.conjAe.restrictScalars ℚ) z

theorem cc_sq : cc * cc = 1 := by
  ext z
  rw [AlgEquiv.mul_apply, cc_apply, cc_apply]
  simp

theorem cc_i (i : A) (hi : i^2 = -1) : cc i = -i := by
  have h : (i : ℂ)^2 = Complex.I^2 := by
    rw [Complex.I_sq]
    exact (map_pow (algebraMap A ℂ) i 2).symm.trans (by rw [hi,map_neg,map_one])
  apply Subtype.ext
  rw [cc_apply]
  change _ = -(i : ℂ)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he <;> simp [he]

def phase (i : A) (b u : Bool) (z : A) := pm u (if b then i*z else z)

theorem phase_inj {i z : A} (hi : i ≠ 0) (hz : z ≠ 0) {b u v : Bool}
    (h : phase i b u z = phase i b v z) : u = v :=
  pm_inj (by split <;> simp [hi,hz]) h

theorem phase_exists {i : A} (hi : i^2 = -1) (s : Γ) (z : A) (b : Bool)
    (h : s (z^2) = pm b (z^2)) : ∃ u, s z = phase i b u z := by
  have he : (s z)^2 = (if b then i*z else z)^2 := by
    rw [← map_pow, h]
    cases b <;> simp [pm, mul_pow, hi]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e
  · exact ⟨false,e⟩
  · exact ⟨true,e⟩

theorem phase_mul {i : A} (hi : i^2 = -1) (s : Γ) (z : A) (t b d u v : Bool)
    (ht : s i = pm t i) (hu : s z = phase i b u z) :
    s (phase i d v z) = phase i (xor b d) (mix t b d u v) z := by
  have hi' : i * i = -1 := by rw [← sq,hi]
  cases t <;> cases b <;> cases d <;> cases u <;> cases v <;>
    simp [phase, pm, mix, ht, hu, ← mul_assoc, hi']

theorem makeLift (f : Γ →* Q) (hf : Function.Surjective f)
    (ho : IsOpen (f.ker : Set Γ))
    (a b : A) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : ∀ s : Γ, s (a^2) = pm (x (f s)) (a^2))
    (hy : ∀ s : Γ, s (b^2) = pm (y (f s)) (b^2)) :
    ∃ g : Γ →* C, Function.Surjective g ∧ IsOpen (g.ker : Set Γ) ∧
      ∀ s, π (g s) = f s := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : A) (n := 2) (by decide)
  have hi0 : i ≠ 0 := by
    intro h
    simp [h] at hi
  have ti (s : Γ) : ∃ t, s i = pm t i := by
    have he : (s i)^2 = i^2 := by rw [← map_pow,hi,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  choose t ht using ti
  choose u hu using fun s => phase_exists hi s a (x (f s)) (hx s)
  choose v hv using fun s => phase_exists hi s b (y (f s)) (hy s)
  let g : Γ →* C := MonoidHom.mk' (fun s => ⟨f s,t s,u s,v s⟩) (by
    intro s r
    apply C.ext
    · exact map_mul f s r
    · change t (s*r) = xor (t s) (t r)
      apply pm_inj hi0
      rw [← ht, AlgEquiv.mul_apply, ht r, pm_map, ht s, pm_pm]
    · change u (s*r) = mix (t s) (x (f s)) (x (f r)) (u s) (u r)
      apply phase_inj hi0 ha (b := x (f (s*r)))
      rw [← hu, AlgEquiv.mul_apply, hu r, map_mul, xm]
      exact phase_mul hi s a _ _ _ _ _ (ht s) (hu s)
    · change v (s*r) = mix (t s) (y (f s)) (y (f r)) (v s) (v r)
      apply phase_inj hi0 hb (b := y (f (s*r)))
      rw [← hv, AlgEquiv.mul_apply, hv r, map_mul, ym]
      exact phase_mul hi s b _ _ _ _ _ (ht s) (hv s))
  refine ⟨g, ?_, ?_, fun _ => rfl⟩
  · have hh (p : Q) : ∃ w ∈ g.range, w.q = p := by
      obtain ⟨s,hs⟩ := hf p
      exact ⟨g s, ⟨s,rfl⟩,hs⟩
    have hs : f cc * f cc = 1 := by rw [← map_mul, cc_sq, map_one]
    have hc : t cc = true := pm_inj hi0 ((ht cc).symm.trans (cc_i i hi))
    exact full g.range hh (g cc) ⟨cc,rfl⟩ hs hc
  · have hn (z : A) : {s : Γ | s z = z} ∈ nhds (1 : Γ) :=
      (stabilizer_isOpen_of_isIntegral (K := ℚ) z).mem_nhds (show (1 : Γ) z = z from rfl)
    apply Subgroup.isOpen_of_mem_nhds g.ker (g := (1 : Γ))
    filter_upwards [ho.mem_nhds (f.ker.one_mem), hn i, hn a, hn b] with s hs h1 h2 h3
    change f s = 1 at hs
    change s i = i at h1
    change s a = a at h2
    change s b = b at h3
    change g s = 1
    apply C.ext
    · exact hs
    · exact pm_inj hi0 ((ht s).symm.trans h1)
    · have E := hu s
      rw [hs] at E
      exact pm_inj ha (E.symm.trans h2)
    · have E := hv s
      rw [hs] at E
      exact pm_inj hb (E.symm.trans h3)

theorem liftAll (K : IntermediateField ℚ A) [FiniteDimensional ℚ K] [hK : Normal ℚ K]
    (e : Gal(K/ℚ) ≃* Q) :
    ∃ g : Γ →* C, Function.Surjective g ∧ IsOpen (g.ker : Set Γ) ∧
      ∀ s, π (g s) = e (s.restrictNormal K) := by
  let f : Γ →* Q := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom K)
  have hf : Function.Surjective f :=
    e.surjective.comp (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := K) A)
  have ho : IsOpen (f.ker : Set Γ) := by
    apply Subgroup.isOpen_of_mem_nhds f.ker (g := (1 : Γ))
    filter_upwards [(IntermediateField.fixingSubgroup_isOpen K).mem_nhds
      K.fixingSubgroup.one_mem] with s hs
    change e (s.restrictNormal K) = 1
    have he : s.restrictNormal K = 1 := by
      apply AlgEquiv.ext
      intro w
      apply (algebraMap K A).injective
      exact (AlgEquiv.restrictNormal_commutes s K w).trans
        ((IntermediateField.mem_fixingSubgroup_iff K s).mp hs w w.property)
    rw [he,map_one]
  obtain ⟨a,ha,hx⟩ := radical K e x xm
  obtain ⟨b,hb,hy⟩ := radical K e y ym
  exact makeLift f hf ho a b ha hb hx hy

end QCover

open QCover in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449402_c2.main) := by
  intro h
  have hs : Function.Surjective QCover.π := fun q => ⟨⟨q,false,false,false⟩,rfl⟩
  obtain ⟨K,hfin,hgal,e,he⟩ := h C Q QCover.π hs nonsplit
  exact he (liftAll K e)
