import OMAStatements.S_mo_343318_c2
open CategoryTheory CategoryTheory.Limits AlgebraicTopology OMA.S_mo_343318_c2
open scoped Simplicial Real
noncomputable section
namespace MO343318

abbrev D (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
abbrev v {n : ℕ} (i : Fin (n+1)) : D n := stdSimplex.vertex i

/- 将圆值奇异单形提升到实直线。边两端的角增量与提升的选择无关。 -/
lemma liftEx {n : ℕ} (f : C(D n, Circle)) :
    ∃ g : C(D n, ℝ), ∀ t, Circle.exp (g t) = f t := by
  let : ContractibleSpace (D n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨(v (n := n) 0).val, (v (n := n) 0).property⟩
  let : LocallyPathConnectedSpace (D n) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace _
  obtain ⟨g, ⟨_, h⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (v 0) _ (Circle.exp_arg (f (v 0)))
  exact ⟨g, fun t => congrFun h t⟩

def inc (f : C(D 1, Circle)) : ℝ :=
  (liftEx f).choose (v 1) - (liftEx f).choose (v 0)

lemma inc_eq (f : C(D 1, Circle)) (g : C(D 1, ℝ)) (hg : ∀ t, Circle.exp (g t) = f t) :
    inc f = g (v 1) - g (v 0) := by
  let l := (liftEx f).choose
  have hl : ∀ t, Circle.exp (l t) = f t := (liftEx f).choose_spec
  have h := Circle.isCoveringMap_exp.eq_of_comp_eq
    (l.continuous.sub (continuous_const (y := l (v 0))))
    (g.continuous.sub (continuous_const (y := g (v 0)))) (by
      funext t
      simp only [Function.comp_apply, Pi.sub_apply, Circle.exp_sub, hl, hg])
    (v 0) (by simp)
  exact congrFun h (v 1)

abbrev S := TopCat.toSSet.obj (TopCat.of Circle)
abbrev ev (n : ℕ) : S _⦋n⦌ ≃ C(D n, Circle) :=
  TopCat.toSSetObjEquiv (TopCat.of Circle) (.op ⦋n⦌)

def face {n : ℕ} (i : Fin (n+2)) : C(D n, D (n+1)) :=
  ⟨_, stdSimplex.continuous_map (SimplexCategory.δ i)⟩

lemma ev_face {n : ℕ} (x : S _⦋n+1⦌) (i : Fin (n+2)) (t : D n) :
    ev n (S.δ i x) t = ev (n+1) x (face i t) := rfl

lemma face_v {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    face i (v j) = v (i.succAbove j) := by
  change stdSimplex.map (SimplexCategory.δ i) (stdSimplex.vertex j) = _
  rw [stdSimplex.map_vertex]
  rfl

lemma triangle (x : S _⦋2⦌) :
    inc (ev 1 (S.δ 0 x)) - inc (ev 1 (S.δ 1 x)) + inc (ev 1 (S.δ 2 x)) = 0 := by
  obtain ⟨g, hg⟩ := liftEx (ev 2 x)
  have hi (i : Fin 3) : inc (ev 1 (S.δ i x)) =
      g (v (i.succAbove (1 : Fin 2))) - g (v (i.succAbove (0 : Fin 2))) := by
    rw [inc_eq _ (g.comp (face i)) (fun t => (hg _).trans (ev_face x i t).symm)]
    simp only [ContinuousMap.comp_apply, face_v]
  rw [hi, hi, hi]
  change (g (v 2) - g (v 1)) - (g (v 2) - g (v 0)) + (g (v 1) - g (v 0)) = 0
  ring

def angle : C(D 1, ℝ) :=
  ⟨fun t => 2 * π * t.val 1, continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)⟩

def loop : S _⦋1⦌ := (ev 1).symm ⟨fun t => Circle.exp (angle t), by fun_prop⟩

lemma loop_ev (t : D 1) : ev 1 loop t = Circle.exp (angle t) := by
  simp [loop]

lemma loop_cycle : S.δ 0 loop = S.δ 1 loop := by
  apply (ev 0).injective
  ext t : 1
  rw [Subsingleton.elim t (v 0), ev_face, ev_face, face_v, face_v, loop_ev, loop_ev]
  change Circle.exp (angle (v 1)) = Circle.exp (angle (v 0))
  simp [angle, v, stdSimplex.vertex]

lemma loop_inc : inc (ev 1 loop) = 2 * π := by
  rw [inc_eq _ angle (fun t => (loop_ev t).symm)]
  simp [angle, v, stdSimplex.vertex]

abbrev R := AddCommGrpCat.of ℝ

def weight (r : ℝ) : Z ⟶ R := AddCommGrpCat.ofHom (zmultiplesHom ℝ r)

/- 若二阶同调为零，则任一整数二循环与实值二余循环的配对都为零。 -/
lemma pairing {K : ChainComplex AddCommGrpCat.{0} ℕ}
    (a : Z ⟶ K.X 2) (b : K.X 2 ⟶ R) (ha : a ≫ K.d 2 1 = 0)
    (hb : K.d 3 2 ≫ b = 0) (h : IsZero (K.homology 2)) : a ≫ b = 0 := by
  have e : K.homologyπ 2 ≫ K.homologyι 2 = 0 := by
    rw [h.eq_of_src (K.homologyι 2) 0, comp_zero]
  rw [HomologicalComplex.homology_π_ι] at e
  have h₂ : (ComplexShape.down ℕ).Rel 2 1 := rfl
  have h₃ : (ComplexShape.down ℕ).Rel 3 2 := rfl
  have h' := congrArg (fun f =>
    K.liftCycles a 1 ((ComplexShape.down ℕ).next_eq' h₂) ha ≫ f ≫
      K.descOpcycles b 3 ((ComplexShape.down ℕ).prev_eq' h₃) hb) e
  simpa only [Category.assoc, HomologicalComplex.p_descOpcycles,
    HomologicalComplex.liftCycles_i_assoc, zero_comp, comp_zero] using h'

def isoOfHE {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) :
    (H n).obj (TopCat.of X) ≅ (H n).obj (TopCat.of Y) := by
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  refine ⟨(H n).map f, (H n).map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← (H n).map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := f ≫ g) (g := 𝟙 _) e.left_inv.some Z n
  · rw [← Functor.map_comp, ← (H n).map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := g ≫ f) (g := 𝟙 _) e.right_inv.some Z n

def shift {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (h₁ : IsZero ((H (n+1)).obj (TopCat.of X)))
    (h₀ : IsZero ((H n).obj (TopCat.of X))) :
    relative A (n+1) ≅ (H n).obj (TopCat.of A) := by
  have : Mono (incl A) := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  let f := chains.map (incl A)
  have hs : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  exact hs.δIso (n+1) n rfl h₁ h₀

local instance timeLC : LocallyCompactSpace ↥Time := isClosed_Ici.locallyCompactSpace

section Contractible
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {A : Set X} {x : A} {c : X}

abbrev Contraction (z : X) := (ContinuousMap.id X).Homotopy (ContinuousMap.const X z)
abbrev start : ↥Time := ⟨0, Set.mem_Ici.mpr le_rfl⟩
def cut : C(ℝ, I) := ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
lemma cut_zero {t : ℝ} (ht : t ≤ 0) : cut t = 0 := Set.projIcc_of_le_left zero_le_one ht
lemma cut_one {t : ℝ} (ht : 1 ≤ t) : cut t = 1 := Set.projIcc_of_right_le zero_le_one ht
def delay : C(ℝ, Time) :=
  ⟨fun r => ⟨max 0 r, Set.mem_Ici.mpr (le_max_left _ _)⟩, by fun_prop⟩

def origin (x : A) : C(Fiber A x, A) :=
  ⟨fun p => ⟨p.val.1 start, p.property.1⟩, by fun_prop⟩

def family {B : Type} [TopologicalSpace B] (x : A) (r : C(B, ℝ))
    (hr : ∀ b, 0 < r b) (f : C(B × ↥Time, X))
    (hf : ∀ b, f (b, start) ∈ A) (he : ∀ b (t : Time), r b ≤ t.val → f (b, t) = x.val) :
    C(B, Fiber A x) :=
  ⟨fun b => ⟨(f.curry b, ⟨r b, Set.mem_Ioi.mpr (hr b)⟩), hf b, he b⟩, by fun_prop⟩

/- 沿收缩同伦把整条路径移动到参数 s 处，并在两端补上收缩轨迹，使端点保持不变。 -/
def stretch (x : A) (F : Contraction c) : C((I × Fiber A x) × ↥Time, X) where
  toFun q := F (cut (min q.1.1.val (min q.2.val (q.1.2.val.2.val + 2*q.1.1.val - q.2.val))),
    q.1.2.val.1 (delay (q.2.val - q.1.1.val)))
  continuous_toFun := by
    apply F.continuous.comp
    apply Continuous.prodMk
    · apply cut.continuous.comp
      fun_prop
    · apply Continuous.eval
      · fun_prop
      · apply delay.continuous.comp
        fun_prop

set_option maxHeartbeats 1000000 in
def deform (x : A) (F : Contraction c) : C(I × Fiber A x, Fiber A x) :=
  family x ⟨fun b => b.2.val.2.val + 2*b.1.val, by fun_prop⟩
    (by
      rintro ⟨s,p⟩
      exact add_pos_of_pos_of_nonneg (Set.mem_Ioi.mp p.val.2.property)
        (mul_nonneg (by norm_num) s.property.1))
    (stretch x F)
    (by
      rintro ⟨s,p⟩
      change F (cut (min s.val (min 0 (p.val.2.val + 2*s.val - 0))),
        p.val.1 (delay (0 - s.val))) ∈ A
      have d : delay (0 - s.val) = start := Subtype.ext (max_eq_left (sub_nonpos.mpr s.property.1))
      rw [cut_zero (min_le_of_right_le (min_le_left _ _)), d, F.apply_zero]
      exact p.property.1)
    (by
      rintro ⟨s,p⟩ t ht
      change p.val.2.val + 2*s.val ≤ t.val at ht
      change F (cut (min s.val (min t.val (p.val.2.val + 2*s.val - t.val))),
        p.val.1 (delay (t.val - s.val))) = x.val
      rw [cut_zero (min_le_of_right_le (min_le_of_right_le (sub_nonpos.mpr ht))), F.apply_zero]
      exact p.property.2 _ (le_max_of_le_right (by linarith [s.property.1])))

lemma deform_zero (F : Contraction c) (p : Fiber A x) : deform x F (0,p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    change F (cut (min 0 (min t.val (p.val.2.val + 2*0 - t.val))),
      p.val.1 (delay (t.val - 0))) = p.val.1 t
    have d : delay t.val = t := Subtype.ext (max_eq_right (Set.mem_Ici.mp t.property))
    rw [cut_zero (min_le_left _ _), sub_zero, d, F.apply_zero]
    rfl
  · apply Subtype.ext
    change p.val.2.val + 2*0 = p.val.2.val
    ring

/- 当 s = 1 时，中段路径恒定。将这段停留时间连续缩短到零。 -/
def viaCenter (x : A) (F : Contraction c) : C((A × ↥Time) × ↥Time, X) where
  toFun q := if q.2.val ≤ 1 then F (cut q.2.val, q.1.1.val)
    else F (cut (q.1.2.val + 2 - q.2.val), x.val)
  continuous_toFun := by
    apply Continuous.if_le <;> try fun_prop
    rintro ⟨⟨a,d⟩,t⟩ h
    change t.val = 1 at h
    change F (cut t.val, a.val) = F (cut (d.val + 2 - t.val), x.val)
    rw [cut_one h.ge, cut_one (by linarith [Set.mem_Ici.mp d.property]),
      F.apply_one, F.apply_one]
    rfl

def canonical (x : A) (F : Contraction c) : C(A × ↥Time, Fiber A x) :=
  family x ⟨fun b => b.2.val + 2, by fun_prop⟩
    (fun b => add_pos_of_nonneg_of_pos (Set.mem_Ici.mp b.2.property) (by norm_num))
    (viaCenter x F)
    (by
      rintro ⟨a,d⟩
      change (if (0 : ℝ) ≤ 1 then F (cut 0, a.val) else F (cut (d.val+2-0), x.val)) ∈ A
      rw [if_pos zero_le_one, cut_zero le_rfl, F.apply_zero]
      exact a.property)
    (by
      rintro ⟨a,d⟩ t ht
      change d.val + 2 ≤ t.val at ht
      change (if t.val ≤ 1 then F (cut t.val, a.val) else F (cut (d.val+2-t.val), x.val)) = x.val
      rw [if_neg (by linarith [Set.mem_Ici.mp d.property]), cut_zero (sub_nonpos.mpr ht),
        F.apply_zero]
      rfl)

def duration (x : A) : C(Fiber A x, Time) :=
  ⟨fun p => ⟨p.val.2, Set.mem_Ici.mpr (Set.mem_Ioi.mp p.val.2.property).le⟩, by fun_prop⟩

set_option maxHeartbeats 1000000 in
lemma deform_one (F : Contraction c) (p : Fiber A x) :
    deform x F (1,p) = canonical x F (origin x p, duration x p) := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    change F (cut (min 1 (min t.val (p.val.2.val + 2*1 - t.val))),
      p.val.1 (delay (t.val - 1))) =
      if t.val ≤ 1 then F (cut t.val, p.val.1 start)
      else F (cut (p.val.2.val + 2 - t.val), x.val)
    rw [mul_one]
    have hr : 0 < p.val.2.val := Set.mem_Ioi.mp p.val.2.property
    split
    · next ht =>
      have d : delay (t.val - 1) = start := Subtype.ext (max_eq_left (sub_nonpos.mpr ht))
      rw [d, min_eq_left (by linarith : t.val ≤ p.val.2.val + 2 - t.val), min_eq_right ht]
    · next ht =>
      by_cases h : 1 ≤ p.val.2.val + 2 - t.val
      · rw [min_eq_left (le_min (by linarith) h), cut_one le_rfl, cut_one h,
          F.apply_one, F.apply_one]
        rfl
      · have hp : p.val.1 (delay (t.val - 1)) = x.val :=
          p.property.2 _ (le_max_of_le_right (by linarith))
        rw [hp, min_eq_right (by linarith : p.val.2.val + 2 - t.val ≤ t.val),
          min_eq_right (le_of_not_ge h)]
  · apply Subtype.ext
    change p.val.2.val + 2*1 = p.val.2.val + 2
    rw [mul_one]

def sectionMap (x : A) (F : Contraction c) : C(A, Fiber A x) :=
  ⟨fun a => canonical x F (a, start), by fun_prop⟩

def pause (x : A) (F : Contraction c) : C(Fiber A x, Fiber A x) :=
  ⟨fun p => canonical x F (origin x p, duration x p), by fun_prop⟩

set_option maxHeartbeats 1000000 in
def equivFiber (x : A) (F : Contraction c) : ContinuousMap.HomotopyEquiv A (Fiber A x) where
  toFun := sectionMap x F
  invFun := origin x
  left_inv := by
    have e : (origin x).comp (sectionMap x F) = ContinuousMap.id A := by
      apply ContinuousMap.ext
      intro a
      apply Subtype.ext
      change (if (0 : ℝ) ≤ 1 then F (cut 0, a.val) else F (cut (0+2-0), x.val)) = a.val
      rw [if_pos zero_le_one, cut_zero le_rfl, F.apply_zero]
      rfl
    rw [e]
  right_inv := by
    have h : (ContinuousMap.id (Fiber A x)).Homotopic (pause x F) :=
      ⟨⟨deform x F, deform_zero F, deform_one F⟩⟩
    refine ContinuousMap.Homotopic.trans ?_ h.symm
    refine ⟨{
      toFun := fun q => canonical x F (origin x q.2,
        ⟨q.1.val * (duration x q.2).val,
          Set.mem_Ici.mpr (mul_nonneg q.1.property.1 (Set.mem_Ici.mp (duration x q.2).property))⟩)
      continuous_toFun := by fun_prop
      map_zero_left := ?_
      map_one_left := ?_
    }⟩
    · intro p
      change canonical x F (_, _) = canonical x F (origin x p, start)
      exact congrArg (fun t => canonical x F (origin x p, t)) (Subtype.ext (zero_mul _))
    · intro p
      change canonical x F (_, _) = canonical x F (origin x p, duration x p)
      exact congrArg (fun t => canonical x F (origin x p, t)) (Subtype.ext (one_mul _))

lemma contractible_zero (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero ((H n).obj (TopCat.of X)) :=
  (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat n Z
    (TopCat.of Unit) hn).of_iso (isoOfHE n (ContractibleSpace.hequiv_unit X).some)

end Contractible

abbrev Torus := Circle × Circle
abbrev T := TopCat.toSSet.obj (TopCat.of Torus)
abbrev tev (n : ℕ) : T _⦋n⦌ ≃ C(D n, Torus) :=
  TopCat.toSSetObjEquiv (TopCat.of Torus) (.op ⦋n⦌)
def both {n : ℕ} (a b : S _⦋n⦌) : T _⦋n⦌ :=
  (tev n).symm ((ev n a).prodMk (ev n b))

lemma δ_both {n : ℕ} (a b : S _⦋n+1⦌) (i : Fin (n+2)) :
    T.δ i (both a b) = both (S.δ i a) (S.δ i b) := rfl

abbrev w (a : S _⦋1⦌) := inc (ev 1 a)

/- 两个角增量的杯积在三角形的前边和后边上取值。 -/
def cup (x : T _⦋2⦌) : ℝ :=
  w (S.δ 2 ((ev 2).symm (ContinuousMap.fst.comp (tev 2 x)))) *
  w (S.δ 0 ((ev 2).symm (ContinuousMap.snd.comp (tev 2 x))))

lemma cup_both (a b : S _⦋2⦌) :
    cup (both a b) = w (S.δ 2 a) * w (S.δ 0 b) := rfl

set_option maxHeartbeats 1000000 in
lemma tetra (x : T _⦋3⦌) :
    cup (T.δ 0 x) - cup (T.δ 1 x) + cup (T.δ 2 x) - cup (T.δ 3 x) = 0 := by
  let a := (ev 3).symm (ContinuousMap.fst.comp (tev 3 x))
  let b := (ev 3).symm (ContinuousMap.snd.comp (tev 3 x))
  have hx : x = both a b := rfl
  rw [hx]
  simp only [δ_both, cup_both]
  have ha : w (S.δ 2 (S.δ 0 a)) - w (S.δ 2 (S.δ 1 a)) + w (S.δ 2 (S.δ 2 a)) = 0 := by
    rw [← show S.δ 0 (S.δ 3 a) = S.δ 2 (S.δ 0 a) from
          S.δ_comp_δ_apply (i := 0) (j := 2) (by decide) a,
        ← show S.δ 1 (S.δ 3 a) = S.δ 2 (S.δ 1 a) from
          S.δ_comp_δ_apply (i := 1) (j := 2) (by decide) a,
        show S.δ 2 (S.δ 2 a) = S.δ 2 (S.δ 3 a) from S.δ_comp_δ_self_apply (i := 2) a]
    exact triangle _
  have hb : w (S.δ 0 (S.δ 0 b)) - w (S.δ 0 (S.δ 2 b)) + w (S.δ 0 (S.δ 3 b)) = 0 := by
    rw [show S.δ 0 (S.δ 2 b) = S.δ 1 (S.δ 0 b) from
          S.δ_comp_δ_apply (i := 0) (j := 1) (by decide) b,
        show S.δ 0 (S.δ 3 b) = S.δ 2 (S.δ 0 b) from
          S.δ_comp_δ_apply (i := 0) (j := 2) (by decide) b]
    exact triangle _
  rw [← show S.δ 0 (S.δ 0 b) = S.δ 0 (S.δ 1 b) from S.δ_comp_δ_self_apply (i := 0) b,
      ← show S.δ 2 (S.δ 2 a) = S.δ 2 (S.δ 3 a) from S.δ_comp_δ_self_apply (i := 2) a]
  linear_combination w (S.δ 0 (S.δ 0 b)) * ha - w (S.δ 2 (S.δ 2 a)) * hb

abbrev l := S.σ 1 loop
abbrev r := S.σ 0 loop
abbrev pt := S.σ 0 (S.δ 1 loop)
lemma l0 : S.δ 0 l = pt := by
  have h : S.δ 0 l = S.σ 0 (S.δ 0 loop) :=
    S.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) loop
  rw [h, loop_cycle]
lemma l1 : S.δ 1 l = loop := S.δ_comp_σ_self_apply 1 loop
lemma l2 : S.δ 2 l = loop := S.δ_comp_σ_succ_apply 1 loop
lemma r0 : S.δ 0 r = loop := S.δ_comp_σ_self_apply 0 loop
lemma r1 : S.δ 1 r = loop := S.δ_comp_σ_succ_apply 0 loop
lemma r2 : S.δ 2 r = pt := S.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) loop
lemma pt_zero : w pt = 0 := by
  have h : w (S.δ 0 r) - w (S.δ 1 r) + w (S.δ 2 r) = 0 := triangle _
  simpa [r0,r1,r2] using h

def integrator : (T.chainComplex Z).X 2 ⟶ R :=
  Sigma.desc (fun x : T _⦋2⦌ => weight (cup x))
lemma integrate (x : T _⦋2⦌) : T.ιChainComplex x ≫ integrator = weight (cup x) :=
  Sigma.ι_desc (f := fun _ : T _⦋2⦌ => Z) (fun y => weight (cup y)) x

set_option maxHeartbeats 1000000 in
lemma cocycle : (T.chainComplex Z).d 3 2 ≫ integrator = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc, SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ, Preadditive.add_comp, Preadditive.neg_comp, integrate]
  apply AddCommGrpCat.ext
  intro k
  change (k : ℤ) • cup (T.δ 0 x) + (-(k • cup (T.δ 1 x)) +
    (k • cup (T.δ 2 x) + -(k • cup (T.δ 3 x)))) = (0 : ℝ)
  rw [← smul_neg, ← smul_neg, ← smul_add, ← smul_add, ← smul_add]
  simp only [← add_assoc, ← sub_eq_add_neg, ← add_sub_assoc, tetra, smul_zero]

/- 正方形沿对角线分成两个三角形。取定向差后，对边在环面上抵消。 -/
def square : Z ⟶ (T.chainComplex Z).X 2 :=
  T.ιChainComplex (both l r) - T.ιChainComplex (both r l)

set_option maxHeartbeats 1000000 in
lemma closed : square ≫ (T.chainComplex Z).d 2 1 = 0 := by
  rw [square, Preadditive.sub_comp, SSet.ιChainComplex_d, SSet.ιChainComplex_d]
  norm_num [Fin.sum_univ_succ, δ_both, l0, l1, l2, r0, r1, r2]
  abel

lemma torus_nonzero : ¬ IsZero ((H 2).obj (TopCat.of Torus)) := by
  intro h
  have e := pairing (K := T.chainComplex Z) _ _ closed cocycle h
  rw [square, Preadditive.sub_comp, integrate, integrate, cup_both, cup_both,
      l2, r0, r2, l0, pt_zero, zero_mul] at e
  have h' := ConcreteCategory.congr_hom e (1 : ℤ)
  change (1 : ℤ) • (w loop * w loop) - (1 : ℤ) • (0 : ℝ) = 0 at h'
  rw [one_smul, smul_zero, sub_zero, show w loop = 2 * π from loop_inc] at h'
  exact (by positivity : (2 * π) * (2 * π) ≠ 0) h'

abbrev point : Set Torus := {(1,1)}
def base : point := ⟨(1,1), rfl⟩
abbrev Loops := Fiber point base

lemma relative_nonzero : ¬ IsZero (relative point 2) := by
  intro h
  have : Mono (incl point) := (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  let f := chains.map (incl point)
  have hs : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  have hz : IsZero ((H 2).obj (TopCat.of point)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2 Z
      (TopCat.of point) (by decide)
  have hm : Mono (HomologicalComplex.homologyMap (cokernel.π f) 2) :=
    (hs.homology_exact₂ 2).mono_g (hz.eq_of_src _ _)
  exact torus_nonzero (@IsZero.of_mono _ _ _ _ _ _ hm h)

/- 从固定终点开始，沿两个圆覆盖连续提升 Moore 环路族。
参数 u 对应的取值时刻为 t + (1-u)r，因而 u = 0 时总能选取零提升。 -/
open scoped unitInterval
abbrev Params := Loops × ↥Time

def cursor : C(I × Params, Time) where
  toFun q := ⟨q.2.2.val + (1 - q.1.val) * q.2.1.val.2.val, Set.mem_Ici.mpr
    (add_nonneg (Set.mem_Ici.mp q.2.2.property) (mul_nonneg (sub_nonneg.mpr q.1.property.2)
      (Set.mem_Ioi.mp q.2.1.val.2.property).le))⟩
  continuous_toFun := by fun_prop

def scan (f : C(Torus, Circle)) : C(I × Params, Circle) where
  toFun q := f (q.2.1.val.1 (cursor q))
  continuous_toFun := by
    apply f.continuous.comp
    apply Continuous.eval
    · fun_prop
    · exact cursor.continuous

variable (f : C(Torus, Circle)) (hf : f (1,1) = 1)
include hf in
lemma scan_zero (a : Params) : scan f (0,a) = Circle.exp 0 := by
  change f (a.1.val.1 (cursor (0,a))) = Circle.exp 0
  rw [a.1.property.2, Circle.exp_zero]
  · exact hf
  · change a.1.val.2.val ≤ a.2.val + (1 - (0 : ℝ)) * a.1.val.2.val
    linarith [Set.mem_Ici.mp a.2.property]

def lifted (hf : f (1,1) = 1) : C(I × Params, ℝ) :=
  Circle.isCoveringMap_exp.liftHomotopy (scan f) (ContinuousMap.const _ 0) (scan_zero f hf)

include hf in
lemma projects (q : I × Params) : Circle.exp (lifted f hf q) = scan f q :=
  congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts (scan f)
    (ContinuousMap.const _ 0) (scan_zero f hf)) q

include hf in
lemma lifts_at (p : Loops) (t : Time) :
    Circle.exp (lifted f hf (1,p,t)) = f (p.val.1 t) := by
  have e : cursor (1,p,t) = t := by
    apply Subtype.ext
    change t.val + (1 - (1 : ℝ)) * p.val.2.val = t.val
    ring
  rw [projects]
  change f (p.val.1 (cursor (1,p,t))) = _
  rw [e]

include hf in
lemma stays_zero (p : Loops) (t : Time) (ht : p.val.2.val ≤ t.val) :
    lifted f hf (1,p,t) = 0 := by
  have h (s : I) : scan f (s,p,t) = f base.val := by
    change f (p.val.1 (cursor (s,p,t))) = _
    rw [p.property.2]
    exact ht.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.property.2)
      (Set.mem_Ioi.mp p.val.2.property).le))
  have e := Circle.isCoveringMap_exp.const_of_comp
    (g := fun s : I => lifted f hf (s,p,t)) (by fun_prop)
    (fun s s' => by rw [projects, projects, h, h]) 1 0
  exact e.trans (Circle.isCoveringMap_exp.liftHomotopy_zero (scan f)
    (ContinuousMap.const _ 0) (scan_zero f hf) (p,t))

def latticeAxis : Set ℝ := Circle.exp ⁻¹' {1}
def lattice : Set (ℝ × ℝ) := latticeAxis ×ˢ latticeAxis
def zeroPt : lattice := ⟨(0,0), Circle.exp_zero, Circle.exp_zero⟩
abbrev LiftedLoops := Fiber lattice zeroPt

def liftLoop : C(Loops, LiftedLoops) :=
  family zeroPt ⟨fun p => p.val.2.val, by fun_prop⟩
    (fun p => Set.mem_Ioi.mp p.val.2.property)
    ⟨fun a => (lifted ContinuousMap.fst rfl (1,a), lifted ContinuousMap.snd rfl (1,a)),
      by fun_prop⟩
    (by
      intro p
      have h : p.val.1 start = (1,1) := p.property.1
      exact ⟨(lifts_at ContinuousMap.fst rfl p start).trans (congrArg Prod.fst h),
        (lifts_at ContinuousMap.snd rfl p start).trans (congrArg Prod.snd h)⟩)
    (fun p t ht => Prod.ext (stays_zero ContinuousMap.fst rfl p t ht)
      (stays_zero ContinuousMap.snd rfl p t ht))

def projectLoop : C(LiftedLoops, Loops) :=
  family base ⟨fun p => p.val.2.val, by fun_prop⟩
    (fun p => Set.mem_Ioi.mp p.val.2.property)
    ⟨fun a => (Circle.exp (a.1.val.1 a.2).1, Circle.exp (a.1.val.1 a.2).2), by
      have he : Continuous (fun a : LiftedLoops × ↥Time => a.1.val.1 a.2) :=
        Continuous.eval (by fun_prop) continuous_snd
      exact (Circle.exp.continuous.comp he.fst).prodMk (Circle.exp.continuous.comp he.snd)⟩
    (fun p => Prod.ext p.property.1.1 p.property.1.2)
    (by
      intro p t ht
      change (Circle.exp (p.val.1 t).1, Circle.exp (p.val.1 t).2) = (1,1)
      rw [p.property.2 t ht]
      exact Prod.ext Circle.exp_zero Circle.exp_zero)

lemma roundtrip (p : Loops) : projectLoop (liftLoop p) = p := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  apply ContinuousMap.ext
  intro t
  exact Prod.ext (lifts_at ContinuousMap.fst rfl p t) (lifts_at ContinuousMap.snd rfl p t)

/- 提升空间是格点集嵌入平面的同伦纤维。利用平面可缩性将其同调化为格点集的同调。 -/
lemma lifted_zero : IsZero ((H 1).obj (TopCat.of LiftedLoops)) := by
  let : DiscreteTopology ↥latticeAxis := (Circle.isCoveringMap_exp 1).discreteTopology_fiber
  let : DiscreteTopology ↥lattice :=
    (Homeomorph.Set.prod latticeAxis latticeAxis).discreteTopology_iff.mpr inferInstance
  obtain ⟨c, ⟨F⟩⟩ := id_nullhomotopic (ℝ × ℝ)
  exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 1 Z
    (TopCat.of lattice) one_ne_zero).of_iso (isoOfHE 1 (equivFiber zeroPt F)).symm

lemma loops_zero : IsZero ((H 1).obj (TopCat.of Loops)) := by
  let i : TopCat.of Loops ⟶ TopCat.of LiftedLoops := TopCat.ofHom liftLoop
  let j : TopCat.of LiftedLoops ⟶ TopCat.of Loops := TopCat.ofHom projectLoop
  have e : i ≫ j = 𝟙 _ := by
    ext p : 1
    exact roundtrip p
  rw [IsZero.iff_id_eq_zero, ← (H 1).map_id, ← e, Functor.map_comp,
    lifted_zero.eq_of_src ((H 1).map j) 0, comp_zero]

end MO343318

open MO343318

theorem OMA.solution : type_of% @OMA.S_mo_343318_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    exact relative_nonzero (loops_zero.of_iso e)
  · rintro X _ A x n _ h₁ h₀ ⟨e⟩
    exact ⟨shift A n h₁ h₀ ≪≫ isoOfHE n e⟩
  · intro X _ _ A x n hn
    obtain ⟨c, ⟨F⟩⟩ := id_nullhomotopic X
    exact ⟨shift A n (contractible_zero X (n+1) (Nat.succ_ne_zero n))
      (contractible_zero X n hn.ne') ≪≫ isoOfHE n (equivFiber x F)⟩
