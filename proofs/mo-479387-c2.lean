import OMAStatements.S_mo_479387_c2
import Mathlib

/-!
Proof of mo-479387-c2. Source of the argument: own proof, starting from the hint in the comments of
https://mathoverflow.net/questions/479387 (a group of order four acting through its square).

Idea. A general part shows that the category of `G`-torsors with an equivariant map to `X` is a stack
(torsors and their morphisms glue), that it is a gerbe when `X` locally has points and `G` acts
transitively on them, that it is banded by the stabilizer, and that it is the base when `X` itself is a
torsor. For `ℤ/4` acting on `Spec ℂ` the stabilizer is `{0, 2} ≅ μ_2`. An object over `Spec ℝ` would have
a point `p` over `Spec ℂ` with `conj p = g p`; then `g` is odd since conjugation moves the two points of
`Spec ℂ`, and `g + g = 0` since conjugation is an involution, which is impossible in `ℤ/4`.
For the guess as written, with `ℂ[x]/(x²+1)`: an object over `T` determines a map `T → Spec ℂ`, since `μ_2`
fixes `ℂ`, and the two objects over `Spec ℂ` with the maps `i` and `-i` have no common restriction over a
covering, because `i ≠ -i`. Gerbes, and stacks equivalent to gerbes over the base, exclude this.
-/

namespace OMA.S_mo_479387_c2
open CategoryTheory AlgebraicGeometry Opposite
universe v u

namespace Pf
section General
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

lemma Z4ext {A : Type} [CommRing A] {e f : ConstZ4 A} (h : e.e = f.e) : e = f := by
  cases e; cases f
  exact (ConstZ4.mk.injEq ..).mpr h

lemma glue {P : Cᵒᵖ ⥤ Type v} (hP : Presieve.IsSheaf J P) {U : C} {S : Sieve U} (hS : S ∈ J U)
    (x : ∀ V (w : V ⟶ U), S w → P.obj (op V))
    (hx : ∀ V W (w : V ⟶ U) (r : W ⟶ V) h h', P.map r.op (x V w h) = x W (r ≫ w) h') :
    ∃ y : P.obj (op U), ∀ V w h, P.map w.op y = x V w h := by
  have := hP S hS (fun V w h => x V w h) 
    ((Presieve.compatible_iff_sieveCompatible (S := S) _).2 fun V W w r h => (hx ..).symm)
  exact ⟨this.choose, fun V w h => this.choose_spec.1 w h⟩

lemma sep {P : Cᵒᵖ ⥤ Type v} (hP : Presieve.IsSheaf J P) {U : C} {S : Sieve U} (hS : S ∈ J U)
    (y y' : P.obj (op U)) (h : ∀ V (w : V ⟶ U), S w → P.map w.op y = P.map w.op y') : y = y' :=
  (hP S hS).isSeparatedFor.ext (fun V w hw => h V w hw)

lemma mkSheaf {P : Cᵒᵖ ⥤ Type v}
    (h1 : ∀ (U : C) (S : Sieve U), S ∈ J U → ∀ (y y' : P.obj (op U)),
      (∀ V (w : V ⟶ U), S w → P.map w.op y = P.map w.op y') → y = y')
    (h2 : ∀ (U : C) (S : Sieve U), S ∈ J U → ∀ (x : ∀ V (w : V ⟶ U), S w → P.obj (op V)),
      (∀ V W (w : V ⟶ U) (r : W ⟶ V) h h', P.map r.op (x V w h) = x W (r ≫ w) h') →
      ∃ y : P.obj (op U), ∀ V w h, P.map w.op y = x V w h) : Presieve.IsSheaf J P := by
  intro U S hS x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  obtain ⟨y, hy⟩ := h2 U S hS (fun V w h => x w h) (fun V W w r h h' => (hx w r h).symm)
  exact ⟨y, fun V w h => hy V w h, fun y' hy' => h1 U S hS _ _ fun V w hw =>
    (hy' w hw).trans (hy V w hw).symm⟩

lemma homSheaf [J.Subcanonical] (T : C) : Presieve.IsSheaf J (yoneda.obj T) :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

lemma homSep [J.Subcanonical] {T U : C} {S : Sieve U} (hS : S ∈ J U) (t t' : U ⟶ T)
    (h : ∀ V (w : V ⟶ U), S w → w ≫ t = w ≫ t') : t = t' :=
  sep (homSheaf (J := J) T) hS t t' (fun V w hw => h V w hw)

lemma homGlue [J.Subcanonical] {T U : C} {S : Sieve U} (hS : S ∈ J U)
    (x : ∀ V (w : V ⟶ U), S w → (V ⟶ T))
    (hx : ∀ V W (w : V ⟶ U) (r : W ⟶ V) h h', r ≫ (x V w h) = x W (r ≫ w) h') :
    ∃ y : U ⟶ T, ∀ V w h, w ≫ y = x V w h :=
  glue (homSheaf (J := J) T) hS x hx

lemma map_map {P : Cᵒᵖ ⥤ Type v} {U V W : C} (w : V ⟶ U) (r : W ⟶ V) (p : P.obj (op U)) :
    P.map r.op (P.map w.op p) = P.map (r ≫ w).op p := by simp

variable {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v} {a : GrpAction G X}

lemma uniq_act (x : QuotObj J a) {U : Cᵒᵖ} {g h : G.obj U} {p : x.P.obj U}
    (e : x.action.act g p = x.action.act h p) : g = h :=
  (x.simply_transitive p (x.action.act h p) (x.π_act h p).symm).unique e rfl

lemma eq_one (x : QuotObj J a) {U : Cᵒᵖ} {g : G.obj U} {p : x.P.obj U}
    (e : x.action.act g p = p) : g = 1 :=
  uniq_act x (e.trans (x.action.one_act p).symm)

lemma local_pt (x : QuotObj J a) {U : C} (t : U ⟶ x.base) :
    ∃ S ∈ J U, ∀ V (w : V ⟶ U), S w → ∃ p : x.P.obj (op V), x.π p = w ≫ t := by
  obtain ⟨S, hS, h⟩ := x.locally_nonempty
  exact ⟨S.pullback t, J.pullback_stable t hS, fun V w hw => h _ hw⟩

lemma nat (φ : X ⟶ X) {U V : Cᵒᵖ} (r : U ⟶ V) (p : X.obj U) :
    X.map r (φ.app U p) = φ.app V (X.map r p) := (NatTrans.naturality_apply φ r p).symm

lemma natt {P Q : Cᵒᵖ ⥤ Type v} (φ : P ⟶ Q) {U V : Cᵒᵖ} (r : U ⟶ V) (p : P.obj U) :
    Q.map r (φ.app U p) = φ.app V (P.map r p) := (NatTrans.naturality_apply φ r p).symm

/-- A point of `x` is the same as a point of `y` and a compatible map to the base of `x`. -/
lemma KL [J.Subcanonical] {x y : QuotObj J a} (φ : QuotHom x y) {U : C} (t : U ⟶ x.base) (s : y.P.obj (op U))
    (h : y.π s = t ≫ φ.base) : ∃! q : x.P.obj (op U), x.π q = t ∧ φ.map.app _ q = s := by
  have uniq : ∀ {V : C} (q q' : x.P.obj (op V)), x.π q = x.π q' →
      φ.map.app _ q = φ.map.app _ q' → q = q' := by
    intro V q q' h1 h2
    obtain ⟨g, hg, -⟩ := x.simply_transitive q q' h1
    have : g = 1 := by
      apply eq_one y (p := φ.map.app _ q)
      rw [← φ.map_act, hg, h2]
    rw [← hg, this, x.action.one_act]
  obtain ⟨S, hS, hloc⟩ := local_pt x t
  have hl : ∀ V (w : V ⟶ U), S w → ∃ q : x.P.obj (op V), x.π q = w ≫ t ∧
      φ.map.app _ q = y.P.map w.op s := by
    intro V w hw
    obtain ⟨q, hq⟩ := hloc V w hw
    obtain ⟨g, hg, -⟩ := y.simply_transitive (φ.map.app _ q) (y.P.map w.op s) (by
      rw [φ.map_π, y.π_map, h, hq]; simp)
    exact ⟨x.action.act g q, by rw [x.π_act, hq], by rw [φ.map_act, hg]⟩
  choose q hq1 hq2 using hl
  obtain ⟨r, hr⟩ := glue x.isSheaf hS q (fun V W w r h h' => uniq _ _
    (by rw [x.π_map, hq1, hq1]; simp) (by rw [← natt, hq2, hq2, map_map]))
  have hr1 : x.π r = t := homSep hS _ _ fun V w hw => by
    rw [← hq1 V w hw, ← hr V w hw, x.π_map]; rfl
  have hr2 : φ.map.app _ r = s := sep y.isSheaf hS _ _ fun V w hw => by
    rw [natt, hr V w hw, hq2]
  exact ⟨r, ⟨hr1, hr2⟩, fun r' hr' => uniq _ _ (hr'.1.trans hr1.symm) (hr'.2.trans hr2.symm)⟩

lemma natExt {P Q : Cᵒᵖ ⥤ Type v} {φ ψ : P ⟶ Q} (h : ∀ U p, φ.app U p = ψ.app U p) : φ = ψ := by
  apply NatTrans.ext
  funext U
  exact ConcreteCategory.hom_ext _ _ fun p => h U p

lemma QHext {x y : QuotObj J a} {φ ψ : QuotHom x y} (h : φ.base = ψ.base) (h' : φ.map = ψ.map) :
    φ = ψ := by
  cases φ; cases ψ
  exact (QuotHom.mk.injEq ..).mpr ⟨h, h'⟩

lemma homExt {x y : QuotObj J a} {φ ψ : x ⟶ y} (h : QuotHom.base φ = QuotHom.base ψ)
    (h' : ∀ U p, (QuotHom.map φ).app U p = (QuotHom.map ψ).app U p) : φ = ψ :=
  QHext h (natExt h')

/-- Constructor for morphisms from functions on points. -/
def mkHom (x y : QuotObj J a) (b : x.base ⟶ y.base) (m : ∀ U, x.P.obj U → y.P.obj U)
    (h1 : ∀ U V (r : U ⟶ V) p, y.P.map r (m U p) = m V (x.P.map r p))
    (h2 : ∀ U p, y.π (m U p) = x.π p ≫ b)
    (h3 : ∀ U g p, m U (x.action.act g p) = y.action.act g (m U p))
    (h4 : ∀ U p, y.f.app U (m U p) = x.f.app U p) : x ⟶ y where
  base := b
  map := { app := fun U => ↾(m U)
           naturality := fun U V r => ConcreteCategory.hom_ext _ _ fun p => (h1 U V r p).symm }
  map_π p := h2 _ p
  map_act g p := h3 _ g p
  map_f := natExt fun U p => h4 U p

lemma f_map {x y : QuotObj J a} (φ : x ⟶ y) {U : Cᵒᵖ} (p : x.P.obj U) :
    y.f.app U ((QuotHom.map φ).app U p) = x.f.app U p := by
  rw [← QuotHom.map_f φ]; rfl

lemma comp_app {x y z : QuotObj J a} (φ : x ⟶ y) (ψ : y ⟶ z) {U : Cᵒᵖ} (p : x.P.obj U) :
    (QuotHom.map (φ ≫ ψ)).app U p = (QuotHom.map ψ).app U ((QuotHom.map φ).app U p) := rfl

/-- Every morphism of a quotient stack is cartesian. -/
lemma lift [J.Subcanonical] {x y z : QuotObj J a} (φ : x ⟶ y) (ψ : z ⟶ y) (g : z.base ⟶ x.base)
    (h : QuotHom.base ψ = g ≫ QuotHom.base φ) :
    ∃! χ : z ⟶ x, QuotHom.base χ = g ∧ χ ≫ φ = ψ := by
  have hk : ∀ (U : Cᵒᵖ) (p : z.P.obj U), ∃! q : x.P.obj U, x.π q = z.π p ≫ g ∧
      (QuotHom.map φ).app U q = (QuotHom.map ψ).app U p := fun U p =>
    KL (U := U.unop) φ (z.π p ≫ g) ((QuotHom.map ψ).app U p) (by rw [QuotHom.map_π, h]; simp)
  choose m hm m3 using hk
  have m1 := fun U p => (hm U p).1
  have m2 := fun U p => (hm U p).2
  refine ⟨mkHom z x g m (fun U V r p => m3 _ _ _ ⟨?_, ?_⟩) m1 (fun U g' p => (m3 _ _ _ ⟨?_, ?_⟩).symm)
    (fun U p => ?_), ⟨rfl, homExt h.symm m2⟩, ?_⟩
  · rw [x.π_map, m1, z.π_map]; simp
  · rw [← natt, m2, natt]
  · rw [x.π_act, m1, z.π_act]
  · rw [QuotHom.map_act, m2, QuotHom.map_act]
  · rw [← f_map φ, m2, f_map]
  · rintro χ ⟨h1, h2⟩
    exact homExt h1 fun U p => m3 _ _ _ ⟨by rw [QuotHom.map_π, h1], by rw [← h2]; rfl⟩

/-- The total space of the pullback of a torsor along a map of bases. -/
def pbP (x : QuotObj J a) {T : C} (r : T ⟶ x.base) : Cᵒᵖ ⥤ Type v where
  obj U := {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}
  map s := ↾fun q => ⟨(x.P.map s q.1.1, s.unop ≫ q.1.2), by
    rw [x.π_map, q.2, Category.assoc]⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
    (by change x.P.map (𝟙 U) q.1.1 = q.1.1; simp) (Category.id_comp _))
  map_comp {U V W} s t := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext (Prod.ext
    (by change x.P.map (s ≫ t) q.1.1 = x.P.map t (x.P.map s q.1.1); simp) (Category.assoc _ _ _))

lemma pbP_sheaf [J.Subcanonical] (x : QuotObj J a) {T : C} (r : T ⟶ x.base) :
    Presieve.IsSheaf J (pbP x r) := by
  refine mkSheaf ?_ ?_
  · intro U S hS y y' h
    apply Subtype.ext
    apply Prod.ext
    · exact sep x.isSheaf hS _ _ fun V w hw => congrArg (fun q => q.1.1) (h V w hw)
    · exact homSep hS _ _ fun V w hw => congrArg (fun q => q.1.2) (h V w hw)
  · intro U S hS q hq
    obtain ⟨y, hy⟩ := glue x.isSheaf hS (fun V w h => (q V w h).1.1) (fun V W w s h h' =>
      congrArg (fun q => q.1.1) (hq V W w s h h'))
    obtain ⟨t, ht⟩ := homGlue hS (fun V w h => (q V w h).1.2) (fun V W w s h h' =>
      congrArg (fun q => q.1.2) (hq V W w s h h'))
    refine ⟨⟨(y, t), homSep hS _ _ fun V w hw => ?_⟩, fun V w h => Subtype.ext
      (Prod.ext (hy V w h) (ht V w h))⟩
    have := x.π_map w.op y
    rw [hy V w hw, (q V w hw).2] at this
    rw [← Category.assoc, ht V w hw]; exact this.symm

/-- The action on the pullback of a torsor. -/
def pbAct (x : QuotObj J a) {T : C} (r : T ⟶ x.base) : GrpAction G (pbP x r) where
  act {U} g (q : {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}) :=
    ⟨(x.action.act g q.1.1, q.1.2), by rw [x.π_act]; exact q.2⟩
  one_act q := Subtype.ext (Prod.ext (x.action.one_act _) rfl)
  mul_act g h q := Subtype.ext (Prod.ext (x.action.mul_act _ _ _) rfl)
  map_act s g q := Subtype.ext (Prod.ext (x.action.map_act _ _ _) rfl)

/-- The pullback of a torsor along a map of bases. -/
def pb [J.Subcanonical] (x : QuotObj J a) {T : C} (r : T ⟶ x.base) : QuotObj J a where
  base := T
  P := pbP x r
  isSheaf := pbP_sheaf x r
  action := pbAct x r
  π {U} (q : {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}) := q.1.2
  π_map s q := rfl
  π_act g q := rfl
  simply_transitive {U} (q q' : {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}) h := by
    obtain ⟨g, hg, hu⟩ := x.simply_transitive q.1.1 q'.1.1 (by
      rw [q.2, q'.2]; exact congrArg (· ≫ r) h)
    exact ⟨g, Subtype.ext (Prod.ext hg h), fun g' hg' => hu g' (congrArg (fun q => q.1.1) hg')⟩
  locally_nonempty := by
    obtain ⟨S, hS, h⟩ := local_pt x r
    exact ⟨S, hS, fun V w hw => by
      obtain ⟨p, hp⟩ := h V w hw
      exact ⟨⟨(p, w), hp⟩, rfl⟩⟩
  f := { app := fun U => ↾fun (q : {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}) =>
           x.f.app U q.1.1
         naturality := fun U V s => ConcreteCategory.hom_ext _ _ fun q => (natt x.f s q.1.1).symm }
  f_act g q := x.f_act g q.1.1

/-- The projection from the pullback. -/
def pbMap [J.Subcanonical] (x : QuotObj J a) {T : C} (r : T ⟶ x.base) : pb x r ⟶ x :=
  mkHom (pb x r) x r
    (fun U (q : {q : x.P.obj U × (U.unop ⟶ T) // x.π q.1 = q.2 ≫ r}) => q.1.1) (fun _ _ _ _ => rfl) (fun _ q => q.2) (fun _ _ _ => rfl)
    (fun _ _ => rfl)

lemma univ_pt [J.Subcanonical] (x : QuotObj J a) {W : C} (p : x.P.obj (op W)) :
    ∃ (z : QuotObj J a) (c : z ⟶ x) (q : z.P.obj (op W)), (QuotHom.map c).app _ q = p ∧
      (∀ S : Sieve x.base, S (x.π p) → S (QuotHom.base c)) ∧
      ∀ (z' : QuotObj J a) (c' : z' ⟶ x) (q' : z'.P.obj (op W)), (QuotHom.map c').app _ q' = p →
        ∃ d : z ⟶ z', d ≫ c' = c ∧ (QuotHom.map d).app _ q = q' := by
  let q : (pb x (x.π p)).P.obj (op W) := ⟨(p, 𝟙 W), (Category.id_comp _).symm⟩
  have hq : (QuotHom.map (pbMap x (x.π p))).app _ q = p := rfl
  have hq' : (pb x (x.π p)).π q = 𝟙 W := rfl
  refine ⟨pb x (x.π p), pbMap x (x.π p), q, hq, fun S h => h, fun z c q' hp => ?_⟩
  have hb : x.π p = z.π q' ≫ QuotHom.base c := by rw [← hp, QuotHom.map_π]
  obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := lift c (pbMap x (x.π p)) (z.π q') hb
  refine ⟨d, hd2, ?_⟩
  apply (KL c (z.π q') p hb).unique ⟨?_, ?_⟩ ⟨rfl, hp⟩
  · rw [QuotHom.map_π, hd1, hq']; exact Category.id_comp _
  · exact (congrArg (fun m : pb x (x.π p) ⟶ x => (QuotHom.map m).app _ q) hd2).trans hq

lemma hom_glue [J.Subcanonical] (hX : Presieve.IsSheaf J X) (x y : QuotObj J a)
    (r : x.base ⟶ y.base) (S : Sieve x.base) (hS : S ∈ J x.base)
    (φ : (z : QuotObj J a) → (c : z ⟶ x) → S (QuotHom.base c) → (z ⟶ y))
    (h1 : ∀ z c h, QuotHom.base (φ z c h) = QuotHom.base c ≫ r)
    (h2 : ∀ z z' (d : z' ⟶ z) (c : z ⟶ x) h h', φ z' (d ≫ c) h' = d ≫ φ z c h) :
    ∃! ψ : x ⟶ y, QuotHom.base ψ = r ∧ ∀ z c h, c ≫ ψ = φ z c h := by
  have ex : ∀ (W : C) (p : x.P.obj (op W)) (_ : S (x.π p)), ∃ s : y.P.obj (op W),
      ∀ z c hc (q : z.P.obj (op W)), (QuotHom.map c).app _ q = p →
        (QuotHom.map (φ z c hc)).app _ q = s := by
    intro W p hp
    obtain ⟨z0, c0, q0, h0, hS0, hu⟩ := univ_pt x p
    refine ⟨(QuotHom.map (φ z0 c0 (hS0 S hp))).app _ q0, fun z c hc q hq => ?_⟩
    obtain ⟨d, rfl, hd2⟩ := hu z c q hq
    rw [h2 z z0 d c hc, comp_app, hd2]
  choose val hval using ex
  have hv : ∀ (W : C) (p : x.P.obj (op W)) (hp : S (x.π p)), ∃ z c hc, ∃ q : z.P.obj (op W),
      (QuotHom.map c).app _ q = p ∧ (QuotHom.map (φ z c hc)).app _ q = val W p hp := by
    intro W p hp
    obtain ⟨z0, c0, q0, h0, hS0, -⟩ := univ_pt x p
    exact ⟨z0, c0, hS0 S hp, q0, h0, hval _ _ _ _ _ _ _ h0⟩
  have vnat : ∀ (W W' : C) (w : W' ⟶ W) (p : x.P.obj (op W)) hp hp',
      y.P.map w.op (val W p hp) = val W' (x.P.map w.op p) hp' := by
    intro W W' w p hp hp'
    obtain ⟨z, c, hc, q, hq, he⟩ := hv W p hp
    rw [← he, natt]
    exact hval _ _ _ _ _ _ _ (by rw [← natt, hq])
  have vπ : ∀ (W : C) (p : x.P.obj (op W)) hp, y.π (val W p hp) = x.π p ≫ r := by
    intro W p hp
    obtain ⟨z, c, hc, q, hq, he⟩ := hv W p hp
    rw [← he, QuotHom.map_π, h1, ← hq, QuotHom.map_π, Category.assoc]
  have vact : ∀ (W : C) (g : G.obj (op W)) (p : x.P.obj (op W)) hp hp',
      val W (x.action.act g p) hp' = y.action.act g (val W p hp) := by
    intro W g p hp hp'
    obtain ⟨z, c, hc, q, hq, he⟩ := hv W p hp
    rw [← he, ← QuotHom.map_act]
    exact (hval _ _ _ _ _ _ _ (by rw [QuotHom.map_act, hq])).symm
  have vf : ∀ (W : C) (p : x.P.obj (op W)) hp, y.f.app _ (val W p hp) = x.f.app _ p := by
    intro W p hp
    obtain ⟨z, c, hc, q, hq, he⟩ := hv W p hp
    rw [← he, f_map, ← hq, f_map]
  have hmem : ∀ {U V : C} (p : x.P.obj (op U)) (v : V ⟶ U), (S.pullback (x.π p)) v →
      S (x.π (x.P.map v.op p)) := fun p v h => by rw [x.π_map]; exact h
  have key : ∀ (U : Cᵒᵖ) (p : x.P.obj U), ∃ s : y.P.obj U, ∀ (V : C) (v : V ⟶ U.unop) h,
      y.P.map v.op s = val V (x.P.map v.op p) h := by
    intro U p
    obtain ⟨s, hs⟩ := glue (U := U.unop) y.isSheaf (J.pullback_stable (x.π p) hS)
      (fun V v h => val V (x.P.map v.op p) (hmem (U := U.unop) p v h)) (by
      intro V W v w h h'
      rw [vnat _ _ _ _ _ (by rw [map_map (U := U.unop)]; exact hmem (U := U.unop) p _ h')]
      congr 1
      exact map_map (U := U.unop) v w p)
    exact ⟨s, fun V v h => hs V v (by rw [x.π_map] at h; exact h)⟩
  choose m hm using key
  refine ⟨mkHom x y r m ?_ ?_ ?_ ?_, ⟨rfl, ?_⟩, ?_⟩
  · intro U V w p
    refine sep (U := V.unop) y.isSheaf (J.pullback_stable (x.π (x.P.map w p)) hS) _ _ fun W v h => ?_
    have h' := hmem (U := V.unop) _ v h
    rw [hm _ _ _ _ h']
    have e : x.P.map v.op (x.P.map w p) = x.P.map (v ≫ w.unop).op p :=
      map_map (U := U.unop) w.unop v p
    have := hm U p W (v ≫ w.unop) (by rw [← e]; exact h')
    refine ((map_map (U := U.unop) w.unop v _).trans this).trans ?_
    congr 1
    exact e.symm
  · intro U p
    refine homSep (U := U.unop) (J.pullback_stable (x.π p) hS) _ _ fun W v h => ?_
    have := y.π_map v.op (m U p)
    rw [hm _ _ _ _ (hmem (U := U.unop) p v h), vπ, x.π_map] at this
    rw [← Category.assoc]
    exact this.symm
  · intro U g p
    refine sep (U := U.unop) y.isSheaf (J.pullback_stable (x.π p) hS) _ _ fun W v h => ?_
    have h' := hmem (U := U.unop) p v h
    have e := x.action.map_act v.op g p
    rw [hm _ _ _ _ (by rw [e, x.π_act]; exact h'), y.action.map_act, hm _ _ _ _ h', ← vact _ _ _ _
      (by rw [x.π_act]; exact h')]
    congr 1
  · intro U p
    refine sep (U := U.unop) hX (J.pullback_stable (x.π p) hS) _ _ fun W v h => ?_
    rw [natt, hm _ _ _ _ (hmem (U := U.unop) p v h), vf, natt]
  · intro z c h
    refine homExt (h1 z c h).symm fun U q => ?_
    have h' : S (x.π ((QuotHom.map c).app U q)) := by
      rw [QuotHom.map_π]; exact S.downward_closed h _
    have e : x.P.map (𝟙 U) ((QuotHom.map c).app U q) = (QuotHom.map c).app U q := by simp
    have := hm U ((QuotHom.map c).app U q) U.unop (𝟙 _) (by erw [e]; exact h')
    have e2 : y.P.map (𝟙 U) (m U ((QuotHom.map c).app U q)) = m U ((QuotHom.map c).app U q) := by
      simp
    refine (e2.symm.trans this).trans ?_
    exact (hval _ _ _ _ _ _ _ e.symm).symm
  · rintro ψ ⟨hψ1, hψ2⟩
    refine homExt hψ1 fun U p => ?_
    refine sep (U := U.unop) y.isSheaf (J.pullback_stable (x.π p) hS) _ _ fun W v h => ?_
    change _ = y.P.map v.op (m U p)
    have h' := hmem (U := U.unop) p v h
    rw [hm _ _ _ _ h', natt]
    obtain ⟨z, c, hc, q, hq, he⟩ := hv W _ h'
    rw [← he, ← hψ2, comp_app, hq]

end General
end Pf

namespace Pf
section Pre
universe w
variable {C : Type u} [Category.{v} C]

/-- A quotient stack object whose torsor lives in an arbitrary universe. -/
structure Pre (J : GrothendieckTopology C) {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v}
    (a : GrpAction G X) where
  base : C
  P : Cᵒᵖ ⥤ Type w
  psep : ∀ (U : C) (S : Sieve U), S ∈ J U → ∀ (y y' : P.obj (op U)),
      (∀ V (w : V ⟶ U), S w → P.map w.op y = P.map w.op y') → y = y'
  pglue : ∀ (U : C) (S : Sieve U), S ∈ J U → ∀ (x : ∀ V (w : V ⟶ U), S w → P.obj (op V)),
      (∀ V W (w : V ⟶ U) (r : W ⟶ V) h h', P.map r.op (x V w h) = x W (r ≫ w) h') →
      ∃ y : P.obj (op U), ∀ V w h, P.map w.op y = x V w h
  act : ∀ {U : Cᵒᵖ}, G.obj U → P.obj U → P.obj U
  one_act : ∀ {U : Cᵒᵖ} (x : P.obj U), act 1 x = x
  mul_act : ∀ {U : Cᵒᵖ} (g h : G.obj U) (x : P.obj U), act (g * h) x = act g (act h x)
  map_act : ∀ {U V : Cᵒᵖ} (r : U ⟶ V) (g : G.obj U) (x : P.obj U),
    P.map r (act g x) = act (G.map r g) (P.map r x)
  π : ∀ {U : Cᵒᵖ}, P.obj U → (U.unop ⟶ base)
  π_map : ∀ {U V : Cᵒᵖ} (r : U ⟶ V) (p : P.obj U), π (P.map r p) = r.unop ≫ π p
  π_act : ∀ {U : Cᵒᵖ} (g : G.obj U) (p : P.obj U), π (act g p) = π p
  simply_transitive : ∀ {U : Cᵒᵖ} (p q : P.obj U), π p = π q → ∃! g : G.obj U, act g p = q
  locally_nonempty : ∃ S ∈ J base, ∀ ⦃V : C⦄ (v : V ⟶ base), S v → ∃ p : P.obj (op V), π p = v
  f : ∀ {U : Cᵒᵖ}, P.obj U → X.obj U
  f_map : ∀ {U V : Cᵒᵖ} (r : U ⟶ V) (p : P.obj U), X.map r (f p) = f (P.map r p)
  f_act : ∀ {U : Cᵒᵖ} (g : G.obj U) (p : P.obj U), f (act g p) = a.act g (f p)

variable {J : GrothendieckTopology C} {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v}
  {a : GrpAction G X}

instance (x : Pre.{v, u, w} J a) (U : Cᵒᵖ) : Small.{v} (x.P.obj U) := by
  classical
  let F : x.P.obj U → (U.unop ⟶ x.base) × G.obj U := fun p =>
    (x.π p, (x.simply_transitive (Classical.choose (⟨p, rfl⟩ : ∃ q, x.π q = x.π p)) p
      (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, x.π q = x.π p))).choose)
  have hF : ∀ p, x.act (F p).2 (Classical.choose (⟨p, rfl⟩ : ∃ q, x.π q = x.π p)) = p := fun p =>
    (x.simply_transitive _ p (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, x.π q = x.π p))).choose_spec.1
  refine small_of_injective (f := F) fun p p' h => ?_
  have h1 : x.π p = x.π p' := congrArg Prod.fst h
  have h2 : (F p).2 = (F p').2 := congrArg Prod.snd h
  rw [← hF p, ← hF p', h2]
  congr 1
  simp only [h1]

/-- Replace the torsor by an isomorphic one in the right universe. -/
noncomputable def Pre.toObj (x : Pre.{v, u, w} J a) : QuotObj J a where
  base := x.base
  P := { obj := fun U => Shrink.{v} (x.P.obj U)
         map := fun r => ↾fun p => equivShrink _ (x.P.map r ((equivShrink _).symm p))
         map_id := fun U => ConcreteCategory.hom_ext _ _ fun p => by simp
         map_comp := fun r s => ConcreteCategory.hom_ext _ _ fun p => by simp }
  isSheaf := mkSheaf (fun U S hS y y' h => by
      apply (equivShrink _).symm.injective
      refine x.psep U S hS _ _ fun V w hw => ?_
      exact (equivShrink _).injective (h V w hw)) (fun U S hS y h => by
      obtain ⟨z, hz⟩ := x.pglue U S hS (fun V w hw => (equivShrink _).symm (y V w hw))
        (fun V W w r h1 h2 => by
          rw [← h V W w r h1 h2]
          exact ((equivShrink _).symm_apply_apply _).symm)
      refine ⟨equivShrink _ z, fun V w hw => ?_⟩
      change equivShrink _ (x.P.map w.op ((equivShrink _).symm (equivShrink _ z))) = _
      rw [Equiv.symm_apply_apply, hz, Equiv.apply_symm_apply])
  action := { act := fun g p => equivShrink _ (x.act g ((equivShrink _).symm p))
              one_act := fun p => by rw [x.one_act, Equiv.apply_symm_apply]
              mul_act := fun g h p => by rw [Equiv.symm_apply_apply, x.mul_act]
              map_act := fun r g p => by
                change equivShrink _ (x.P.map r ((equivShrink _).symm (equivShrink _ _))) =
                  equivShrink _ (x.act _ ((equivShrink _).symm (equivShrink _ _)))
                rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, x.map_act] }
  π p := x.π ((equivShrink _).symm p)
  π_map r p := by
    change x.π ((equivShrink _).symm (equivShrink _ _)) = _
    rw [Equiv.symm_apply_apply, x.π_map]
  π_act g p := by rw [Equiv.symm_apply_apply, x.π_act]
  simply_transitive p q h := by
    obtain ⟨g, hg, hu⟩ := x.simply_transitive _ _ h
    exact ⟨g, by dsimp only; rw [hg, Equiv.apply_symm_apply], fun g' hg' => hu g' (by
      rw [← hg']; exact ((equivShrink _).symm_apply_apply _).symm)⟩
  locally_nonempty := by
    obtain ⟨S, hS, h⟩ := x.locally_nonempty
    exact ⟨S, hS, fun V v hv => by
      obtain ⟨p, hp⟩ := h v hv
      exact ⟨equivShrink _ p, by rw [Equiv.symm_apply_apply, hp]⟩⟩
  f := { app := fun U => ↾fun p => x.f ((equivShrink _).symm p)
         naturality := fun U V r => ConcreteCategory.hom_ext _ _ fun p => by
           change x.f ((equivShrink _).symm (equivShrink _ _)) = X.map r (x.f _)
           rw [Equiv.symm_apply_apply, x.f_map] }
  f_act g p := by
    change x.f ((equivShrink _).symm (equivShrink _ _)) = _
    rw [Equiv.symm_apply_apply, x.f_act]; rfl

/-- Maps into the shrunk object. -/
noncomputable def Pre.mkTo (x : Pre.{v, u, w} J a) (z : QuotObj J a) (b : z.base ⟶ x.base)
    (m : ∀ U, z.P.obj U → x.P.obj U)
    (h1 : ∀ U V (r : U ⟶ V) p, x.P.map r (m U p) = m V (z.P.map r p))
    (h2 : ∀ U p, x.π (m U p) = z.π p ≫ b)
    (h3 : ∀ U g p, m U (z.action.act g p) = x.act g (m U p))
    (h4 : ∀ U p, x.f (m U p) = z.f.app U p) : z ⟶ x.toObj :=
  mkHom z x.toObj b (fun U p => equivShrink _ (m U p))
    (fun U V r p => by
      change equivShrink _ (x.P.map r ((equivShrink _).symm (equivShrink _ _))) = _
      rw [Equiv.symm_apply_apply, h1])
    (fun U p => by
      change x.π ((equivShrink _).symm (equivShrink _ _)) = _
      rw [Equiv.symm_apply_apply, h2]; rfl)
    (fun U g p => by
      change _ = equivShrink _ (x.act g ((equivShrink _).symm (equivShrink _ _)))
      rw [Equiv.symm_apply_apply, h3])
    (fun U p => by
      change x.f ((equivShrink _).symm (equivShrink _ _)) = _
      rw [Equiv.symm_apply_apply, h4])

end Pre

section Glue
universe w₁ w₂
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v} {a : GrpAction G X}

/-- A descent datum, over an abstract index category. -/
structure DD (J : GrothendieckTopology C) (a : GrpAction G X) (T : C) where
  S : Sieve T
  hS : S ∈ J T
  I : Type w₁
  [cat : Category.{w₂} I]
  F : I ⥤ QuotObj J a
  L : I ⥤ C
  str : ∀ s, L.obj s ⟶ T
  str_nat : ∀ s s' (m : s ⟶ s'), L.map m ≫ str s' = str s
  str_mem : ∀ s, S (str s)
  H : ∀ (V : C) (t : V ⟶ T), S t → ∃ (s0 : I) (j : V ⟶ L.obj s0), j ≫ str s0 = t ∧
    ∀ s' (w : V ⟶ L.obj s'), w ≫ str s' = t → ∃ m : s0 ⟶ s', j ≫ L.map m = w ∧ ∀ m', j ≫ L.map m' = w → m' = m
  E : ∀ s, (F.obj s).base ⟶ L.obj s
  E' : ∀ s, L.obj s ⟶ (F.obj s).base
  EE' : ∀ s, E s ≫ E' s = 𝟙 _
  E'E : ∀ s, E' s ≫ E s = 𝟙 _
  E_nat : ∀ s s' (m : s ⟶ s'), QuotHom.base (F.map m) ≫ E s' = E s ≫ L.map m

instance {T : C} (D : DD.{v, u, w₁, w₂} J a T) : Category.{w₂} D.I := D.cat

variable {T : C} (D : DD.{v, u, w₁, w₂} J a T)

/-- The points of the glued torsor: a map `t` to `T` and a compatible family of points of the
given torsors. -/
structure GPt (U : C) where
  t : U ⟶ T
  q : ∀ (V : C) (v : V ⟶ U) (s : D.I) (w : V ⟶ D.L.obj s), v ≫ t = w ≫ D.str s →
    (D.F.obj s).P.obj (op V)
  nV : ∀ V V' (r : V' ⟶ V) v s w h h',
    (D.F.obj s).P.map r.op (q V v s w h) = q V' (r ≫ v) s (r ≫ w) h'
  nS : ∀ V v s s' (m : s ⟶ s') w h h',
    (QuotHom.map (D.F.map m)).app _ (q V v s w h) = q V v s' (w ≫ D.L.map m) h'
  pi : ∀ V v s w h, (D.F.obj s).π (q V v s w h) = w ≫ D.E' s

variable {D}

lemma gext {U : C} (p p' : GPt D U) (ht : p.t = p'.t)
    (hq : ∀ V v s w h h', p.q V v s w h = p'.q V v s w h') : p = p' := by
  obtain ⟨t, q, _, _, _⟩ := p
  obtain ⟨t', q', _, _, _⟩ := p'
  dsimp only at ht hq
  subst ht
  have : q = q' := by
    funext V v s w h
    exact hq V v s w h h
  subst this
  rfl

lemma qcongr {U : C} (p : GPt D U) {V : C} {v v' : V ⟶ U} {s : D.I} {w w' : V ⟶ D.L.obj s}
    (hv : v = v') (hw : w = w') (h h') : p.q V v s w h = p.q V v' s w' h' := by
  subst hv; subst hw; rfl

/-- Restriction of points of the glued torsor. -/
def res {U U' : C} (r : U' ⟶ U) (p : GPt D U) : GPt D U' where
  t := r ≫ p.t
  q V v s w h := p.q V (v ≫ r) s w (by rw [Category.assoc]; exact h)
  nV V V' r' v s w h h' := by
    rw [p.nV V V' r' (v ≫ r) s w _ (by simpa only [Category.assoc] using h')]
    exact qcongr p (Category.assoc _ _ _).symm rfl _ _
  nS V v s s' m w h h' := p.nS _ _ _ _ _ _ _ _
  pi V v s w h := p.pi _ _ _ _ _

lemma eq_of_one [J.Subcanonical] {U : C} (p p' : GPt D U) (ht : p.t = p'.t) (s : D.I)
    (w : U ⟶ D.L.obj s) (h h') (hq : p.q U (𝟙 U) s w h = p'.q U (𝟙 U) s w h') : p = p' := by
  refine gext p p' ht fun V v s' w' h1 h1' => ?_
  obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) (by
    rw [h1]; exact D.S.downward_closed (D.str_mem s') w')
  obtain ⟨m, rfl, -⟩ := hu s' w' h1.symm
  have ht0 : p.t = w ≫ D.str s := by simpa using h
  obtain ⟨m0, hm0, -⟩ := hu s (v ≫ w) (by rw [ht0, Category.assoc])
  have e0 : v ≫ p'.t = j ≫ D.str s0 := by rw [hj, ht]
  rw [← p.nS V v s0 s' m j hj.symm, ← p'.nS V v s0 s' m j e0]
  congr 1
  have e1 : v ≫ p.t = (j ≫ D.L.map m0) ≫ D.str s := by rw [hm0, ht0, Category.assoc]
  have e1' : v ≫ p'.t = (j ≫ D.L.map m0) ≫ D.str s := by rw [← ht, e1]
  refine (KL (D.F.map m0) (j ≫ D.E' s0) (p.q V v s (j ≫ D.L.map m0) e1) ?_).unique
    ⟨p.pi _ _ _ _ _, p.nS _ _ _ _ _ _ _ _⟩ ⟨p'.pi _ _ _ _ _, ?_⟩
  · rw [p.pi]
    have := D.E_nat _ _ m0
    have h3 : D.L.map m0 ≫ D.E' s = D.E' s0 ≫ QuotHom.base (D.F.map m0) := by
      calc D.L.map m0 ≫ D.E' s = (D.E' s0 ≫ D.E s0) ≫ D.L.map m0 ≫ D.E' s := by
            rw [D.E'E, Category.id_comp]
        _ = D.E' s0 ≫ (D.E s0 ≫ D.L.map m0) ≫ D.E' s := by simp
        _ = _ := by rw [← this]; simp [D.EE']
    rw [Category.assoc, h3, Category.assoc]
  · rw [p'.nS V v s0 s m0 j e0 e1']
    have h4 : v ≫ p.t = (v ≫ w) ≫ D.str s := by rw [ht0, Category.assoc]
    have h4' : v ≫ p'.t = (v ≫ w) ≫ D.str s := by rw [← ht, h4]
    rw [qcongr p (Category.comp_id v).symm hm0 e1 (by simpa using h4),
      qcongr p' (Category.comp_id v).symm hm0 e1' (by simpa using h4'),
      ← p.nV U V v (𝟙 U) s w h, ← p'.nV U V v (𝟙 U) s w h', hq]

lemma gsep [J.Subcanonical] {U : C} {R : Sieve U} (hR : R ∈ J U) (p p' : GPt D U)
    (h : ∀ V (w : V ⟶ U), R w → res w p = res w p') : p = p' := by
  have ht : p.t = p'.t := homSep hR _ _ fun V w hw => congrArg GPt.t (h V w hw)
  refine gext p p' ht fun V v s w h1 h1' => ?_
  refine sep (D.F.obj s).isSheaf (J.pullback_stable v hR) _ _ fun W r hr => ?_
  rw [p.nV V W r v s w h1 (by rw [Category.assoc, h1, Category.assoc]),
    p'.nV V W r v s w h1' (by rw [Category.assoc, h1', Category.assoc])]
  have key : ∀ (x y : GPt D W), x = y → ∀ v s w h h', x.q W v s w h = y.q W v s w h' := by
    rintro x _ rfl _ _ _ _ _; rfl
  have := key _ _ (h W (r ≫ v) hr) (𝟙 W) s (r ≫ w)
    (by change 𝟙 W ≫ (r ≫ v) ≫ p.t = _; rw [Category.id_comp, Category.assoc, h1, Category.assoc])
    (by change 𝟙 W ≫ (r ≫ v) ≫ p'.t = _; rw [Category.id_comp, Category.assoc, h1', Category.assoc])
  refine ((qcongr p (Category.id_comp _).symm rfl _ _).trans this).trans ?_
  exact qcongr p' (Category.id_comp _) rfl _ _

lemma gglue [J.Subcanonical] {U : C} {R : Sieve U} (hR : R ∈ J U)
    (x : ∀ V (w : V ⟶ U), R w → GPt D V)
    (hx : ∀ V W (w : V ⟶ U) (r : W ⟶ V) h h', res r (x V w h) = x W (r ≫ w) h') :
    ∃ y : GPt D U, ∀ V w h, res w y = x V w h := by
  obtain ⟨t, ht⟩ := homGlue hR (fun V w h => (x V w h).t) (fun V W w r h h' =>
    congrArg GPt.t (hx V W w r h h'))
  have key : ∀ {W : C} (x y : GPt D W), x = y → ∀ v v' s w w' h h', v = v' → w = w' →
      x.q W v s w h = y.q W v' s w' h' := by
    rintro W x _ rfl _ _ _ _ _ _ _ rfl rfl; rfl
  have xcongr : ∀ {W : C} (w w' : W ⟶ U) h h', w = w' → x W w h = x W w' h' := by
    rintro W w _ h h' rfl; rfl
  have ex : ∀ (V : C) (v : V ⟶ U) (s : D.I) (w : V ⟶ D.L.obj s) (_ : v ≫ t = w ≫ D.str s),
      ∃ z : (D.F.obj s).P.obj (op V), ∀ W (r : W ⟶ V) (hr : R (r ≫ v)) h',
        (D.F.obj s).P.map r.op z = (x W (r ≫ v) hr).q W (𝟙 W) s (r ≫ w) h' := by
    intro V v s w h
    have h0 : ∀ W (r : W ⟶ V) (hr : R (r ≫ v)),
        𝟙 W ≫ (x W (r ≫ v) hr).t = (r ≫ w) ≫ D.str s := by
      intro W r hr
      rw [Category.id_comp, ← ht W _ hr, Category.assoc, h, Category.assoc]
    obtain ⟨z, hz⟩ := glue (D.F.obj s).isSheaf (J.pullback_stable v hR)
      (fun W r hr => (x W (r ≫ v) hr).q W (𝟙 W) s (r ≫ w) (h0 W r hr)) (by
        intro W W' r r' hr hr'
        have h5 : r' ≫ (x W (r ≫ v) hr).t = (r' ≫ r ≫ w) ≫ D.str s := by
          have := h0 W r hr
          rw [Category.id_comp] at this
          rw [this]; simp
        rw [(x W (r ≫ v) hr).nV W W' r' (𝟙 W) s (r ≫ w) _ (by rw [Category.comp_id]; exact h5)]
        have h6 : R (r' ≫ r ≫ v) := R.downward_closed hr r'
        have h7 : x W' ((r' ≫ r) ≫ v) hr' = res r' (x W (r ≫ v) hr) := by
          rw [hx W W' (r ≫ v) r' hr h6]
          exact xcongr _ _ _ _ (Category.assoc _ _ _)
        refine Eq.trans ?_ (key _ _ h7.symm (𝟙 W') (𝟙 W') s (r' ≫ r ≫ w) _ ?_ _ rfl
          (Category.assoc _ _ _).symm)
        · exact qcongr _ (by simp) rfl _ _
        · change 𝟙 W' ≫ r' ≫ _ = _
          rw [Category.id_comp]; exact h5)
    exact ⟨z, fun W r hr h' => hz W r hr⟩
  choose q hq using ex
  have h0 : ∀ V (v : V ⟶ U) s (w : V ⟶ D.L.obj s) (_ : v ≫ t = w ≫ D.str s) W (r : W ⟶ V)
      (hr : R (r ≫ v)), 𝟙 W ≫ (x W (r ≫ v) hr).t = (r ≫ w) ≫ D.str s := by
    intro V v s w h W r hr
    rw [Category.id_comp, ← ht W _ hr, Category.assoc, h, Category.assoc]
  refine ⟨⟨t, q, ?_, ?_, ?_⟩, ?_⟩
  · intro V V' r v s w h h'
    refine sep (D.F.obj s).isSheaf (J.pullback_stable (r ≫ v) hR) _ _ fun W r' hr' => ?_
    have hr2 : R ((r' ≫ r) ≫ v) := by rw [Category.assoc]; exact hr'
    rw [map_map, hq V v s w h W (r' ≫ r) hr2 (h0 _ _ _ _ h _ _ _),
      hq V' (r ≫ v) s (r ≫ w) h' W r' hr' (h0 _ _ _ _ h' _ _ _)]
    exact key _ _ (xcongr _ _ _ _ (Category.assoc _ _ _)) _ _ _ _ _ _ _ rfl (Category.assoc _ _ _)
  · intro V v s s' m w h h'
    refine sep (D.F.obj s').isSheaf (J.pullback_stable v hR) _ _ fun W r hr => ?_
    rw [natt, hq V v s w h W r hr (h0 _ _ _ _ h _ _ _),
      hq V v s' _ h' W r hr (h0 _ _ _ _ h' _ _ _),
      GPt.nS _ _ _ _ _ m _ _ (by
        rw [Category.assoc, D.str_nat]; exact h0 _ _ _ _ h _ _ _)]
    exact qcongr _ rfl (Category.assoc _ _ _) _ _
  · intro V v s w h
    refine homSep (J.pullback_stable v hR) _ _ fun W r hr => ?_
    have := (D.F.obj s).π_map r.op (q V v s w h)
    rw [hq V v s w h W r hr (h0 _ _ _ _ h _ _ _), GPt.pi, Category.assoc] at this
    exact this.symm
  · intro V w hw
    refine gext _ _ (ht V w hw) fun V' v s w' h h' => ?_
    have hv : R (v ≫ w) := R.downward_closed hw v
    have h1 : (v ≫ w) ≫ t = w' ≫ D.str s := by rw [Category.assoc]; exact h
    have e1 := hq V' (v ≫ w) s w' h1 V' (𝟙 V') (by rw [Category.id_comp]; exact hv)
      (h0 _ _ _ _ h1 _ _ _)
    have e0 : ∀ z, (D.F.obj s).P.map (𝟙 V').op z = z := fun z => by simp
    refine Eq.trans ((e0 _).symm.trans e1) ?_
    have h7 : x V' (𝟙 V' ≫ v ≫ w) (by rw [Category.id_comp]; exact hv) = res v (x V w hw) := by
      rw [hx V V' w v hw hv]
      exact xcongr _ _ _ _ (Category.id_comp _)
    refine (key _ _ h7 (𝟙 V') (𝟙 V') s (𝟙 V' ≫ w') w' _ ?_ rfl (Category.id_comp _)).trans ?_
    · change 𝟙 V' ≫ v ≫ _ = _
      rw [Category.id_comp]; exact h'
    · exact qcongr _ (Category.id_comp _) rfl _ _

end Glue
end Pf

namespace Pf
section Glue2
universe w₁ w₂
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v} {a : GrpAction G X}
  {T : C} {D : DD.{v, u, w₁, w₂} J a T}

lemma Gmm {U V W : C} (w : V ⟶ U) (r : W ⟶ V) (g : G.obj (op U)) :
    G.map r.op (G.map w.op g) = G.map (r ≫ w).op g := by simp

/-- The action of `G` on the glued torsor. -/
def gact {U : C} (g : G.obj (op U)) (p : GPt D U) : GPt D U where
  t := p.t
  q V v s w h := (D.F.obj s).action.act (G.map v.op g) (p.q V v s w h)
  nV V V' r v s w h h' := by rw [(D.F.obj s).action.map_act, p.nV V V' r v s w h h', Gmm]
  nS V v s s' m w h h' := by rw [QuotHom.map_act, p.nS V v s s' m w h h']
  pi V v s w h := by rw [(D.F.obj s).π_act, p.pi]

lemma loc_g {U : C} (p p' : GPt D U) (ht : p.t = p'.t) {V : C} (v : V ⟶ U) (hv : D.S (v ≫ p.t)) :
    ∃ g : G.obj (op V), ∀ s w h h',
      (D.F.obj s).action.act g (p.q V v s w h) = p'.q V v s w h' := by
  obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) hv
  obtain ⟨g, hg, -⟩ := (D.F.obj s0).simply_transitive (p.q V v s0 j hj.symm)
    (p'.q V v s0 j (by rw [← ht]; exact hj.symm)) (by rw [p.pi, p'.pi])
  refine ⟨g, fun s w h h' => ?_⟩
  obtain ⟨m, rfl, -⟩ := hu s w h.symm
  rw [← p.nS V v s0 s m j hj.symm, ← p'.nS V v s0 s m j (by rw [← ht]; exact hj.symm),
    ← QuotHom.map_act, hg]

lemma loc_g_uniq {U : C} (p : GPt D U) {V : C} (v : V ⟶ U) (hv : D.S (v ≫ p.t))
    (g g' : G.obj (op V)) (h : ∀ s w h, (D.F.obj s).action.act g (p.q V v s w h) =
      (D.F.obj s).action.act g' (p.q V v s w h)) : g = g' := by
  obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) hv
  exact uniq_act _ (h s0 j hj.symm)

lemma g_trans [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat)) {U : C}
    (p p' : GPt D U) (ht : p.t = p'.t) : ∃! g : G.obj (op U), gact g p = p' := by
  have hS := J.pullback_stable p.t D.hS
  have key : ∀ V (v : V ⟶ U), (D.S.pullback p.t) v → ∃ g : G.obj (op V), ∀ s w h h',
      (D.F.obj s).action.act g (p.q V v s w h) = p'.q V v s w h' := fun V v hv =>
    loc_g p p' ht v hv
  choose g hg using key
  obtain ⟨g0, hg0⟩ := glue hG hS (fun V v hv => g V v hv) (by
    intro V W v r h h'
    change G.map r.op (g V v h) = g W (r ≫ v) h'
    obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) h
    have e1 : (r ≫ v) ≫ p.t = (r ≫ j) ≫ D.str s0 := by rw [Category.assoc, Category.assoc, hj]
    have e2 : (r ≫ v) ≫ p'.t = (r ≫ j) ≫ D.str s0 := by rw [← ht, e1]
    have e3 : v ≫ p'.t = j ≫ D.str s0 := by rw [← ht, hj]
    refine uniq_act (D.F.obj s0) (p := p.q W (r ≫ v) s0 (r ≫ j) e1) ?_
    rw [hg W (r ≫ v) h' s0 (r ≫ j) e1 e2, ← p.nV V W r v s0 j hj.symm e1,
      ← (D.F.obj s0).action.map_act, hg V v h s0 j hj.symm e3, p'.nV V W r v s0 j e3 e2])
  have hg1 : ∀ V (v : V ⟶ U) hv, G.map v.op g0 = g V v hv := hg0
  refine ⟨g0, gext _ _ ht fun V v s w h h' => ?_, fun g' hg' => ?_⟩
  · have hv : D.S (v ≫ p.t) := by
      change v ≫ p.t = _ at h
      rw [h]; exact D.S.downward_closed (D.str_mem s) w
    change (D.F.obj s).action.act (G.map v.op g0) (p.q V v s w h) = _
    rw [hg1 V v hv, hg V v hv s w h h']
  · refine sep hG hS _ _ fun V v hv => ?_
    change G.map v.op g' = G.map v.op g0
    rw [hg1 V v hv]
    refine loc_g_uniq p v hv _ _ fun s w h => ?_
    have h' : v ≫ p'.t = w ≫ D.str s := by rw [← ht]; exact h
    rw [hg V v hv s w h h']
    have : ∀ (x y : GPt D U), x = y → ∀ h h', x.q V v s w h = y.q V v s w h' := by
      rintro x _ rfl _ _; rfl
    exact this _ _ hg' h h'

lemma gf_ex (hX : Presieve.IsSheaf J X) {U : C} (p : GPt D U) :
    ∃ z : X.obj (op U), ∀ V v s w h, X.map v.op z = (D.F.obj s).f.app _ (p.q V v s w h) := by
  have hS := J.pullback_stable p.t D.hS
  have key : ∀ V (v : V ⟶ U), (D.S.pullback p.t) v → ∃ z : X.obj (op V), ∀ s w h,
      (D.F.obj s).f.app _ (p.q V v s w h) = z := by
    intro V v hv
    obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) hv
    refine ⟨(D.F.obj s0).f.app _ (p.q V v s0 j hj.symm), fun s w h => ?_⟩
    obtain ⟨m, rfl, -⟩ := hu s w h.symm
    rw [← p.nS V v s0 s m j hj.symm, f_map]
  choose z hz using key
  obtain ⟨z0, hz0⟩ := glue hX hS z (by
    intro V W v r h h'
    obtain ⟨s0, j, hj, hu⟩ := D.H V (v ≫ p.t) h
    have e1 : (r ≫ v) ≫ p.t = (r ≫ j) ≫ D.str s0 := by rw [Category.assoc, Category.assoc, hj]
    rw [← hz V v h s0 j hj.symm, ← hz W (r ≫ v) h' s0 (r ≫ j) e1, natt, p.nV V W r v s0 j _ e1])
  refine ⟨z0, fun V v s w h => ?_⟩
  have hv : D.S (v ≫ p.t) := by
    rw [h]; exact D.S.downward_closed (D.str_mem s) w
  rw [hz0 V v hv, hz V v hv]

lemma qone {U V : C} (p : GPt D U) (v : V ⟶ U) {s : D.I} (w : U ⟶ D.L.obj s) (h h') :
    (D.F.obj s).P.map v.op (p.q U (𝟙 U) s w h) = p.q V v s (v ≫ w) h' := by
  rw [p.nV U V v (𝟙 U) s w h (by rw [Category.comp_id]; exact h')]
  exact qcongr p (Category.comp_id _) rfl _ _

lemma beta [J.Subcanonical] (s : D.I) {W : C} (p : (D.F.obj s).P.obj (op W)) :
    ∃ b : GPt D W, b.t = (D.F.obj s).π p ≫ D.E s ≫ D.str s ∧
      ∀ h, b.q W (𝟙 W) s ((D.F.obj s).π p ≫ D.E s) h = p := by
  let t : W ⟶ T := (D.F.obj s).π p ≫ D.E s ≫ D.str s
  have hS : ∀ V (v : V ⟶ W), D.S (v ≫ t) := fun V v =>
    D.S.downward_closed (D.S.downward_closed (D.S.downward_closed (D.str_mem s) _) _) _
  choose s0 j hj hu using fun V (v : V ⟶ W) => D.H V (v ≫ t) (hS V v)
  choose m hm hmu using hu
  have h0 : ∀ V (v : V ⟶ W), (v ≫ (D.F.obj s).π p ≫ D.E s) ≫ D.str s = v ≫ t := by
    intro V v; simp [t]
  have hE' : ∀ s s' (n : s ⟶ s'), D.L.map n ≫ D.E' s' = D.E' s ≫ QuotHom.base (D.F.map n) := by
    intro s s' n
    have := D.E_nat _ _ n
    calc D.L.map n ≫ D.E' s' = (D.E' s ≫ D.E s) ≫ D.L.map n ≫ D.E' s' := by
          rw [D.E'E, Category.id_comp]
      _ = D.E' s ≫ (D.E s ≫ D.L.map n) ≫ D.E' s' := by simp
      _ = _ := by rw [← this]; simp [D.EE']
  have hk : ∀ V (v : V ⟶ W), ∃! q : (D.F.obj (s0 V v)).P.obj (op V),
      (D.F.obj (s0 V v)).π q = j V v ≫ D.E' _ ∧
      (QuotHom.map (D.F.map (m V v s _ (h0 V v)))).app _ q = (D.F.obj s).P.map v.op p := by
    intro V v
    refine KL _ _ _ ?_
    rw [(D.F.obj s).π_map, Category.assoc, ← hE', ← Category.assoc, hm]
    simp [D.EE']
  choose q0 hq0 hq0u using hk
  let b : GPt D W :=
    { t := t
      q := fun V v s' w h => (QuotHom.map (D.F.map (m V v s' w h.symm))).app _ (q0 V v)
      nV := by
        intro V V' r v s' w h h'
        rw [natt]
        have e1 : (r ≫ j V v) ≫ D.str (s0 V v) = (r ≫ v) ≫ t := by
          rw [Category.assoc, hj, Category.assoc]
        have e2 : (QuotHom.map (D.F.map (m V' (r ≫ v) (s0 V v) (r ≫ j V v) e1))).app _
            (q0 V' (r ≫ v)) = (D.F.obj (s0 V v)).P.map r.op (q0 V v) := by
          have hh : (D.F.obj s).π ((D.F.obj s).P.map r.op ((D.F.obj s).P.map v.op p)) =
              (r ≫ j V v ≫ D.E' _) ≫ QuotHom.base (D.F.map (m V v s _ (h0 V v))) := by
            rw [← (hq0 V v).2, natt, QuotHom.map_π, (D.F.obj _).π_map, (hq0 V v).1]; rfl
          refine (KL (D.F.map (m V v s _ (h0 V v))) (r ≫ j V v ≫ D.E' _)
            ((D.F.obj s).P.map r.op ((D.F.obj s).P.map v.op p)) hh).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
          · rw [QuotHom.map_π, (hq0 V' (r ≫ v)).1, Category.assoc, ← hE', ← Category.assoc, hm,
              Category.assoc]
          · rw [← comp_app, ← D.F.map_comp]
            have e3 : m V' (r ≫ v) (s0 V v) (r ≫ j V v) e1 ≫ m V v s _ (h0 V v) =
                m V' (r ≫ v) s _ (h0 V' (r ≫ v)) := by
              apply hmu
              rw [D.L.map_comp, ← Category.assoc, hm, Category.assoc, hm]; simp
            rw [e3, (hq0 V' (r ≫ v)).2, map_map]
          · rw [(D.F.obj _).π_map, (hq0 V v).1]; rfl
          · rw [← natt, (hq0 V v).2]
        rw [← e2, ← comp_app, ← D.F.map_comp]
        have e4 : m V' (r ≫ v) (s0 V v) (r ≫ j V v) e1 ≫ m V v s' w h.symm =
            m V' (r ≫ v) s' (r ≫ w) h'.symm := by
          apply hmu
          rw [D.L.map_comp, ← Category.assoc, hm, Category.assoc, hm]
        rw [e4]
      nS := by
        intro V v s' s'' n w h h'
        rw [← comp_app, ← D.F.map_comp]
        have e4 : m V v s' w h.symm ≫ n = m V v s'' (w ≫ D.L.map n) h'.symm := by
          apply hmu
          rw [D.L.map_comp, ← Category.assoc, hm]
        rw [e4]
      pi := by
        intro V v s' w h
        rw [QuotHom.map_π, (hq0 V v).1, Category.assoc, ← hE', ← Category.assoc, hm] }
  refine ⟨b, rfl, fun h => ?_⟩
  have e5 : ∀ h', m W (𝟙 W) s ((D.F.obj s).π p ≫ D.E s) h' =
      m W (𝟙 W) s _ (h0 W (𝟙 W)) := by
    intro h'
    apply hmu
    rw [hm]; simp
  change (QuotHom.map (D.F.map (m W (𝟙 W) s _ _))).app _ (q0 W (𝟙 W)) = p
  rw [e5, (hq0 W (𝟙 W)).2]
  simp

/-- The glued torsor as a presheaf in a large universe. -/
def GP (D : DD.{v, u, w₁, w₂} J a T) : Cᵒᵖ ⥤ Type (max u v w₁) where
  obj U := GPt D U.unop
  map r := ↾(res r.unop)
  map_id U := by
    refine ConcreteCategory.hom_ext (C := Type (max u v w₁)) _ _ fun p => ?_
    change res (𝟙 U.unop) p = p
    exact gext _ _ (Category.id_comp _) fun V v s w h h' => qcongr p (Category.comp_id _) rfl _ _
  map_comp {U U' U''} r r' := by
    refine ConcreteCategory.hom_ext (C := Type (max u v w₁)) _ _ fun p => ?_
    change res (r'.unop ≫ r.unop) p = res r'.unop (res r.unop p)
    exact gext _ _ (Category.assoc _ _ _) fun V v s w h h' =>
      qcongr p (Category.assoc _ _ _).symm rfl _ _

/-- The glued object, in a large universe. -/
noncomputable def glued [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat))
    (hX : Presieve.IsSheaf J X) (D : DD.{v, u, w₁, w₂} J a T) : Pre.{v, u} J a where
  base := T
  P := GP D
  psep U S hS y y' h := gsep hS y y' h
  pglue U S hS x h := gglue hS x h
  act {U} g p := gact (U := U.unop) g p
  one_act {U} p := gext _ _ rfl fun V v s w h h' => by
    change (D.F.obj s).action.act (G.map v.op 1) _ = _
    rw [map_one, (D.F.obj s).action.one_act]
  mul_act {U} g g' p := gext _ _ rfl fun V v s w h h' => by
    change (D.F.obj s).action.act (G.map v.op (g * g')) _ = _
    rw [map_mul, (D.F.obj s).action.mul_act]; rfl
  map_act {U V} r g p := gext _ _ rfl fun V' v s w h h' => by
    change (D.F.obj s).action.act (G.map (v ≫ r.unop).op g) _ = 
      (D.F.obj s).action.act (G.map v.op (G.map r g)) _
    rw [← Gmm (U := U.unop) r.unop v g]; rfl
  π p := p.t
  π_map r p := rfl
  π_act g p := rfl
  simply_transitive {U} p q h := g_trans hG p q h
  locally_nonempty := by
    let S' : Sieve T :=
      { arrows := fun V v => ∃ p : GPt D V, p.t = v
        downward_closed := by
          rintro V W v ⟨p, rfl⟩ r
          exact ⟨res r p, rfl⟩ }
    refine ⟨S', J.transitive D.hS S' fun V f hf => ?_, fun V v hv => hv⟩
    obtain ⟨s0, j, hj, -⟩ := D.H V f hf
    obtain ⟨S'', hS'', h⟩ := local_pt (D.F.obj s0) (j ≫ D.E' s0)
    refine J.superset_covering (fun W w hw => ?_) hS''
    obtain ⟨p, hp⟩ := h W w hw
    obtain ⟨b, hb, -⟩ := beta s0 p
    refine ⟨b, ?_⟩
    rw [hb, hp, ← hj]
    have := D.E'E s0
    simp only [Category.assoc]
    rw [reassoc_of% this]
  f {U} p := (gf_ex hX p).choose
  f_map {U V} r p := by
    refine sep (U := V.unop) hX (J.pullback_stable (r.unop ≫ p.t) D.hS) _ _ fun W v hv => ?_
    obtain ⟨s0, j, hj, hu⟩ := D.H W (v ≫ r.unop ≫ p.t) hv
    have e2 : (v ≫ r.unop) ≫ p.t = j ≫ D.str s0 := by rw [Category.assoc, hj]
    have h1 := (gf_ex hX p).choose_spec W (v ≫ r.unop) s0 j e2
    have h2 := (gf_ex hX (res r.unop p)).choose_spec W v s0 j hj.symm
    exact ((map_map (U := U.unop) r.unop v _).trans h1).trans h2.symm
  f_act {U} g p := by
    refine sep (U := U.unop) hX (J.pullback_stable p.t D.hS) _ _ fun W v hv => ?_
    obtain ⟨s0, j, hj, hu⟩ := D.H W (v ≫ p.t) hv
    have h1 := (gf_ex hX p).choose_spec W v s0 j hj.symm
    have h2 := (gf_ex hX (gact (U := U.unop) g p)).choose_spec W v s0 j hj.symm
    refine h2.trans (((D.F.obj s0).f_act _ _).trans ?_)
    rw [a.map_act]
    exact congrArg _ h1.symm

lemma obj_glue [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat))
    (hX : Presieve.IsSheaf J X) (D : DD.{v, u, w₁, w₂} J a T) :
    ∃ (x : QuotObj J a) (ε : x.base ≅ T) (α : ∀ s, D.F.obj s ⟶ x),
      (∀ s s' (m : s ⟶ s'), D.F.map m ≫ α s' = α s) ∧
      ∀ s, QuotHom.base (α s) ≫ ε.hom = D.E s ≫ D.str s := by
  choose β hβ1 hβ2 using fun (s : D.I) (W : Cᵒᵖ) (p : (D.F.obj s).P.obj W) => beta (W := W.unop) s p
  have hb : ∀ s W p, (𝟙 W.unop) ≫ (β s W p).t = ((D.F.obj s).π p ≫ D.E s) ≫ D.str s := by
    intro s W p
    rw [Category.id_comp, hβ1, Category.assoc]
  have uniq : ∀ s W p (b : GPt D W.unop) (h : (𝟙 W.unop) ≫ b.t = ((D.F.obj s).π p ≫ D.E s) ≫ D.str s),
      b.q W.unop (𝟙 _) s _ h = p → β s W p = b := by
    intro s W p b h hq
    have ht : (β s W p).t = b.t := by
      have h1 := hb s W p
      rw [← h] at h1
      simpa using h1
    exact eq_of_one _ _ ht s _ (hb s W p) h ((hβ2 s W p _).trans hq.symm)
  refine ⟨(glued hG hX D).toObj, Iso.refl T, fun s => (glued hG hX D).mkTo _ (D.E s ≫ D.str s)
    (β s) ?_ (hβ1 s) ?_ ?_, ?_, fun s => Category.comp_id _⟩
  · intro U V r p
    symm
    have e1 : 𝟙 V.unop ≫ r.unop ≫ (β s U p).t =
        ((D.F.obj s).π ((D.F.obj s).P.map r p) ≫ D.E s) ≫ D.str s := by
      rw [Category.id_comp, hβ1, (D.F.obj s).π_map]; simp
    refine uniq s V _ (res r.unop (β s U p)) e1 ?_
    have e2 := qone (β s U p) r.unop _ (hb s U p) (by rw [hβ1]; simp)
    rw [hβ2] at e2
    refine Eq.trans ?_ e2.symm
    refine qcongr _ (Category.id_comp _) ?_ _ _
    rw [(D.F.obj s).π_map, Category.assoc]
  · intro U g p
    have e1 : 𝟙 U.unop ≫ (β s U p).t =
        ((D.F.obj s).π ((D.F.obj s).action.act g p) ≫ D.E s) ≫ D.str s := by
      rw [(D.F.obj s).π_act]; exact hb s U p
    refine uniq s U _ (gact (U := U.unop) g (β s U p)) e1 ?_
    change (D.F.obj s).action.act (G.map (𝟙 U) g) ((β s U p).q U.unop (𝟙 _) s _ _) = _
    have e3 : (β s U p).q U.unop (𝟙 _) s _ e1 = p := by
      refine Eq.trans ?_ (hβ2 s U p (hb s U p))
      refine qcongr _ rfl ?_ _ _
      rw [(D.F.obj s).π_act]
    rw [e3]
    simp
  · intro U p
    have h1 := (gf_ex hX (β s U p)).choose_spec U.unop (𝟙 _) s _ (hb s U p)
    rw [hβ2] at h1
    refine Eq.trans ?_ h1
    change _ = X.map (𝟙 U) _
    rw [CategoryTheory.Functor.map_id]; rfl
  · intro s s' m
    refine homExt ?_ fun U p => ?_
    · change QuotHom.base (D.F.map m) ≫ D.E s' ≫ D.str s' = D.E s ≫ D.str s
      rw [← Category.assoc, D.E_nat, Category.assoc, D.str_nat]
    · suffices hk : β s' U ((QuotHom.map (D.F.map m)).app U p) = β s U p from
        congrArg (fun b : (glued hG hX D).P.obj U => equivShrink _ b) hk
      have e0 : (D.F.obj s').π ((QuotHom.map (D.F.map m)).app U p) ≫ D.E s' =
          ((D.F.obj s).π p ≫ D.E s) ≫ D.L.map m := by
        rw [QuotHom.map_π, Category.assoc, D.E_nat, Category.assoc]
      have e1 : 𝟙 U.unop ≫ (β s U p).t =
          ((D.F.obj s').π ((QuotHom.map (D.F.map m)).app U p) ≫ D.E s') ≫ D.str s' := by
        rw [e0, Category.assoc, D.str_nat]; exact hb s U p
      refine uniq s' U _ (β s U p) e1 ?_
      have e2 : 𝟙 U.unop ≫ (β s U p).t = (((D.F.obj s).π p ≫ D.E s) ≫ D.L.map m) ≫ D.str s' := by
        rw [← e0]; exact e1
      have h2 := (β s U p).nS U.unop (𝟙 _) s s' m _ (hb s U p) e2
      rw [hβ2] at h2
      refine Eq.trans ?_ h2.symm
      exact qcongr _ rfl e0 _ _

end Glue2
end Pf

namespace Pf
section Gerbe
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Cᵒᵖ ⥤ CommGrpCat.{v}} {X : Cᵒᵖ ⥤ Type v} {a : GrpAction G X}

/-- The total space of the trivial torsor. -/
def trivP (G : Cᵒᵖ ⥤ CommGrpCat.{v}) (V : C) : Cᵒᵖ ⥤ Type v where
  obj U := G.obj U × (U.unop ⟶ V)
  map r := ↾fun p => (G.map r p.1, r.unop ≫ p.2)
  map_id U := ConcreteCategory.hom_ext (C := Type v) _ _ fun p => Prod.ext
    (by change G.map (𝟙 U) p.1 = p.1; simp) (Category.id_comp _)
  map_comp {U V W} s t := ConcreteCategory.hom_ext (C := Type v) _ _ fun p => Prod.ext
    (by change G.map (s ≫ t) p.1 = G.map t (G.map s p.1); simp) (Category.assoc _ _ _)

lemma trivP_sheaf [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat)) (V : C) :
    Presieve.IsSheaf J (trivP G V) := by
  refine mkSheaf ?_ ?_
  · intro U S hS y y' h
    apply Prod.ext
    · exact sep hG hS _ _ fun V w hw => congrArg Prod.fst (h V w hw)
    · exact homSep hS _ _ fun V w hw => congrArg Prod.snd (h V w hw)
  · intro U S hS q hq
    obtain ⟨y, hy⟩ := glue hG hS (fun V w h => (q V w h).1) (fun V W w s h h' =>
      congrArg Prod.fst (hq V W w s h h'))
    obtain ⟨t, ht⟩ := homGlue hS (fun V w h => (q V w h).2) (fun V W w s h h' =>
      congrArg Prod.snd (hq V W w s h h'))
    exact ⟨(y, t), fun V w h => Prod.ext (hy V w h) (ht V w h)⟩

/-- The object given by the trivial torsor and a point of `X`. -/
def triv [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat)) (a : GrpAction G X)
    {V : C} (x0 : X.obj (op V)) : QuotObj J a where
  base := V
  P := trivP G V
  isSheaf := trivP_sheaf hG V
  action :=
    { act := fun {U} g (p : G.obj U × (U.unop ⟶ V)) => (g * p.1, p.2)
      one_act := fun p => Prod.ext (one_mul _) rfl
      mul_act := fun g h p => Prod.ext (mul_assoc _ _ _) rfl
      map_act := fun r g p => Prod.ext (map_mul (G.map r).hom _ _) rfl }
  π {U} (p : G.obj U × (U.unop ⟶ V)) := p.2
  π_map r p := rfl
  π_act g p := rfl
  simply_transitive {U} (p q : G.obj U × (U.unop ⟶ V)) h :=
    ⟨q.1 * p.1⁻¹, Prod.ext (inv_mul_cancel_right _ _) h, fun g hg =>
      eq_mul_inv_of_mul_eq (congrArg Prod.fst hg)⟩
  locally_nonempty := ⟨⊤, J.top_mem _, fun V' v _ => ⟨((1 : G.obj (op V')), v), rfl⟩⟩
  f := { app := fun U => ↾fun (p : G.obj U × (U.unop ⟶ V)) => a.act p.1 (X.map p.2.op x0)
         naturality := fun U U' r => ConcreteCategory.hom_ext _ _ fun p => by
           change a.act (G.map r p.1) (X.map (r.unop ≫ p.2).op x0) =
             X.map r (a.act p.1 (X.map p.2.op x0))
           rw [a.map_act, ← map_map (U := V) p.2 r.unop x0]; rfl }
  f_act g p := a.mul_act _ _ _

/-- A point of a torsor gives a map from the trivial torsor. -/
def trivMap [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat))
    {V : C} (x0 : X.obj (op V)) (y : QuotObj J a) (p : y.P.obj (op V)) (h : y.f.app _ p = x0) :
    triv hG a x0 ⟶ y :=
  mkHom (triv hG a x0) y (y.π p)
    (fun U (q : G.obj U × (U.unop ⟶ V)) => y.action.act q.1 (y.P.map q.2.op p))
    (fun U U' r (q : G.obj U × (U.unop ⟶ V)) => by
      change _ = y.action.act (G.map r q.1) (y.P.map (r.unop ≫ q.2).op p)
      rw [y.action.map_act, ← map_map (U := V) q.2 r.unop p]; rfl)
    (fun U q => by rw [y.π_act, y.π_map]; rfl)
    (fun U g q => y.action.mul_act _ _ _)
    (fun U (q : G.obj U × (U.unop ⟶ V)) => by
      change _ = a.act q.1 (X.map q.2.op x0)
      rw [y.f_act, ← h, natt])

lemma cart [J.Subcanonical] {x y : QuotObj J a} (φ : x ⟶ y) :
    (quotStack J a).p.IsStronglyCartesian ((quotStack J a).p.map φ) φ where
  toIsHomLift := .map φ
  universal_property' {z} g ψ hψ := by
    have h : QuotHom.base ψ = g ≫ QuotHom.base φ :=
      (IsHomLift.eq_of_isHomLift (quotStack J a).p (g ≫ (quotStack J a).p.map φ) ψ).symm
    obtain ⟨χ, ⟨h1, h2⟩, h3⟩ := lift φ ψ g h
    refine ⟨χ, ⟨?_, h2⟩, fun χ' hχ' => h3 χ' ⟨?_, hχ'.2⟩⟩
    · subst h1
      exact .map (p := (quotStack J a).p) χ
    · have := hχ'.1
      exact (IsHomLift.eq_of_isHomLift (quotStack J a).p g χ').symm

theorem isGerbe [J.Subcanonical] (hG : Presieve.IsSheaf J (G ⋙ forget CommGrpCat))
    (hX : Presieve.IsSheaf J X)
    (hX0 : ∀ T : C, ∃ S ∈ J T, ∀ ⦃V : C⦄ (v : V ⟶ T), S v → Nonempty (X.obj (op V)))
    (hX1 : ∀ (V : C) (x y : X.obj (op V)), ∃ g, a.act g x = y) : IsGerbe J (quotStack J a) where
  fibered := Functor.IsFibered.of_exists_isStronglyCartesian fun x R f =>
    ⟨pb x f, pbMap x f, cart (pbMap x f)⟩
  cartesian φ := cart φ
  hom_glue x y r S hS φ h1 h2 := hom_glue hX x y r S hS φ h1 h2
  obj_glue T S hS F e := by
    let D : DD J a T :=
      { S := S
        hS := hS
        I := S.arrows.category
        F := F
        L := S.arrows.diagram
        str := fun s => s.obj.hom
        str_nat := fun s s' m => Over.w m.hom
        str_mem := fun s => s.property
        H := fun V t ht => ⟨S.arrows.categoryMk t ht, 𝟙 V, Category.id_comp _, fun s' w hw =>
          ⟨ObjectProperty.homMk (Over.homMk w hw), Category.id_comp _, fun m' hm' => by
            apply ObjectProperty.hom_ext
            apply Over.OverMorphism.ext
            exact (Category.id_comp _).symm.trans hm'⟩⟩
        E := fun s => e.hom.app s
        E' := fun s => e.inv.app s
        EE' := fun s => e.hom_inv_id_app s
        E'E := fun s => e.inv_hom_id_app s
        E_nat := fun s s' m => e.hom.naturality m }
    exact obj_glue hG hX D
  locally_nonempty T := by
    obtain ⟨S, hS, h⟩ := hX0 T
    exact ⟨S, hS, fun V v hv => by
      obtain ⟨x0⟩ := h v hv
      exact ⟨⟨triv hG a x0, rfl⟩⟩⟩
  locally_connected T x y := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨S, hS, hp⟩ := local_pt (U := T) x (eqToHom hx.symm)
    obtain ⟨S', hS', hq⟩ := local_pt (U := T) y (eqToHom hy.symm)
    refine ⟨S ⊓ S', J.intersection_covering hS hS', fun V v hv => ?_⟩
    obtain ⟨p, hp⟩ := hp V v hv.1
    obtain ⟨q, hq⟩ := hq V v hv.2
    obtain ⟨g, hg⟩ := hX1 V (y.f.app _ q) (x.f.app _ p)
    refine ⟨triv hG a (x.f.app _ p), trivMap hG _ x p rfl,
      trivMap hG _ y (y.action.act g q) (by rw [y.f_act, hg]), ?_, ?_⟩
    · refine IsHomLift.of_fac' _ _ _ rfl hx ?_
      exact hp.trans (Category.id_comp _).symm
    · refine IsHomLift.of_fac' _ _ _ rfl hy ?_
      exact ((y.π_act g q).trans hq).trans (Category.id_comp _).symm

/-- The vertical automorphism given by a section of the band. -/
def vert {A : Cᵒᵖ ⥤ CommGrpCat.{v}} (ι : A ⟶ G)
    (hι : ∀ (U : Cᵒᵖ) (t : A.obj U) (z : X.obj U), a.act (ι.app U t) z = z) (x : QuotObj J a)
    (t : A.obj (op x.base)) : x ⟶ x :=
  mkHom x x (𝟙 _) (fun U p => x.action.act (ι.app U (A.map (x.π p).op t)) p)
    (fun U V r p => by
      rw [x.action.map_act, x.π_map]
      congr 1
      rw [← NatTrans.naturality_apply]
      congr 1
      exact Gmm' (x.π p) r.unop t)
    (fun U p => by rw [x.π_act, Category.comp_id])
    (fun U g p => by
      rw [x.π_act, ← x.action.mul_act, ← x.action.mul_act, mul_comm])
    (fun U p => by rw [x.f_act, hι])
where
  Gmm' {U V W : C} (w : V ⟶ U) (r : W ⟶ V) (g : A.obj (op U)) :
    A.map r.op (A.map w.op g) = A.map (r ≫ w).op g := by simp

lemma vert_surj [J.Subcanonical] {A : Cᵒᵖ ⥤ CommGrpCat.{v}}
    (hA : Presieve.IsSheaf J (A ⋙ forget CommGrpCat)) (ι : A ⟶ G)
    (hι : ∀ (U : Cᵒᵖ) (t : A.obj U) (z : X.obj U), a.act (ι.app U t) z = z)
    (hι2 : ∀ (U : Cᵒᵖ) (g : G.obj U) (z : X.obj U), a.act g z = z → ∃ t, ι.app U t = g)
    (hinj : ∀ U : Cᵒᵖ, Function.Injective (ι.app U)) (x : QuotObj J a) (φ : x ⟶ x)
    (hb : QuotHom.base φ = 𝟙 x.base) : ∃ t, vert ι hι x t = φ := by
  have hφπ : ∀ U (p : x.P.obj U), x.π ((QuotHom.map φ).app U p) = x.π p := by
    intro U p
    rw [QuotHom.map_π, hb, Category.comp_id]
  have hex : ∀ U (p : x.P.obj U), ∃ t, x.action.act (ι.app U t) p = (QuotHom.map φ).app U p := by
    intro U p
    obtain ⟨g, hg, -⟩ := x.simply_transitive p _ (hφπ U p).symm
    obtain ⟨t, rfl⟩ := hι2 U g (x.f.app U p) (by rw [← x.f_act, hg, f_map])
    exact ⟨t, hg⟩
  choose τ hτ using hex
  have hind : ∀ U (p q : x.P.obj U), x.π p = x.π q → τ U p = τ U q := by
    intro U p q h
    obtain ⟨g, rfl, -⟩ := x.simply_transitive p q h
    apply hinj
    apply uniq_act x (p := x.action.act g p)
    rw [hτ, QuotHom.map_act, ← hτ U p, ← x.action.mul_act, ← x.action.mul_act, mul_comm]
  have hnat : ∀ (U V : Cᵒᵖ) (r : U ⟶ V) (p : x.P.obj U),
      A.map r (τ U p) = τ V (x.P.map r p) := by
    intro U V r p
    apply hinj
    apply uniq_act x (p := x.P.map r p)
    rw [hτ, ← natt, ← hτ U p, x.action.map_act, NatTrans.naturality_apply]
  obtain ⟨S, hS, hloc⟩ := x.locally_nonempty
  choose p hp using hloc
  obtain ⟨t, ht⟩ := glue hA hS (fun V v hv => τ _ (p v hv)) (by
    intro V W v r h h'
    refine (hnat _ _ r.op _).trans ?_
    apply hind
    rw [x.π_map, hp, hp]; rfl)
  have ht' : ∀ U (q : x.P.obj U), A.map (x.π q).op t = τ U q := by
    intro U q
    refine sep (U := U.unop) hA (J.pullback_stable (x.π q) hS) _ _ fun V v hv => ?_
    refine (vert.Gmm' (A := A) (x.π q) v t).trans ?_
    refine (ht V (v ≫ x.π q) hv).trans ?_
    refine Eq.trans ?_ (hnat _ _ v.op q).symm
    apply hind
    exact (hp _ _).trans (x.π_map v.op q).symm
  refine ⟨t, homExt hb.symm fun U q => ?_⟩
  change x.action.act (ι.app U (A.map (x.π q).op t)) q = _
  rw [ht' U q, hτ]

lemma vert_inj [J.Subcanonical] {A : Cᵒᵖ ⥤ CommGrpCat.{v}}
    (hA : Presieve.IsSheaf J (A ⋙ forget CommGrpCat)) (ι : A ⟶ G)
    (hι : ∀ (U : Cᵒᵖ) (t : A.obj U) (z : X.obj U), a.act (ι.app U t) z = z)
    (hinj : ∀ U : Cᵒᵖ, Function.Injective (ι.app U)) (x : QuotObj J a) (t t')
    (h1 : vert ι hι x t = vert ι hι x t') : t = t' := by
  obtain ⟨S, hS, hloc⟩ := x.locally_nonempty
  refine sep hA hS _ _ fun V v hv => ?_
  obtain ⟨p, rfl⟩ := hloc v hv
  have h2 : x.action.act (ι.app _ (A.map (x.π p).op t)) p =
      x.action.act (ι.app _ (A.map (x.π p).op t')) p :=
    congrArg (fun m : x ⟶ x => (QuotHom.map m).app _ p) h1
  exact hinj _ (uniq_act x h2)

theorem banding [J.Subcanonical] {A : Cᵒᵖ ⥤ CommGrpCat.{v}}
    (hA : Presieve.IsSheaf J (A ⋙ forget CommGrpCat)) (ι : A ⟶ G)
    (hι : ∀ (U : Cᵒᵖ) (t : A.obj U) (z : X.obj U), a.act (ι.app U t) z = z)
    (hι2 : ∀ (U : Cᵒᵖ) (g : G.obj U) (z : X.obj U), a.act g z = z → ∃ t, ι.app U t = g)
    (hinj : ∀ U : Cᵒᵖ, Function.Injective (ι.app U)) :
    Nonempty (Banding (quotStack J a) A) := by
  have v1 : ∀ x : QuotObj J a, vert ι hι x 1 = 𝟙 x := fun x => homExt rfl fun U p => by
    change x.action.act (ι.app U (A.map (x.π p).op 1)) p = p
    rw [map_one, map_one, x.action.one_act]
  have vmul : ∀ (x : QuotObj J a) s t, vert ι hι x (s * t) = vert ι hι x t ≫ vert ι hι x s :=
    fun x s t => homExt (Category.comp_id _).symm fun U p => by
      change x.action.act (ι.app U (A.map (x.π p).op (s * t))) p =
        x.action.act (ι.app U (A.map (x.π (x.action.act (ι.app U (A.map (x.π p).op t)) p)).op s))
          (x.action.act (ι.app U (A.map (x.π p).op t)) p)
      rw [x.π_act, ← x.action.mul_act, map_mul, map_mul]
  have vi1 : ∀ (x : QuotObj J a) t, vert ι hι x t ≫ vert ι hι x t⁻¹ = 𝟙 x := fun x t => by
    rw [← vmul, inv_mul_cancel, v1]
  have vi2 : ∀ (x : QuotObj J a) t, vert ι hι x t⁻¹ ≫ vert ι hι x t = 𝟙 x := fun x t => by
    rw [← vmul, mul_inv_cancel, v1]
  let θ : ∀ x : (quotStack J a).obj, A.obj (op ((quotStack J a).p.obj x)) →*
      ((quotStack J a).p.mapAut x).ker := fun x =>
    { toFun := fun t => ⟨⟨vert ι hι x t, vert ι hι x t⁻¹, vi1 x t, vi2 x t⟩, 
          MonoidHom.mem_ker.2 (Iso.ext rfl)⟩
      map_one' := Subtype.ext (Iso.ext (v1 x))
      map_mul' := fun s t => Subtype.ext (Iso.ext (vmul x s t)) }
  have hθ : ∀ x : (quotStack J a).obj, Function.Bijective (θ x) := by
    intro x
    constructor
    · intro t t' h
      exact vert_inj hA ι hι hinj x t t' (congrArg (fun α => α.1.hom) h)
    · rintro ⟨α, hα⟩
      obtain ⟨t, ht⟩ := vert_surj hA ι hι hι2 hinj x α.hom
        (congrArg Iso.hom (show (quotStack J a).p.mapAut x α = 1 from hα))
      exact ⟨t, Subtype.ext (Iso.ext ht)⟩
  have hnat : ∀ {x y : QuotObj J a} (φ : x ⟶ y) (t : A.obj (op y.base)),
      vert ι hι x (A.map (QuotHom.base φ).op t) ≫ φ = φ ≫ vert ι hι y t := by
    intro x y φ t
    refine homExt ?_ fun U p => ?_
    · exact (Category.id_comp (QuotHom.base φ)).trans (Category.comp_id (QuotHom.base φ)).symm
    · change (QuotHom.map φ).app U (x.action.act (ι.app U (A.map (x.π p).op
          (A.map (QuotHom.base φ).op t))) p) = y.action.act (ι.app U (A.map
            (y.π ((QuotHom.map φ).app U p)).op t)) ((QuotHom.map φ).app U p)
      rw [QuotHom.map_act, QuotHom.map_π]
      congr 2
      exact vert.Gmm' (A := A) (QuotHom.base φ) (x.π p) t
  exact ⟨⟨fun x => MulEquiv.ofBijective (θ x) (hθ x), fun {x y} φ t => hnat φ t⟩⟩

theorem equiv_of_torsor [J.Subcanonical] (y0 : QuotObj J a) (hT : Limits.IsTerminal y0.base)
    (hf : ∀ U, Function.Bijective (y0.f.app U)) : (quotStack J a).p.IsEquivalence := by
  let e : ∀ U, y0.P.obj U ≃ X.obj U := fun U => Equiv.ofBijective _ (hf U)
  have he : ∀ U p, y0.f.app U ((e U).symm p) = p := fun U p => (e U).apply_symm_apply p
  have hm : ∀ x : QuotObj J a, Nonempty (x ⟶ y0) := fun x =>
    ⟨mkHom x y0 (hT.from _) (fun U p => (e U).symm (x.f.app U p))
      (fun U V r p => (hf V).1 (by rw [← natt, he, he, natt]))
      (fun U p => hT.hom_ext _ _)
      (fun U g p => (hf U).1 (by rw [he, y0.f_act, he, x.f_act]))
      (fun U p => he _ _)⟩
  have huniq : ∀ (x : QuotObj J a) (m m' : x ⟶ y0), m = m' := fun x m m' =>
    homExt (hT.hom_ext _ _) fun U p => (hf U).1 (by rw [f_map, f_map])
  refine { faithful := ⟨fun {x y} φ ψ h => ?_⟩, full := ⟨fun {x y} r => ?_⟩, essSurj := ⟨fun T => ?_⟩ }
  · obtain ⟨m⟩ := hm y
    exact (lift m (φ ≫ m) (QuotHom.base φ) rfl).unique ⟨rfl, rfl⟩ ⟨h.symm, huniq _ _ _⟩
  · obtain ⟨m⟩ := hm y
    obtain ⟨m'⟩ := hm x
    obtain ⟨χ, ⟨h1, -⟩, -⟩ := lift (x := y) (y := y0) (z := x) m m' r (hT.hom_ext _ _)
    exact ⟨χ, h1⟩
  · exact ⟨pb y0 (hT.from T), ⟨Iso.refl T⟩⟩

end Gerbe

section CatPb
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] (F : A ⥤ B) (G : C ⥤ B)

lemma pi1_equiv [G.IsEquivalence] : (Limits.CategoricalPullback.π₁ F G).IsEquivalence where
  faithful := ⟨fun {x y} φ ψ h => by
    have h1 : φ.fst = ψ.fst := h
    refine Limits.CategoricalPullback.hom_ext h1 (G.map_injective ?_)
    have e1 := φ.w
    have e2 := ψ.w
    rw [h1, e2] at e1
    exact ((cancel_epi _).1 e1).symm⟩
  full := ⟨fun {x y} r =>
    ⟨{ fst := r, snd := G.preimage (x.iso.inv ≫ F.map r ≫ y.iso.hom), w := by simp; rfl }, rfl⟩⟩
  essSurj := ⟨fun x => ⟨⟨x, G.objPreimage (F.obj x), (G.objObjPreimageIso (F.obj x)).symm⟩,
    ⟨Iso.refl _⟩⟩⟩

end CatPb
end Pf

namespace Pf
section Real
open Limits

instance subcan : Scheme.etaleTopology.{0}.Subcanonical :=
  .of_le (Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology)

instance subcanR : etR.Subcanonical :=
  inferInstanceAs (Scheme.etaleTopology.{0}.over SpecR).Subcanonical

/-- The affine line over `ℤ`. -/
noncomputable abbrev A1 : Scheme.{0} := Spec (.of (Polynomial ℤ))

/-- A function as a map to the affine line. -/
noncomputable def toA1 {U : Scheme.{0}} (z : Γ(U, ⊤)) : U ⟶ A1 :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) z))

/-- A map to the affine line as a function. -/
noncomputable def ofA1 {U : Scheme.{0}} (h : U ⟶ A1) : Γ(U, ⊤) :=
  h.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv (Polynomial.X : Polynomial ℤ))

lemma ofA1_comp {U V : Scheme.{0}} (w : V ⟶ U) (h : U ⟶ A1) : ofA1 (w ≫ h) = w.appTop (ofA1 h) := by
  unfold ofA1
  rw [Scheme.Hom.comp_appTop]
  rfl

lemma ofA1_toA1 {U : Scheme.{0}} (z : Γ(U, ⊤)) : ofA1 (toA1 z) = z := by
  have h1 := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom Γ(U, ⊤)) z))
  have h2 := congrArg (fun f : CommRingCat.of (Polynomial ℤ) ⟶ _ => f (Polynomial.X : Polynomial ℤ)) h1
  unfold toA1
  rw [ofA1_comp]
  unfold ofA1
  have h3 : (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom Γ(U, ⊤)) z))).appTop
      ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv (Polynomial.X : Polynomial ℤ)) =
      (Scheme.ΓSpecIso Γ(U, ⊤)).inv z := by
    refine Eq.trans h2.symm ?_
    exact congrArg (Scheme.ΓSpecIso Γ(U, ⊤)).inv (Polynomial.eval₂_X _ _)
  rw [h3]
  simp

lemma ofA1_inj {U : Scheme.{0}} {h h' : U ⟶ A1} (e : ofA1 h = ofA1 h') : h = h' := by
  apply ext_of_isAffine
  have : (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv ≫ h.appTop =
      (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv ≫ h'.appTop := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro n
      simp
    · exact e
  exact (cancel_epi _).1 this

lemma sheafΓ : Presieve.IsSheaf Scheme.etaleTopology.{0} (Scheme.Γ ⋙ forget CommRingCat) := by
  have hnat : ∀ {U V : Scheme.{0}} (w : V ⟶ U) (z : Γ(U, ⊤)), toA1 (w.appTop z) = w ≫ toA1 z :=
    fun w z => ofA1_inj (by rw [ofA1_toA1, ofA1_comp, ofA1_toA1])
  refine mkSheaf ?_ ?_
  · intro U S hS y y' h
    have : toA1 (U := U) y = toA1 (U := U) y' := homSep hS _ _ fun V w hw =>
      (hnat w _).symm.trans ((congrArg toA1 (h V w hw)).trans (hnat w _))
    exact (ofA1_toA1 (U := U) y).symm.trans ((congrArg ofA1 this).trans (ofA1_toA1 (U := U) y'))
  · intro U S hS x hx
    obtain ⟨y, hy⟩ := homGlue hS (fun V w h => toA1 (U := V) (x V w h)) (fun V W w r h h' =>
      (hnat r _).symm.trans (congrArg toA1 (hx V W w r h h')))
    refine ⟨ofA1 y, fun V w h => ?_⟩
    change w.appTop (ofA1 y) = _
    exact (ofA1_comp w y).symm.trans ((congrArg ofA1 (hy V w h)).trans (ofA1_toA1 (U := V) _))

lemma sheafFn : Presieve.IsSheaf etR (fn ⋙ forget CommRingCat) :=
  (Over.forget SpecR).op_comp_isSheaf_of_types (Scheme.etaleTopology.{0}.over SpecR)
    Scheme.etaleTopology.{0} ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 sheafΓ⟩

lemma fsep {U : Over SpecR} {S : Sieve U} (hS : S ∈ etR U) (y y' : fn.obj (op U))
    (h : ∀ V (w : V ⟶ U), S w → fn.map w.op y = fn.map w.op y') : y = y' :=
  sep sheafFn hS y y' h

lemma sub_sheaf {P : (Over SpecR)ᵒᵖ ⥤ Type} {I : Type} (c : ∀ U, P.obj U → I → fn.obj U)
    (hc : ∀ U V (r : U ⟶ V) p i, c V (P.map r p) i = fn.map r (c U p i))
    (hinj : ∀ U, Function.Injective (c U))
    (cl : ∀ (U : Over SpecR) (S : Sieve U), S ∈ etR U → ∀ z : I → fn.obj (op U),
      (∀ V (w : V ⟶ U), S w → ∃ p, ∀ i, c (op V) p i = fn.map w.op (z i)) → ∃ p, c (op U) p = z) :
    Presieve.IsSheaf etR P := by
  refine mkSheaf ?_ ?_
  · intro U S hS y y' h
    apply hinj
    funext i
    refine fsep hS _ _ fun V w hw => ?_
    rw [← hc, ← hc, h V w hw]
  · intro U S hS x hx
    have : ∀ i, ∃ z : fn.obj (op U), ∀ V w h, fn.map w.op z = c (op V) (x V w h) i := fun i =>
      glue sheafFn hS (fun V w h => c (op V) (x V w h) i) (fun V W w r h h' => by
        rw [← hx V W w r h h', hc]; rfl)
    choose z hz using this
    obtain ⟨p, hp⟩ := cl U S hS z fun V w h => ⟨x V w h, fun i => (hz i V w h).symm⟩
    refine ⟨p, fun V w h => hinj _ (funext fun i => ?_)⟩
    rw [hc, hp, hz]

lemma sheafMu : Presieve.IsSheaf etR (mu 2 ⋙ forget CommGrpCat) := by
  refine sub_sheaf (I := Unit)
    (fun U (g : rootsOfUnity 2 (fn.obj U)) _ => ((g : (fn.obj U)ˣ) : fn.obj U)) ?_ ?_ ?_
  · intro U V r p i; rfl
  · intro U g g' h
    exact Subtype.ext (Units.ext (congrFun h ()))
  · intro U S hS z h
    have hz : z () ^ 2 = 1 := by
      refine fsep hS _ _ fun V w hw => ?_
      obtain ⟨p, hp⟩ := h V w hw
      rw [map_pow, ← hp, map_one, ← Units.val_pow_eq_pow_val]
      exact congrArg Units.val p.2
    exact ⟨rootsOfUnity.mkOfPowEq _ hz, funext fun i => rootsOfUnity.coe_mkOfPowEq hz⟩

lemma sheafZ4 : Presieve.IsSheaf etR (constZ4 ⋙ forget CommGrpCat) := by
  refine sub_sheaf (I := ZMod 4) (fun U (g : ConstZ4 (fn.obj U)) i => g.e i) ?_ ?_ ?_
  · intro U V r p i; rfl
  · intro U g g' h
    exact Z4ext h
  · intro U S hS z h
    refine ⟨⟨z, fun i j hij => ?_, ?_⟩, rfl⟩
    · refine fsep hS _ _ fun V w hw => ?_
      obtain ⟨p, hp⟩ := h V w hw
      rw [map_mul, ← hp, ← hp, map_zero]
      exact ConstZ4.orth p i j hij
    · refine fsep hS _ _ fun V w hw => ?_
      obtain ⟨p, hp⟩ := h V w hw
      rw [map_sum, map_one, ← ConstZ4.sum p]
      exact Finset.sum_congr rfl fun i _ => (hp i).symm

lemma sheafRoots : Presieve.IsSheaf etR rootsNegOne := by
  refine sub_sheaf (I := Unit) (fun U (g : {z : fn.obj U // z ^ 2 + 1 = 0}) _ => g.1) ?_ ?_ ?_
  · intro U V r p i; rfl
  · intro U g g' h
    exact Subtype.ext (congrFun h ())
  · intro U S hS z h
    refine ⟨⟨z (), fsep hS _ _ fun V w hw => ?_⟩, rfl⟩
    obtain ⟨p, hp⟩ := h V w hw
    rw [map_add, map_pow, ← hp, map_one, map_zero]
    exact p.2

lemma sheafPt : Presieve.IsSheaf etR pt :=
  mkSheaf (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => ⟨PUnit.unit, fun _ _ _ => rfl⟩)

/-- `Spec ℝ` is terminal. -/
noncomputable def termR : IsTerminal baseR := Over.mkIdTerminal

/-- Functions on `Spec ℂ`. -/
noncomputable def fnC : fn.obj (op baseC) ≅ CommRingCat.of ℂ := Scheme.ΓSpecIso (.of ℂ)

/-- Functions on `Spec ℝ`. -/
noncomputable def fnR : fn.obj (op baseR) ≅ CommRingCat.of ℝ := Scheme.ΓSpecIso (.of ℝ)

lemma half (U : (Over SpecR)ᵒᵖ) : ∃ h : fn.obj U, 2 * h = 1 := by
  refine ⟨fn.map (termR.from U.unop).op (fnR.inv (1 / 2 : ℝ)), ?_⟩
  have : (2 : fn.obj U) = fn.map (termR.from U.unop).op (fnR.inv (2 : ℝ)) := by
    rw [map_ofNat, map_ofNat]
  rw [this, ← map_mul, ← map_mul]
  norm_num

/-- The root `i` on `Spec ℂ`. -/
noncomputable def rootI : rootsNegOne.obj (op baseC) := ⟨fnC.inv Complex.I, by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]; simp⟩

instance etaleC : Etale (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  have h1 : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have h2 : Algebra.FinitePresentation ℝ ℂ :=
    (Algebra.FinitePresentation.of_finiteType).1 inferInstance
  have : Algebra.Etale ℝ ℂ := ⟨h1, h2⟩
  exact RingHom.etale_algebraMap.2 this

lemma roots_loc (T : Over SpecR) : ∃ S ∈ etR T, ∀ ⦃V : Over SpecR⦄ (v : V ⟶ T), S v →
    Nonempty (rootsNegOne.obj (op V)) := by
  let S : Sieve T :=
    { arrows := fun V v => Nonempty (rootsNegOne.obj (op V))
      downward_closed := fun ⟨z⟩ r => ⟨rootsNegOne.map r.op z⟩ }
  refine ⟨S, ?_, fun V v h => h⟩
  change S ∈ (Scheme.etaleTopology.{0}.over SpecR) T
  rw [GrothendieckTopology.mem_over_iff]
  let c := Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))
  have hs : Surjective c := by
    refine ⟨fun x => ⟨(⊥ : PrimeSpectrum ℂ), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum ℝ) _ _
  have he : Etale (pullback.fst T.hom c) := inferInstance
  have hs' : Surjective (pullback.fst T.hom c) := inferInstance
  refine (Scheme.mem_grothendieckTopology_iff (P := @Etale)).2 ⟨Scheme.Hom.cover (P := @Etale) (pullback.fst T.hom c) he, ?_⟩
  rintro W g ⟨i⟩
  rw [Sieve.overEquiv_iff]
  let m : Over.mk (pullback.fst T.hom c ≫ T.hom) ⟶ baseC :=
    Over.homMk (pullback.snd T.hom c) pullback.condition.symm
  exact ⟨rootsNegOne.map m.op rootI⟩

end Real
end Pf

namespace Pf
section Real2
open Limits

lemma root_mul {U : (Over SpecR)ᵒᵖ} (z : rootsNegOne.obj U) : z.1 * z.1 = -1 := by
  have h := z.2
  linear_combination h

lemma ident_sq {A : Type} [CommRing A] (g : ConstZ4 A) (i : ZMod 4) : g.e i * g.e i = g.e i := by
  conv_rhs => rw [← mul_one (g.e i), ← g.sum, Finset.mul_sum]
  rw [Finset.sum_eq_single i (fun j _ hj => g.orth i j hj.symm) (by simp)]

lemma sum4 {A : Type} [CommRing A] (g : ConstZ4 A) : g.e 0 + g.e 1 + g.e 2 + g.e 3 = 1 :=
  (Fin.sum_univ_four g.e).symm.trans g.sum

/-- The element of `ℤ/4` equal to `i` where `u = 1` and to `j` where `u = -1`. -/
def two {A : Type} [CommRing A] (h u : A) (hh : 2 * h = 1) (hu : u * u = 1) (j : ZMod 4)
    (hj : j ≠ 0) : ConstZ4 A where
  e k := if k = 0 then h * (1 + u) else if k = j then h * (1 - u) else 0
  orth k l hkl := by
    have h1 : (h * (1 + u)) * (h * (1 - u)) = 0 := by linear_combination (-h * h) * hu
    by_cases hk : k = 0
    · have hl : l ≠ 0 := fun e => hkl (hk.trans e.symm)
      by_cases hl' : l = j
      · simp only [if_pos hk, if_neg hl, if_pos hl', h1]
      · simp only [if_neg hl, if_neg hl', mul_zero]
    · by_cases hk' : k = j
      · by_cases hl : l = 0
        · simp only [if_neg hk, if_pos hk', if_pos hl]
          rw [mul_comm, h1]
        · have hl' : l ≠ j := fun e => hkl (hk'.trans e.symm)
          simp only [if_neg hl, if_neg hl', mul_zero]
      · simp only [if_neg hk, if_neg hk', zero_mul]
  sum := by
    rw [Finset.sum_eq_add (0 : ZMod 4) j hj.symm (fun k _ hk => by
      simp only [if_neg hk.1, if_neg hk.2]) (by simp) (by simp)]
    rw [if_pos rfl, if_neg hj, if_pos rfl]
    linear_combination hh

lemma two_e {A : Type} [CommRing A] (h u : A) (hh : 2 * h = 1) (hu : u * u = 1) (j : ZMod 4)
    (hj : j ≠ 0) (k : ZMod 4) : (two h u hh hu j hj).e k =
      if k = 0 then h * (1 + u) else if k = j then h * (1 - u) else 0 := rfl

lemma roots_trans (V : Over SpecR) (x y : rootsNegOne.obj (op V)) : ∃ g, actZ4.act g x = y := by
  obtain ⟨h, hh⟩ := half (op V)
  have hx := root_mul x
  have hy := root_mul y
  let u : fn.obj (op V) := -(x.1 * y.1)
  have hu : u * u = 1 := by
    simp only [u]
    linear_combination (y.1 * y.1) * hx - hy
  refine ⟨two (A := fn.obj (op V)) h u hh hu 1 (by decide), Subtype.ext ?_⟩
  change ((if (0 : ZMod 4) = 0 then h * (1 + u) else if (0 : ZMod 4) = 1 then h * (1 - u) else 0) -
    (if (1 : ZMod 4) = 0 then h * (1 + u) else if (1 : ZMod 4) = 1 then h * (1 - u) else 0) +
    (if (2 : ZMod 4) = 0 then h * (1 + u) else if (2 : ZMod 4) = 1 then h * (1 - u) else 0) -
    (if (3 : ZMod 4) = 0 then h * (1 + u) else if (3 : ZMod 4) = 1 then h * (1 - u) else 0)) * x.1 = y.1
  rw [if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]
  simp only [u]
  linear_combination (-(x.1 * x.1 * y.1)) * hh - y.1 * hx

lemma half_uniq {A : Type} [CommRing A] {h h' : A} (e : 2 * h = 1) (e' : 2 * h' = 1) : h = h' := by
  linear_combination h' * e - h * e'

/-- One half. -/
noncomputable def hf (U : (Over SpecR)ᵒᵖ) : fn.obj U := (half U).choose

lemma hf_spec (U : (Over SpecR)ᵒᵖ) : 2 * hf U = 1 := (half U).choose_spec

lemma hf_map {U V : (Over SpecR)ᵒᵖ} (r : U ⟶ V) : fn.map r (hf U) = hf V := by
  refine half_uniq ?_ (hf_spec V)
  rw [← map_ofNat (fn.map r).hom 2]
  erw [← map_mul]
  rw [hf_spec]
  exact map_one _

lemma mu_mul {U : (Over SpecR)ᵒᵖ} (t : rootsOfUnity 2 (fn.obj U)) :
    ((t : (fn.obj U)ˣ) : fn.obj U) * ((t : (fn.obj U)ˣ) : fn.obj U) = 1 := by
  have := congrArg Units.val t.2
  rw [← pow_two]
  exact this

/-- The inclusion of `μ_2` in `ℤ/4` as the subgroup `{0, 2}`. -/
noncomputable def iotaU (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) : ConstZ4 (fn.obj U) :=
  two (hf U) ((t : (fn.obj U)ˣ) : fn.obj U) (hf_spec U) (mu_mul t) 2 (by decide)

lemma iota0 (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) :
    (iotaU U t).e 0 = hf U * (1 + ((t : (fn.obj U)ˣ) : fn.obj U)) := by
  unfold iotaU; rw [two_e, if_pos rfl]
lemma iota1 (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) : (iotaU U t).e 1 = 0 := by
  unfold iotaU; rw [two_e, if_neg (by decide), if_neg (by decide)]
lemma iota2 (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) :
    (iotaU U t).e 2 = hf U * (1 - ((t : (fn.obj U)ˣ) : fn.obj U)) := by
  unfold iotaU; rw [two_e, if_neg (by decide), if_pos rfl]
lemma iota3 (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) : (iotaU U t).e 3 = 0 := by
  unfold iotaU; rw [two_e, if_neg (by decide), if_neg (by decide)]

lemma ext4 {A : Type} [CommRing A] {g g' : ConstZ4 A} (h0 : g.e 0 = g'.e 0) (h1 : g.e 1 = g'.e 1)
    (h2 : g.e 2 = g'.e 2) (h3 : g.e 3 = g'.e 3) : g = g' := by
  apply Z4ext
  funext i
  have : ∀ i : Fin 4, g.e i = g'.e i := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
  exact this i

lemma mul_e {A : Type} [CommRing A] (e f : ConstZ4 A) (k : ZMod 4) :
    (e * f).e k = e.e 0 * f.e (k - 0) + e.e 1 * f.e (k - 1) + e.e 2 * f.e (k - 2) +
      e.e 3 * f.e (k - 3) := Fin.sum_univ_four (fun i : ZMod 4 => e.e i * f.e (k - i))

lemma iota_mul (U : (Over SpecR)ᵒᵖ) (s t : rootsOfUnity 2 (fn.obj U)) :
    iotaU U (s * t) = iotaU U s * iotaU U t := by
  have hh := hf_spec U
  have hst : (((s * t : rootsOfUnity 2 (fn.obj U)) : (fn.obj U)ˣ) : fn.obj U) =
    ((s : (fn.obj U)ˣ) : fn.obj U) * ((t : (fn.obj U)ˣ) : fn.obj U) := rfl
  apply ext4
  · rw [mul_e, show (0 : ZMod 4) - 0 = 0 by decide, show (0 : ZMod 4) - 2 = 2 by decide, iota1, iota3,
      iota0, iota0, iota0, iota2, iota2, hst]
    linear_combination (-(hf U) * (1 + ((s : (fn.obj U)ˣ) : fn.obj U) * ((t : (fn.obj U)ˣ) : fn.obj U))) * hh
  · rw [mul_e, show (1 : ZMod 4) - 0 = 1 by decide, show (1 : ZMod 4) - 2 = 3 by decide]
    simp only [iota1, iota3]; ring
  · rw [mul_e, show (2 : ZMod 4) - 0 = 2 by decide, show (2 : ZMod 4) - 2 = 0 by decide, iota1, iota3,
      iota0, iota0, iota2, iota2, iota2, hst]
    linear_combination (-(hf U) * (1 - ((s : (fn.obj U)ˣ) : fn.obj U) * ((t : (fn.obj U)ˣ) : fn.obj U))) * hh
  · rw [mul_e, show (3 : ZMod 4) - 0 = 3 by decide, show (3 : ZMod 4) - 2 = 1 by decide]
    simp only [iota1, iota3]; ring

/-- The inclusion of `μ_2` in `ℤ/4` as the subgroup `{0, 2}`. -/
noncomputable def iota : mu 2 ⟶ constZ4 where
  app U := CommGrpCat.ofHom (MonoidHom.mk' (iotaU U) (iota_mul U))
  naturality U V r := by
    refine ConcreteCategory.hom_ext _ _ fun (t : rootsOfUnity 2 (fn.obj U)) => ?_
    change iotaU V (restrictRootsOfUnity (fn.map r).hom 2 t) = constZ4.map r (iotaU U t)
    have key : ∀ i, (constZ4.map r (iotaU U t) : ConstZ4 (fn.obj V)).e i = fn.map r ((iotaU U t).e i) :=
      fun i => rfl
    have ht : ((restrictRootsOfUnity (fn.map r).hom 2 t : (fn.obj V)ˣ) : fn.obj V) =
      fn.map r ((t : (fn.obj U)ˣ) : fn.obj U) := rfl
    apply ext4
    · rw [key, iota0, iota0, map_mul, hf_map, map_add, map_one, ht]
    · rw [key, iota1, iota1, map_zero]
    · rw [key, iota2, iota2, map_mul, hf_map, map_sub, map_one, ht]
    · rw [key, iota3, iota3, map_zero]

lemma iota_act' (U : (Over SpecR)ᵒᵖ) (t : rootsOfUnity 2 (fn.obj U)) (z : fn.obj U) :
    ((iotaU U t).e 0 - (iotaU U t).e 1 + (iotaU U t).e 2 - (iotaU U t).e 3) * z = z := by
  rw [iota0, iota1, iota2, iota3]
  linear_combination z * hf_spec U

lemma iota_act (U : (Over SpecR)ᵒᵖ) (t : (mu 2).obj U) (z : rootsNegOne.obj U) :
    actZ4.act (iota.app U t) z = z :=
  Subtype.ext (iota_act' U t z.1)

lemma iota_surj (U : (Over SpecR)ᵒᵖ) (g : constZ4.obj U) (z : rootsNegOne.obj U)
    (h : actZ4.act g z = z) : ∃ t, iota.app U t = g := by
  have h1 : ((ConstZ4.e g 0) - (ConstZ4.e g 1) + (ConstZ4.e g 2) - (ConstZ4.e g 3)) * z.1 = z.1 :=
    congrArg Subtype.val h
  have hz := root_mul z
  have hs := sum4 (A := fn.obj U) g
  have hh := hf_spec U
  have e13 : ConstZ4.e g 1 + ConstZ4.e g 3 = 0 := by
    linear_combination (-(ConstZ4.e g 1 + ConstZ4.e g 3)) * hh + hf U * hs + hf U * z.1 * h1 -
      hf U * ((ConstZ4.e g 0) - (ConstZ4.e g 1) + (ConstZ4.e g 2) - (ConstZ4.e g 3) - 1) * hz
  have e1 : ConstZ4.e g 1 = 0 := by
    have i1 := ident_sq (A := fn.obj U) g 1
    have o := ConstZ4.orth (A := fn.obj U) g 1 3 (by decide)
    linear_combination (ConstZ4.e g 1) * e13 - i1 - o
  have e3 : ConstZ4.e g 3 = 0 := by linear_combination e13 - e1
  have i0 := ident_sq (A := fn.obj U) g 0
  have i2 := ident_sq (A := fn.obj U) g 2
  have o := ConstZ4.orth (A := fn.obj U) g 0 2 (by decide)
  have hsq : (ConstZ4.e g 0 - ConstZ4.e g 2) ^ 2 = 1 := by
    linear_combination i0 + i2 - 2 * o + hs - e13
  refine ⟨rootsOfUnity.mkOfPowEq _ hsq, ?_⟩
  change iotaU U _ = g
  have ht := rootsOfUnity.coe_mkOfPowEq hsq
  apply ext4 (A := fn.obj U)
  · rw [iota0, ht]
    linear_combination (ConstZ4.e g 0) * hh - hf U * hs + hf U * e13
  · rw [iota1, e1]
  · rw [iota2, ht]
    linear_combination (ConstZ4.e g 2) * hh - hf U * hs + hf U * e13
  · rw [iota3, e3]

lemma iota_inj (U : (Over SpecR)ᵒᵖ) : Function.Injective (iota.app U) := by
  intro (s : rootsOfUnity 2 (fn.obj U)) (t : rootsOfUnity 2 (fn.obj U)) h
  have h0 : iotaU U s = iotaU U t := h
  have h1 : (iotaU U s).e 0 = (iotaU U t).e 0 := by rw [h0]
  rw [iota0, iota0] at h1
  have hh := hf_spec U
  apply Subtype.ext
  apply Units.ext
  linear_combination 2 * h1 - (((s : (fn.obj U)ˣ) : fn.obj U) - ((t : (fn.obj U)ˣ) : fn.obj U)) * hh

/-- `Spec ℝ[x]/(x²+1)` as a torsor under `μ_2`. -/
noncomputable def y0 : QuotObj etR actMu2 where
  base := baseR
  P := rootsNegOne
  isSheaf := sheafRoots
  action := actMu2
  π {U} _ := termR.from U.unop
  π_map _ _ := termR.hom_ext _ _
  π_act _ _ := rfl
  simply_transitive {U} p q _ := by
    have hp := root_mul p
    have hq := root_mul q
    have hsq : (-(p.1 * q.1)) ^ 2 = 1 := by
      linear_combination (q.1 * q.1) * hp - hq
    refine ⟨rootsOfUnity.mkOfPowEq _ hsq, Subtype.ext ?_,
      fun (g : rootsOfUnity 2 (fn.obj U)) hg => ?_⟩
    · change ((rootsOfUnity.mkOfPowEq _ hsq : (fn.obj U)ˣ) : fn.obj U) * p.1 = q.1
      rw [rootsOfUnity.coe_mkOfPowEq]
      linear_combination (-q.1) * hp
    · apply Subtype.ext
      apply Units.ext
      rw [rootsOfUnity.coe_mkOfPowEq]
      have h1 : ((g : (fn.obj U)ˣ) : fn.obj U) * p.1 = q.1 :=
        congrArg Subtype.val hg
      linear_combination (-p.1) * h1 + ((g : (fn.obj U)ˣ) : fn.obj U) * hp
  locally_nonempty := by
    obtain ⟨S, hS, h⟩ := roots_loc baseR
    exact ⟨S, hS, fun V v hv => by
      obtain ⟨z⟩ := h v hv
      exact ⟨z, termR.hom_ext _ _⟩⟩
  f := 𝟙 _
  f_act _ _ := rfl

/-- Complex conjugation on `Spec ℂ`. -/
noncomputable def conjC : baseC ⟶ baseC :=
  Over.homMk (Spec.map (CommRingCat.ofHom (starRingEnd ℂ))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp)

lemma conj_conj : conjC ≫ conjC = 𝟙 baseC := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  ext x
  simp

lemma fn_conj (z : fn.obj (op baseC)) : fnC.hom (fn.map conjC.op z) = starRingEnd ℂ (fnC.hom z) := by
  have := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (starRingEnd ℂ))
  exact congrArg (fun f => f.hom z) this

lemma point_over_C (x : QuotObj etR actZ4) (t : baseC ⟶ x.base) (hb : x.base = baseR) :
    Nonempty (x.P.obj (op baseC)) := by
  obtain ⟨S, hS, hloc⟩ := x.locally_nonempty
  have hS' : Sieve.overEquiv x.base S ∈ Scheme.etaleTopology.{0} x.base.left :=
    (GrothendieckTopology.mem_over_iff _ _).1 hS
  obtain ⟨Y, g, hg, y, hy⟩ := (Scheme.geometricFiber ℂ).jointly_surjective _ hS' t.left
  rw [Sieve.overEquiv_iff] at hg
  obtain ⟨p, -⟩ := hloc _ hg
  let y' : Spec (.of ℂ) ⟶ Y := y
  have hy' : y' ≫ g = t.left := hy
  let m : baseC ⟶ Over.mk (g ≫ x.base.hom) := Over.homMk y' (by
    change y' ≫ g ≫ x.base.hom = _
    rw [← Category.assoc, hy']
    exact Over.w t)
  exact ⟨x.P.map m.op p⟩

lemma no_R (x : QuotObj etR actZ4) (hb : x.base = baseR) : False := by
  have hT : IsTerminal x.base := hb ▸ termR
  obtain ⟨p⟩ := point_over_C x (hT.from _) hb
  obtain ⟨g, hg, -⟩ := x.simply_transitive p (x.P.map conjC.op p) (hT.hom_ext _ _)
  have h1 : x.P.map conjC.op (x.P.map conjC.op p) = p := by
    rw [map_map, conj_conj]; simp
  have h2 : constZ4.map conjC.op g * g = 1 := by
    apply eq_one x (p := p)
    rw [x.action.mul_act, hg, ← x.action.map_act, hg, h1]
  have h3 : actZ4.act g (x.f.app _ p) = rootsNegOne.map conjC.op (x.f.app _ p) := by
    rw [← x.f_act, hg, natt]
  generalize x.f.app _ p = z at h3
  let E : ZMod 4 → ℂ := fun i => fnC.hom (ConstZ4.e g i)
  have hE : ∀ i, starRingEnd ℂ (E i) = E i := by
    intro i
    have i1 : E i * E i = E i := by
      simp only [E]; rw [← map_mul, ident_sq (A := fn.obj (op baseC)) g i]
    have : E i = 0 ∨ E i = 1 := by
      have : E i * (E i - 1) = 0 := by linear_combination i1
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl h
      · exact Or.inr (by linear_combination h)
    rcases this with h | h <;> rw [h] <;> simp
  have horth : ∀ i j, i ≠ j → E i * E j = 0 := by
    intro i j hij
    simp only [E]; rw [← map_mul, ConstZ4.orth (A := fn.obj (op baseC)) g i j hij, map_zero]
  have hsum : E 0 + E 1 + E 2 + E 3 = 1 := by
    have := congrArg fnC.hom (sum4 (A := fn.obj (op baseC)) g)
    simpa only [map_add, map_one] using this
  have hprod : E 0 * E 0 + E 1 * E 3 + E 2 * E 2 + E 3 * E 1 = 1 := by
    have h4 := congrArg (fun c : ConstZ4 (fn.obj (op baseC)) => fnC.hom (c.e 0)) h2
    have h5 : ((constZ4.map conjC.op g * g : constZ4.obj (op baseC)) : ConstZ4 (fn.obj (op baseC))).e 0 =
        fn.map conjC.op (ConstZ4.e g 0) * ConstZ4.e g 0 + fn.map conjC.op (ConstZ4.e g 1) * ConstZ4.e g 3 +
        fn.map conjC.op (ConstZ4.e g 2) * ConstZ4.e g 2 + fn.map conjC.op (ConstZ4.e g 3) * ConstZ4.e g 1 :=
      mul_e (A := fn.obj (op baseC)) (constZ4.map conjC.op g) g 0
    have h6 : fnC.hom ((1 : ConstZ4 (fn.obj (op baseC))).e 0) = 1 := map_one fnC.hom.hom
    have h7 := (congrArg fnC.hom h5).symm.trans (h4.trans h6)
    simp only [map_add, map_mul] at h7
    have fc : ∀ i, fnC.hom (fn.map conjC.op (ConstZ4.e g i)) = E i :=
      fun i => (fn_conj _).trans (hE i)
    rw [fc, fc, fc, fc] at h7
    exact h7
  have hz2 : fnC.hom z.1 * fnC.hom z.1 = -1 := by
    rw [← map_mul, root_mul z, map_neg, map_one]
  have hsign : (E 0 - E 1 + E 2 - E 3) * fnC.hom z.1 = starRingEnd ℂ (fnC.hom z.1) := by
    have h4 : (ConstZ4.e g 0 - ConstZ4.e g 1 + ConstZ4.e g 2 - ConstZ4.e g 3) * z.1 =
      fn.map conjC.op z.1 := congrArg Subtype.val h3
    have h5 := congrArg fnC.hom h4
    rw [fn_conj] at h5
    simpa only [map_mul, map_add, map_sub] using h5
  have hw : ∀ w : ℂ, w * w = -1 → starRingEnd ℂ w = -w := by
    intro w hw
    have : (w - Complex.I) * (w + Complex.I) = 0 := by
      linear_combination hw - Complex.I_mul_I
    rcases mul_eq_zero.1 this with h | h
    · have : w = Complex.I := by linear_combination h
      rw [this, Complex.conj_I]
    · have : w = -Complex.I := by linear_combination h
      rw [this, map_neg, Complex.conj_I]
  rw [hw _ hz2] at hsign
  have hs1 : E 0 - E 1 + E 2 - E 3 = -1 := by
    linear_combination (-fnC.hom z.1) * hsign + (E 0 - E 1 + E 2 - E 3 + 1) * hz2
  have o13 := horth 1 3 (by decide)
  have o02 := horth 0 2 (by decide)
  have h02 : E 0 + E 2 = 0 := by linear_combination (1 / 2 : ℂ) * hsum + (1 / 2 : ℂ) * hs1
  have : (1 : ℂ) = 0 := by
    linear_combination (E 0 + E 2) * h02 - hprod + 2 * o13 - 2 * o02
  exact one_ne_zero this

lemma fiber_triv {G : (Over SpecR)ᵒᵖ ⥤ CommGrpCat.{0}} {X : (Over SpecR)ᵒᵖ ⥤ Type}
    (hG : Presieve.IsSheaf etR (G ⋙ forget CommGrpCat)) (a : GrpAction G X) (V : Over SpecR)
    (x0 : X.obj (op V)) : Nonempty ((quotStack etR a).p.Fiber V) := ⟨⟨triv hG a x0, rfl⟩⟩

end Real2
end Pf

namespace Pf
section Literal

/-- Local connectedness is inherited through an equivalence over the base, in a form without lifts. -/
lemma wlc {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {𝒳 𝒴 : BasedCategory C}
    (F : BasedFunctor 𝒳 𝒴) (hF : F.toFunctor.IsEquivalence)
    (h : ∀ (T : C) (x y : 𝒴.p.Fiber T), ∃ S ∈ J T, ∀ ⦃V : C⦄ (v : V ⟶ T), S v →
      ∃ (z : 𝒴.obj) (φ : z ⟶ x.1) (ψ : z ⟶ y.1), 𝒴.p.IsHomLift v φ ∧ 𝒴.p.IsHomLift v ψ)
    (T : C) (x y : 𝒳.obj) (hx : 𝒳.p.obj x = T) (hy : 𝒳.p.obj y = T) :
    ∃ S ∈ J T, ∀ ⦃V : C⦄ (v : V ⟶ T), S v →
      ∃ (z : 𝒳.obj) (φ : z ⟶ x) (ψ : z ⟶ y) (k : V ⟶ 𝒳.p.obj z),
        k ≫ 𝒳.p.map φ ≫ eqToHom hx = v ∧ k ≫ 𝒳.p.map ψ ≫ eqToHom hy = v := by
  have hw : ∀ z, 𝒴.p.obj (F.toFunctor.obj z) = 𝒳.p.obj z :=
    fun z => congrArg (fun Φ => Φ.obj z) F.w
  have hm : ∀ {z z' : 𝒳.obj} (f : z ⟶ z'), 𝒳.p.map f =
      eqToHom (hw z).symm ≫ 𝒴.p.map (F.toFunctor.map f) ≫ eqToHom (hw z') :=
    fun f => Functor.congr_hom F.w.symm f
  obtain ⟨S, hS, H⟩ := h T ⟨F.toFunctor.obj x, (hw x).trans hx⟩ ⟨F.toFunctor.obj y, (hw y).trans hy⟩
  refine ⟨S, hS, fun V v hv => ?_⟩
  obtain ⟨z, φ, ψ, h1, h2⟩ := H v hv
  let i := F.toFunctor.objObjPreimageIso z
  have hz : 𝒴.p.obj z = V := IsHomLift.domain_eq 𝒴.p v φ
  have hi : 𝒴.p.map i.inv ≫ 𝒴.p.map i.hom = 𝟙 _ := by rw [← Functor.map_comp]; simp
  refine ⟨F.toFunctor.objPreimage z, F.toFunctor.preimage (i.hom ≫ φ),
    F.toFunctor.preimage (i.hom ≫ ψ),
    eqToHom hz.symm ≫ 𝒴.p.map i.inv ≫ eqToHom (hw _), ?_, ?_⟩
  · refine Eq.trans ?_ (IsHomLift.fac 𝒴.p v φ).symm
    rw [hm, Functor.map_preimage, Functor.map_comp]
    simp [reassoc_of% hi]
  · refine Eq.trans ?_ (IsHomLift.fac 𝒴.p v ψ).symm
    rw [hm, Functor.map_preimage, Functor.map_comp]
    simp [reassoc_of% hi]

/-- The trivial torsor over `Spec ℂ` with the point `(r, i)` of `Spec ℂ[x]/(x²+1)`. -/
noncomputable def qC (r : rootsNegOne.obj (op baseC)) : QuotObj etR actMu2C :=
  triv sheafMu actMu2C (V := baseC) ((r, rootI) : rootsNegOne.obj _ × rootsNegOne.obj _)

lemma qC_f (r : rootsNegOne.obj (op baseC)) {U : (Over SpecR)ᵒᵖ} (p : (qC r).P.obj U) :
    ((qC r).f.app U p).1 = rootsNegOne.map ((qC r).π p).op r := rfl

/-- The map to `Spec ℂ` is determined by the object. -/
lemma root_eq {z : QuotObj etR actMu2C} (r r' : rootsNegOne.obj (op baseC))
    (φ : z ⟶ qC r) (ψ : z ⟶ qC r') :
    rootsNegOne.map (QuotHom.base φ).op r = rootsNegOne.map (QuotHom.base ψ).op r' := by
  have key : ∀ (s : rootsNegOne.obj (op baseC)) (χ : z ⟶ qC s) {U : (Over SpecR)ᵒᵖ}
      (p : z.P.obj U), rootsNegOne.map (z.π p ≫ QuotHom.base χ).op s = (z.f.app U p).1 := by
    intro s χ U p
    rw [← f_map χ p, qC_f, QuotHom.map_π χ p]
  obtain ⟨S, hS, h⟩ := local_pt z (𝟙 z.base)
  refine sep sheafRoots hS _ _ fun V w hw => ?_
  obtain ⟨p, hp⟩ := h V w hw
  have h1 := key r φ p
  have h2 := key r' ψ p
  rw [hp, Category.comp_id] at h1 h2
  exact (map_map (P := rootsNegOne) _ _ _).trans
    ((h1.trans h2.symm).trans (map_map (P := rootsNegOne) _ _ _).symm)

/-- The object of the literal proposal over `Spec ℂ` with the root `r`. -/
noncomputable def ptC (r : rootsNegOne.obj (op baseC)) : proposedC.obj :=
  (⟨triv sheafMu actTriv (V := baseC) PUnit.unit, qC r, Iso.refl _⟩ :
    Limits.CategoricalPullback BMu2.p (quotStack etR actMu2C).p)

lemma not_wlc (H : ∀ (x y : proposedC.obj) (hx : proposedC.p.obj x = baseC)
    (hy : proposedC.p.obj y = baseC), ∃ S ∈ etR baseC, ∀ ⦃V : Over SpecR⦄ (v : V ⟶ baseC), S v →
      ∃ (z : proposedC.obj) (φ : z ⟶ x) (ψ : z ⟶ y) (k : V ⟶ proposedC.p.obj z),
        k ≫ proposedC.p.map φ ≫ eqToHom hx = v ∧ k ≫ proposedC.p.map ψ ≫ eqToHom hy = v) :
    False := by
  let r' : rootsNegOne.obj (op baseC) := ⟨-rootI.1, by rw [neg_sq]; exact rootI.2⟩
  obtain ⟨S, hS, h⟩ := H (ptC rootI) (ptC r') rfl rfl
  have e0 : rootI = r' := by
    refine sep sheafRoots hS _ _ fun V v hv => ?_
    obtain ⟨z, φ, ψ, k, h1, h2⟩ := h v hv
    let z' : Limits.CategoricalPullback BMu2.p (quotStack etR actMu2C).p := z
    have aux : ∀ (s : rootsNegOne.obj (op baseC)) (χ : z ⟶ ptC s),
        k ≫ proposedC.p.map χ ≫ 𝟙 _ = v →
        ∃ χ' : z'.snd ⟶ qC s, (k ≫ z'.iso.hom) ≫ QuotHom.base χ' = v := by
      intro s χ hχ
      let χ0 : z' ⟶ (ptC s : Limits.CategoricalPullback BMu2.p (quotStack etR actMu2C).p) := χ
      refine ⟨χ0.snd, ?_⟩
      have hw := χ0.w
      have hw' : BMu2.p.map χ0.fst ≫ 𝟙 _ = z'.iso.hom ≫ QuotHom.base χ0.snd := hw
      have e1 := congrArg (fun t => (show V ⟶ BMu2.p.obj z'.fst from k) ≫ t) hw'
      exact (Category.assoc _ _ _).trans (e1.symm.trans hχ)
    obtain ⟨φ', e1⟩ := aux _ φ h1
    obtain ⟨ψ', e2⟩ := aux _ ψ h2
    have e := congrArg (rootsNegOne.map (k ≫ z'.iso.hom).op) (root_eq rootI r' φ' ψ')
    have e3 := (map_map (P := rootsNegOne) _ _ _).symm.trans
      (e.trans (map_map (P := rootsNegOne) _ _ _))
    rw [e1, e2] at e3
    exact e3
  have e4 : fnC.hom rootI.1 = fnC.hom (-rootI.1) := congrArg (fun t => fnC.hom t.1) e0
  have e5 : fnC.hom rootI.1 = Complex.I := by
    change fnC.hom (fnC.inv Complex.I) = _
    simp
  rw [map_neg, e5] at e4
  have e6 := congrArg Complex.im e4
  rw [Complex.neg_im, Complex.I_im] at e6
  norm_num at e6

lemma literal : ¬ IsGerbe etR proposedC ∧
    ¬ ∃ F : BasedFunctor proposedC gerbeX, F.toFunctor.IsEquivalence := by
  constructor
  · intro h
    exact not_wlc (wlc (J := etR) ({ toFunctor := 𝟭 _, w := rfl } : BasedFunctor proposedC proposedC)
      (inferInstanceAs (𝟭 _).IsEquivalence) h.locally_connected baseC)
  · rintro ⟨F, hF⟩
    exact not_wlc (wlc (J := etR) F hF
      (isGerbe sheafZ4 sheafRoots roots_loc roots_trans).locally_connected baseC)

end Literal
end Pf

theorem Pf.final :
    (IsGerbe etR BMu2 ∧ Nonempty (Banding BMu2 (mu 2)) ∧ Nonempty (BMu2.p.Fiber baseR)) ∧
    (IsGerbe etR gerbeX ∧ Nonempty (Banding gerbeX (mu 2)) ∧
      Nonempty (gerbeX.p.Fiber baseC) ∧ IsEmpty (gerbeX.p.Fiber baseR)) ∧
    IsEmpty (BasedFunctor BMu2 gerbeX) ∧
    (¬ IsGerbe etR proposedC ∧ ¬ ∃ F : BasedFunctor proposedC gerbeX, F.toFunctor.IsEquivalence) ∧
    (∃ F : BasedFunctor proposed BMu2, F.toFunctor.IsEquivalence) ∧
    IsEmpty (BasedFunctor proposed gerbeX) := by
  have hno : ∀ x : gerbeX.obj, gerbeX.p.obj x = baseR → False := fun x h => Pf.no_R x h
  have hpt : Nonempty (BMu2.p.Fiber baseR) := Pf.fiber_triv Pf.sheafMu actTriv baseR PUnit.unit
  have hE : (quotStack etR actMu2).p.IsEquivalence :=
    Pf.equiv_of_torsor Pf.y0 Pf.termR (fun U => Function.bijective_id)
  have hempty : ∀ 𝒴 : BasedCategory (Over SpecR), Nonempty (𝒴.p.Fiber baseR) →
      IsEmpty (BasedFunctor 𝒴 gerbeX) := by
    rintro 𝒴 ⟨y⟩
    refine ⟨fun F => hno (F.obj y.1) ?_⟩
    exact (congrArg (fun Φ => Φ.obj y.1) F.w).trans y.2
  refine ⟨⟨?_, ?_, hpt⟩, ⟨?_, ?_, ?_, ⟨fun x => hno x.1 x.2⟩⟩, hempty _ hpt, Pf.literal, ?_, hempty _ ?_⟩
  · exact Pf.isGerbe Pf.sheafMu Pf.sheafPt
      (fun T => ⟨⊤, etR.top_mem _, fun _ _ _ => ⟨PUnit.unit⟩⟩) (fun _ _ _ => ⟨1, rfl⟩)
  · exact Pf.banding Pf.sheafMu (𝟙 _) (fun _ _ _ => rfl) (fun _ g _ _ => ⟨g, rfl⟩)
      (fun _ _ _ h => h)
  · exact Pf.isGerbe Pf.sheafZ4 Pf.sheafRoots Pf.roots_loc Pf.roots_trans
  · exact Pf.banding Pf.sheafMu Pf.iota Pf.iota_act Pf.iota_surj Pf.iota_inj
  · exact Pf.fiber_triv Pf.sheafZ4 actZ4 baseC Pf.rootI
  · exact ⟨{ toFunctor := Limits.CategoricalPullback.π₁ _ _, w := rfl }, Pf.pi1_equiv _ _⟩
  · obtain ⟨b⟩ := hpt
    obtain ⟨y⟩ : Nonempty ((quotStack etR actMu2).p.Fiber baseR) := ⟨⟨Pf.y0, rfl⟩⟩
    exact ⟨⟨⟨b.1, y.1, eqToIso (b.2.trans y.2.symm)⟩, b.2⟩⟩

end OMA.S_mo_479387_c2

theorem OMA.solution : type_of% @OMA.S_mo_479387_c2.main := by
  exact OMA.S_mo_479387_c2.Pf.final
