import OMAStatements.S_mo_127561_c2
import Mathlib

/-!
Proof of mo-127561-c2. Source of the candidate: the second answer of https://mathoverflow.net/questions/127561 (answer
128193), which proposes the part of Sd X that avoids A without proving that it works. The argument below is our own; the
first half is in the spirit of the theorem of Fritsch and Puppe that |Sd X| and |X| are homeomorphic.

Plan.
1. Points of |X| are written pt x t, points of |Sd X| are written pt (q x s) t, where x is an n-simplex of X, s is a chain of
   nonempty subsets of {0,...,n} and t is a point of a simplex.
2. For an n-simplex x and nonempty F, G with F in G, the face of x on G is degenerate along classes of vertices (Eilenberg
   and Zilber); b x F G is the barycenter of the smallest vertices of F in each class that F meets. It is natural in x. Put
   H x s t = sum over a, c of t_a t_c b x (s_a) (s_a union s_c). Then pt (q x s) t maps to pt x (H x s t): a well defined
   continuous map from |Sd X| to |X|. On each simplex it is onto (peel off the top set), and its fibres are single points of
   |Sd X| (for x nondegenerate the weights are recovered from the largest set down). So it is a homeomorphism, and it
   matches |Sd A| with |A|.
3. Sd A is full in Sd X, so dropping the coordinates at the vertices in Sd A and rescaling is a deformation retraction of
   |Sd X| minus |Sd A| onto the realization of the part that avoids A.
4. If X is finite, Sd X is covered by finitely many subdivided simplices, hence finite.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace W
noncomputable section
abbrev D (n : ℕ) : Type := stdSimplex ℝ (Fin (n+1))

def pt {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (t : D n) : SSet.toTop.obj X :=
  TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x) t

lemma pt_cont {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) : Continuous (pt x) :=
  (TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x)).continuous

lemma pt_map {X : SSet.{u}} {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : D m) :
    pt (X.map f.op x) t = pt x (stdSimplex.map f t) := by
  unfold pt
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) x
  have h2 : (sSetTopAdj.unit.app X).app (op ⦋m⦌) (X.map f.op x) =
    (TopCat.toSSet.obj (SSet.toTop.obj X)).map f.op ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x) := h
  rw [h2]
  rfl

lemma pt_nat {X Y : SSet.{u}} (g : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) (t : D n) :
    SSet.toTop.map g (pt x t) = pt (g.app _ x) t := by
  unfold pt
  have h := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋n⦌)) (sSetTopAdj.unit.naturality g)) x
  have h2 : (sSetTopAdj.unit.app Y).app (op ⦋n⦌) (g.app _ x) =
    (TopCat.toSSet.map (SSet.toTop.map g)).app _ ((sSetTopAdj.unit.app X).app (op ⦋n⦌) x) := h
  rw [h2]
  rfl

lemma lift {X : SSet.{u}} {Z : Type u} [TopologicalSpace Z]
    (φ : ∀ n : ℕ, X _⦋n⦌ → C(D n, Z))
    (h : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : D m),
      φ m (X.map f.op x) t = φ n x (stdSimplex.map f t)) :
    ∃ F : C(SSet.toTop.obj X, Z), ∀ (n : ℕ) (x : X _⦋n⦌) (t : D n), F (pt x t) = φ n x t := by
  let g : X ⟶ TopCat.toSSet.obj (TopCat.of Z) :=
    { app := fun n => TypeCat.ofHom (fun x => (TopCat.toSSetObjEquiv (TopCat.of Z) n).symm (φ n.unop.len x))
      naturality := by
        rintro ⟨n⟩ ⟨m⟩ ⟨f⟩
        induction n using SimplexCategory.rec with | _ n
        induction m using SimplexCategory.rec with | _ m
        ext x
        apply (TopCat.toSSetObjEquiv (TopCat.of Z) _).injective
        ext t
        exact h m n f x t }
  refine ⟨((sSetTopAdj.homEquiv X (TopCat.of Z)).symm g).hom, fun n x t => ?_⟩
  have h1 := (sSetTopAdj.homEquiv X (TopCat.of Z)).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at h1
  have h2 := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋n⦌)) h1) x
  have h3 := congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of Z) (op ⦋n⦌) z t) h2
  exact h3

lemma hom_ext {X : SSet.{u}} {Z : Type u} [TopologicalSpace Z] (F G : C(SSet.toTop.obj X, Z))
    (h : ∀ (n : ℕ) (x : X _⦋n⦌) (t : D n), F (pt x t) = G (pt x t)) : F = G := by
  have : (TopCat.ofHom F : SSet.toTop.obj X ⟶ TopCat.of Z) = TopCat.ofHom G := by
    apply (sSetTopAdj.homEquiv X (TopCat.of Z)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    ext ⟨n⟩ x
    induction n using SimplexCategory.rec with | _ n
    apply (TopCat.toSSetObjEquiv (TopCat.of Z) _).injective
    ext t
    exact h n x t
  exact congrArg TopCat.Hom.hom this

lemma pt_surj {X : SSet.{u}} (p : SSet.toTop.obj X) : ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), pt x t = p := by
  let S : Set (SSet.toTop.obj X) := {p | ∃ (n : ℕ) (x : X _⦋n⦌) (t : D n), pt x t = p}
  obtain ⟨F, hF⟩ := lift (X := X) (Z := S) (fun n x => ⟨fun t => ⟨pt x t, n, x, t, rfl⟩,
    (pt_cont x).subtype_mk _⟩) (fun m n f x t => Subtype.ext (pt_map f x t))
  have : (⟨Subtype.val, continuous_subtype_val⟩ : C(S, SSet.toTop.obj X)).comp F = ContinuousMap.id _ := by
    apply hom_ext
    intro n x t
    simp [hF]
  have h2 := DFunLike.congr_fun this p
  have h3 := (F p).2
  have h4 : (F p).1 = p := h2
  rw [h4] at h3
  exact h3

lemma isOpen_of {X : SSet.{u}} (U : Set (SSet.toTop.obj X))
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), IsOpen ((pt x) ⁻¹' U)) : IsOpen U := by
  obtain ⟨F, hF⟩ := lift (X := X) (Z := ULift.{u} Prop) (fun n x => ⟨fun t => ⟨pt x t ∈ U⟩,
    continuous_uliftUp.comp (continuous_Prop.2 (h n x))⟩) (fun m n f x t => by
      simp only [ContinuousMap.coe_mk]; rw [pt_map])
  have : U = {p | (F p).down} := by
    ext p
    obtain ⟨n, x, t, rfl⟩ := pt_surj p
    simp [hF]
  rw [this]
  exact continuous_Prop.1 (continuous_uliftDown.comp F.continuous)

/-- discontinuous lift -/
lemma liftSet {X : SSet.{u}} {Z : Type u}
    (φ : ∀ n : ℕ, X _⦋n⦌ → D n → Z)
    (h : ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (t : D m),
      φ m (X.map f.op x) t = φ n x (stdSimplex.map f t)) :
    ∃ F : SSet.toTop.obj X → Z, ∀ (n : ℕ) (x : X _⦋n⦌) (t : D n), F (pt x t) = φ n x t := by
  let _ : TopologicalSpace Z := ⊤
  obtain ⟨F, hF⟩ := lift (X := X) (Z := Z) (fun n x => ⟨φ n x, continuous_top⟩) h
  exact ⟨F, hF⟩

/-! sd -/
abbrev Sd (n k : ℕ) := (SimplexCategory.sd.{u}.obj ⦋n⦌) _⦋k⦌

open PartialOrder in
def vs {n k : ℕ} (σ : Sd.{u} n k) (i : Fin (k+1)) : Finset (Fin (n+1)) :=
  (NonemptyFiniteChains.finset (X := ULift.{u} (Fin (n+1))) ((show Fin (k+1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from σ).obj i)).map
    Equiv.ulift.toEmbedding

lemma vs_ne {n k : ℕ} (σ : Sd.{u} n k) (i : Fin (k+1)) : (vs σ i).Nonempty := by
  unfold vs; simp

lemma vs_mono {n k : ℕ} (σ : Sd.{u} n k) : Monotone (vs σ) := by
  intro i j h
  unfold vs
  apply Finset.map_subset_map.2
  exact leOfHom ((show Fin (k+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from σ).map (homOfLE h))

lemma vs_ext {n k : ℕ} (σ τ : Sd.{u} n k) (h : ∀ i, vs σ i = vs τ i) : σ = τ := by
  refine CategoryTheory.Functor.ext (F := (show Fin (k+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from σ))
    (G := (show Fin (k+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from τ)) (fun i => ?_) (fun _ _ _ => Subsingleton.elim _ _)
  apply PartialOrder.NonemptyFiniteChains.ext
  exact Finset.map_injective _ (h i)

lemma vs_mk {n k : ℕ} (f : Fin (k+1) → Finset (Fin (n+1))) (hf : Monotone f) (h0 : ∀ i, (f i).Nonempty) :
    ∃ σ : Sd.{u} n k, ∀ i, vs σ i = f i := by
  let g : Fin (k+1) → PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) := fun i =>
    { finset := (f i).map Equiv.ulift.symm.toEmbedding
      nonempty := by simpa using h0 i
      comparable := fun a b => le_total a.1 b.1 }
  have hg : Monotone g := fun i j h => Finset.map_subset_map.2 (hf h)
  refine ⟨(hg.functor : Fin (k+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1)))), fun i => ?_⟩
  change ((f i).map Equiv.ulift.symm.toEmbedding).map Equiv.ulift.toEmbedding = f i
  ext a
  simp

lemma vs_mapk {n k l : ℕ} (σ : Sd.{u} n k) (a : ⦋l⦌ ⟶ ⦋k⦌) (i : Fin (l+1)) :
    vs ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ : Sd.{u} n l) i = vs σ (a i) := rfl

lemma vs_mapn {n m k : ℕ} (σ : Sd.{u} m k) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (k+1)) :
    vs ((SimplexCategory.sd.{u}.map θ).app _ σ : Sd.{u} n k) i = (vs σ i).image θ := by
  ext a
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨c, hc, rfl⟩ := (PartialOrder.NonemptyFiniteChains.mem_map_iff _ _ _).1 hb
    exact Finset.mem_image.2 ⟨c.down, Finset.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 hb
    exact Finset.mem_map.2 ⟨ULift.up (θ c.down), (PartialOrder.NonemptyFiniteChains.mem_map_iff _ _ _).2 ⟨c, hc, rfl⟩, rfl⟩

def qh {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) : SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ SSet.sd.obj X :=
  ((SSet.sdExAdjunction.unit.app X).app (op ⦋n⦌) x).down

def q {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) : (SSet.sd.obj X) _⦋k⦌ := (qh x).app _ σ

lemma q_mapk {X : SSet.{u}} {n k l : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (a : ⦋l⦌ ⟶ ⦋k⦌) :
    (SSet.sd.obj X).map a.op (q x σ) = q x ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ) :=
  (ConcreteCategory.congr_hom ((qh x).naturality a.op) σ).symm

lemma qh_mapn {X : SSet.{u}} {n m : ℕ} (x : X _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    qh (X.map θ.op x) = SimplexCategory.sd.{u}.map θ ≫ qh x := by
  unfold qh
  have h := ConcreteCategory.congr_hom ((SSet.sdExAdjunction.unit.app X).naturality θ.op) x
  have h2 : (SSet.sdExAdjunction.unit.app X).app (op ⦋m⦌) (X.map θ.op x) =
    (SSet.ex.obj (SSet.sd.obj X)).map θ.op ((SSet.sdExAdjunction.unit.app X).app (op ⦋n⦌) x) := h
  rw [h2]
  rfl

lemma q_mapn {X : SSet.{u}} {n m k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} m k) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    q (X.map θ.op x) σ = q x ((SimplexCategory.sd.{u}.map θ).app _ σ) := by
  unfold q
  rw [qh_mapn]; rfl

lemma q_nat {X Y : SSet.{u}} (g : X ⟶ Y) {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) :
    (SSet.sd.map g).app _ (q x σ) = q (g.app _ x) σ := by
  unfold q qh
  have h := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋n⦌)) (SSet.sdExAdjunction.unit.naturality g)) x
  have h2 : (SSet.sdExAdjunction.unit.app Y).app (op ⦋n⦌) (g.app _ x) =
    (SSet.ex.map (SSet.sd.map g)).app _ ((SSet.sdExAdjunction.unit.app X).app (op ⦋n⦌) x) := h
  rw [h2]
  rfl

def rngS (X : SSet.{u}) : (SSet.sd.obj X).Subcomplex where
  obj k := {w | ∃ (n : ℕ) (x : X _⦋n⦌) (σ : Sd.{u} n k.unop.len), q x σ = w}
  map := by
    rintro ⟨k⟩ ⟨l⟩ ⟨a⟩
    induction k using SimplexCategory.rec with | _ k
    induction l using SimplexCategory.rec with | _ l
    rintro _ ⟨n, x, σ, rfl⟩
    exact ⟨n, x, _, (q_mapk x σ a).symm⟩

lemma sd_lift {X Z : SSet.{u}} (φ : ∀ n : ℕ, X _⦋n⦌ → (SimplexCategory.sd.{u}.obj ⦋n⦌ ⟶ Z))
    (h : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌), φ m (X.map θ.op x) = SimplexCategory.sd.{u}.map θ ≫ φ n x) :
    ∃ F : SSet.sd.obj X ⟶ Z, ∀ (n : ℕ) (x : X _⦋n⦌), qh x ≫ F = φ n x := by
  let g : X ⟶ SSet.ex.obj Z :=
    { app := fun n => TypeCat.ofHom (fun x => ULift.up (φ n.unop.len x))
      naturality := by
        rintro ⟨n⟩ ⟨m⟩ ⟨f⟩
        induction n using SimplexCategory.rec with | _ n
        induction m using SimplexCategory.rec with | _ m
        ext x
        exact congrArg ULift.up (h m n f x) }
  refine ⟨(SSet.sdExAdjunction.homEquiv X Z).symm g, fun n x => ?_⟩
  have h1 := (SSet.sdExAdjunction.homEquiv X Z).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at h1
  have h2 := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋n⦌)) h1) x
  exact congrArg ULift.down h2

lemma sd_hom_ext {X Z : SSet.{u}} (F G : SSet.sd.obj X ⟶ Z)
    (h : ∀ (n : ℕ) (x : X _⦋n⦌), qh x ≫ F = qh x ≫ G) : F = G := by
  apply (SSet.sdExAdjunction.homEquiv X Z).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with | _ n
  exact congrArg ULift.up (h n x)

lemma q_surj {X : SSet.{u}} {k : ℕ} (w : (SSet.sd.obj X) _⦋k⦌) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (σ : Sd.{u} n k), q x σ = w := by
  obtain ⟨F, hF⟩ := sd_lift (X := X) (Z := (rngS X : SSet.{u})) (fun n x =>
    { app := fun k => TypeCat.ofHom (fun σ => ⟨(qh x).app _ σ, n, x, σ, rfl⟩)
      naturality := by
        intro k l a
        ext σ
        apply Subtype.ext
        have h := ConcreteCategory.congr_hom ((qh x).naturality a) σ
        exact h }) (by
      intro m n θ x
      ext k σ
      apply Subtype.ext
      exact ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z k) (qh_mapn x θ)) σ)
  have h1 : F ≫ (rngS X).ι = 𝟙 _ := by
    apply sd_hom_ext
    intro n x
    rw [← Category.assoc, hF]
    rfl
  have h2 := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋k⦌)) h1) w
  have h3 := (F.app _ w).2
  have h4 : (F.app _ w).1 = w := h2
  rw [h4] at h3
  exact h3

lemma liftSd {X : SSet.{u}} {Z : Type u} [TopologicalSpace Z]
    (φ : ∀ (n : ℕ) (_ : X _⦋n⦌) (k : ℕ) (_ : Sd.{u} n k), C(D k, Z))
    (hn : ∀ (m n : ℕ) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) (k : ℕ) (σ : Sd.{u} m k) (t : D k),
      φ m (X.map θ.op x) k σ t = φ n x k ((SimplexCategory.sd.{u}.map θ).app _ σ) t)
    (hk : ∀ (n : ℕ) (x : X _⦋n⦌) (k l : ℕ) (a : ⦋l⦌ ⟶ ⦋k⦌) (σ : Sd.{u} n k) (t : D l),
      φ n x l ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ) t = φ n x k σ (stdSimplex.map a t)) :
    ∃ F : C(SSet.toTop.obj (SSet.sd.obj X), Z), ∀ (n : ℕ) (x : X _⦋n⦌) (k : ℕ) (σ : Sd.{u} n k) (t : D k),
      F (pt (q x σ) t) = φ n x k σ t := by
  obtain ⟨G, hG⟩ := sd_lift (X := X) (Z := TopCat.toSSet.obj (TopCat.of Z)) (fun n x =>
    { app := fun k => TypeCat.ofHom (fun σ => (TopCat.toSSetObjEquiv (TopCat.of Z) k).symm (φ n x k.unop.len σ))
      naturality := by
        rintro ⟨k⟩ ⟨l⟩ ⟨a⟩
        induction k using SimplexCategory.rec with | _ k
        induction l using SimplexCategory.rec with | _ l
        ext σ
        apply (TopCat.toSSetObjEquiv (TopCat.of Z) _).injective
        ext t
        exact hk n x k l a σ t }) (by
      intro m n θ x
      ext ⟨k⟩ σ
      induction k using SimplexCategory.rec with | _ k
      apply (TopCat.toSSetObjEquiv (TopCat.of Z) _).injective
      ext t
      exact hn m n θ x k σ t)
  obtain ⟨F, hF⟩ := lift (X := SSet.sd.obj X) (Z := Z)
    (fun k w => TopCat.toSSetObjEquiv (TopCat.of Z) (op ⦋k⦌) (G.app _ w)) (by
      intro l k a w t
      have h := ConcreteCategory.congr_hom (G.naturality a.op) w
      have h2 : G.app (op ⦋l⦌) ((SSet.sd.obj X).map a.op w) =
        (TopCat.toSSet.obj (TopCat.of Z)).map a.op (G.app (op ⦋k⦌) w) := h
      rw [h2]; rfl)
  refine ⟨F, fun n x k σ t => ?_⟩
  rw [hF]
  have h2 := ConcreteCategory.congr_hom (congrArg (fun z => NatTrans.app z (op ⦋k⦌)) (hG n x)) σ
  exact congrArg (fun z => TopCat.toSSetObjEquiv (TopCat.of Z) (op ⦋k⦌) z t) h2

lemma ptq_surj {X : SSet.{u}} (p : SSet.toTop.obj (SSet.sd.obj X)) :
    ∃ (n : ℕ) (x : X _⦋n⦌) (k : ℕ) (σ : Sd.{u} n k) (t : D k), pt (q x σ) t = p := by
  obtain ⟨k, w, t, rfl⟩ := pt_surj p
  obtain ⟨n, x, σ, rfl⟩ := q_surj w
  exact ⟨n, x, k, σ, t, rfl⟩
end
end W

namespace W
noncomputable section
open Classical in
lemma map_apply' {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : D m) (j : Fin (n+1)) :
    (stdSimplex.map f t) j = ∑ i with f i = j, t i := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]

lemma sum_map {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : D m) (g : Fin (n+1) → ℝ) :
    ∑ j, (stdSimplex.map f t) j * g j = ∑ i, t i * g (f i) := by
  classical
  simp_rw [map_apply', Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr (by congr) fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

def supp {n : ℕ} (t : D n) : Finset (Fin (n+1)) := Finset.univ.filter (fun i => 0 < t i)

lemma mem_supp {n : ℕ} (t : D n) (i : Fin (n+1)) : i ∈ supp t ↔ 0 < t i := by simp [supp]

lemma not_mem_supp {n : ℕ} (t : D n) (i : Fin (n+1)) : i ∉ supp t ↔ t i = 0 := by
  rw [mem_supp, not_lt]; exact ⟨fun h => le_antisymm h (t.2.1 i), fun h => h.le⟩

lemma supp_map {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (t : D m) :
    supp (stdSimplex.map f t) = (supp t).image f := by
  classical
  ext j
  have h0 := Finset.sum_pos_iff_of_nonneg (s := Finset.univ.filter (fun i => f i = j)) (f := fun i => t i) (fun i _ => t.2.1 i)
  rw [mem_supp, map_apply']
  refine h0.trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_supp]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩

lemma supp_ne {n : ℕ} (t : D n) : (supp t).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 : ∑ i, t i = 1 := t.2.2
  rw [Finset.sum_eq_zero (fun i _ => (not_mem_supp t i).1 (by rw [h]; simp))] at h1
  exact zero_ne_one h1

lemma factorG {P : Type*} [PartialOrder P] {k m : ℕ} (f : Fin (k+1) → P) (g : Fin (m+1) → P)
    (hf : Monotone f) (hg : Monotone g) (h : ∀ i, ∃ j, g j = f i) :
    ∃ γ : ⦋k⦌ ⟶ ⦋m⦌, ∀ i, f i = g (γ i) := by
  classical
  let S : Fin (k+1) → Finset (Fin (m+1)) := fun i => Finset.univ.filter (fun j => g j = f i)
  have hS : ∀ i, (S i).Nonempty := fun i => by obtain ⟨j, hj⟩ := h i; exact ⟨j, by simp [S, hj]⟩
  let γ : Fin (k+1) → Fin (m+1) := fun i => (S i).min' (hS i)
  have hγ : ∀ i, g (γ i) = f i := fun i => (Finset.mem_filter.1 ((S i).min'_mem (hS i))).2
  have hm : Monotone γ := by
    intro i i' hi
    rcases (hf hi).eq_or_lt with h1 | h1
    · have : S i = S i' := by simp only [S, h1]
      simp only [γ, this, le_refl]
    · by_contra h2
      push Not at h2
      have := hg h2.le
      rw [hγ, hγ] at this
      exact absurd (lt_of_lt_of_le h1 this) (lt_irrefl _)
  exact ⟨SimplexCategory.mkHom ⟨γ, hm⟩, fun i => (hγ i).symm⟩

lemma hom_ext' {m n : ℕ} (α β : ⦋m⦌ ⟶ ⦋n⦌) (h : ∀ i, α i = β i) : α = β := by
  ext i : 3; exact h i

lemma factor {k m n : ℕ} (α : ⦋k⦌ ⟶ ⦋n⦌) (β : ⦋m⦌ ⟶ ⦋n⦌) (h : ∀ i, ∃ j, β j = α i) :
    ∃ γ : ⦋k⦌ ⟶ ⦋m⦌, α = γ ≫ β := by
  obtain ⟨γ, hγ⟩ := factorG (fun i => α i) (fun i => β i) α.toOrderHom.monotone β.toOrderHom.monotone h
  exact ⟨γ, hom_ext' _ _ hγ⟩

lemma exists_inj {n : ℕ} (F : Finset (Fin (n+1))) (hF : F.Nonempty) :
    ∃ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌), Function.Injective α ∧ ∀ i, i ∈ F ↔ ∃ j, α j = i := by
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by have := hF.card_pos; omega⟩
  refine ⟨m, SimplexCategory.mkHom (F.orderEmbOfFin hm).toOrderHom, (F.orderEmbOfFin hm).injective, fun i => ?_⟩
  have := F.range_orderEmbOfFin hm
  rw [← Finset.mem_coe, ← this]
  rfl

structure Dat {X : SSet.{u}} {n m l : ℕ} (x : X _⦋n⦌) (F : Finset (Fin (n+1))) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋m⦌ ⟶ ⦋l⦌) : Prop where
  ran : ∀ i, i ∈ F ↔ ∃ j, α j = i
  surj : Function.Surjective s
  ex : ∃ y ∈ X.nonDegenerate l, X.map α.op x = X.map s.op y

lemma epi_of {m l : ℕ} (s : ⦋m⦌ ⟶ ⦋l⦌) (h : Function.Surjective s) : Epi s :=
  SimplexCategory.epi_iff_surjective.2 h

lemma ez {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) : ∃ (l : ℕ) (s : ⦋n⦌ ⟶ ⦋l⦌) (y : X _⦋l⦌), Function.Surjective s ∧ y ∈ X.nonDegenerate l ∧ x = X.map s.op y := by
  obtain ⟨l, s, hs, y, hy⟩ := X.exists_nonDegenerate x
  exact ⟨l, s, y.1, SimplexCategory.epi_iff_surjective.1 hs, y.2, hy⟩

lemma exists_dat {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F : Finset (Fin (n+1))) (hF : F.Nonempty) :
    ∃ (m l : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋m⦌ ⟶ ⦋l⦌), Function.Injective α ∧ Dat x F α s := by
  obtain ⟨m, α, h1, h2⟩ := exists_inj F hF
  obtain ⟨l, s, y, h3, h4, h5⟩ := ez (X.map α.op x)
  exact ⟨m, l, α, s, h1, h2, h3, y, h4, h5⟩

/-- uniqueness -/
lemma ez_unique {X : SSet.{u}} {n l l' : ℕ} {x : X _⦋n⦌} (s : ⦋n⦌ ⟶ ⦋l⦌) (s' : ⦋n⦌ ⟶ ⦋l'⦌)
    (hs : Function.Surjective s) (hs' : Function.Surjective s') (y : X _⦋l⦌) (y' : X _⦋l'⦌)
    (hy : y ∈ X.nonDegenerate l) (hy' : y' ∈ X.nonDegenerate l')
    (h : x = X.map s.op y) (h' : x = X.map s'.op y') : ∃ e : l = l', by subst e; exact y = y' ∧ s = s' := by
  have := epi_of s hs
  have := epi_of s' hs'
  have e := X.unique_nonDegenerate_dim x s ⟨y, hy⟩ h s' ⟨y', hy'⟩ h'
  subst e
  exact ⟨rfl, congrArg Subtype.val (X.unique_nonDegenerate_simplex x s ⟨y, hy⟩ h s' ⟨y', hy'⟩ h'),
    X.unique_nonDegenerate_map x s ⟨y, hy⟩ h s' ⟨y', hy'⟩ h'⟩

open Classical in
def cl {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F : Finset (Fin (n+1))) (i : Fin (n+1)) : ℕ :=
  if h : ∃ c : ℕ, ∃ (m l : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋m⦌ ⟶ ⦋l⦌), Function.Injective α ∧ Dat x F α s ∧
    ∃ j, α j = i ∧ (s j : ℕ) = c then h.choose else 0

lemma map_comp' {X : SSet.{u}} {k m n : ℕ} (γ : ⦋k⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    X.map (γ ≫ α).op x = X.map γ.op (X.map α.op x) := by
  rw [op_comp, Functor.map_comp]; rfl

lemma cl_spec {X : SSet.{u}} {n m l : ℕ} {x : X _⦋n⦌} {F : Finset (Fin (n+1))} {α : ⦋m⦌ ⟶ ⦋n⦌} {s : ⦋m⦌ ⟶ ⦋l⦌}
    (d : Dat x F α s) (j : Fin (m+1)) : cl x F (α j) = s j := by
  have hmem : α j ∈ F := (d.ran _).2 ⟨j, rfl⟩
  have h : ∃ c : ℕ, ∃ (m l : ℕ) (α' : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋m⦌ ⟶ ⦋l⦌), Function.Injective α' ∧ Dat x F α' s ∧
      ∃ j', α' j' = α j ∧ (s j' : ℕ) = c := by
    obtain ⟨m, l, α', s, h1, h2⟩ := exists_dat x F ⟨_, hmem⟩
    obtain ⟨j', hj'⟩ := (h2.ran _).1 hmem
    exact ⟨_, m, l, α', s, h1, h2, j', hj', rfl⟩
  unfold cl
  rw [dif_pos h]
  obtain ⟨m0, l0, α0, s0, h1, h2, j0, h3, h4⟩ := h.choose_spec
  rw [← h4]
  obtain ⟨γ, rfl⟩ := factor α α0 (fun i => (h2.ran _).1 ((d.ran _).2 ⟨i, rfl⟩))
  have hγ : Function.Surjective γ := by
    intro i
    obtain ⟨i', hi'⟩ := (d.ran (α0 i)).1 ((h2.ran _).2 ⟨i, rfl⟩)
    exact ⟨i', h1 hi'⟩
  obtain ⟨y, hy, e⟩ := d.ex
  obtain ⟨y0, hy0, e0⟩ := h2.ex
  rw [map_comp', e0, ← map_comp'] at e
  obtain ⟨e1, e2⟩ := ez_unique s (γ ≫ s0) d.surj (h2.surj.comp hγ) y y0 hy hy0 e.symm.symm rfl
  subst e1
  obtain ⟨-, e2⟩ := e2
  subst e2
  have : j0 = γ j := h1 h3
  rw [this]; rfl

lemma cl_nat {X : SSet.{u}} {n m : ℕ} (x : X _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : Finset (Fin (m+1))) (i : Fin (m+1))
    (hi : i ∈ F) : cl (X.map θ.op x) F i = cl x (F.image θ) (θ i) := by
  obtain ⟨m', l, α, s, h1, h2⟩ := exists_dat (X.map θ.op x) F ⟨i, hi⟩
  obtain ⟨j, rfl⟩ := (h2.ran i).1 hi
  rw [cl_spec h2]
  have d : Dat x (F.image θ) (α ≫ θ) s := by
    refine ⟨fun c => ?_, h2.surj, ?_⟩
    · rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨j, rfl⟩ := (h2.ran a).1 ha
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨α j, (h2.ran _).2 ⟨j, rfl⟩, rfl⟩
    · obtain ⟨y, hy, e⟩ := h2.ex
      exact ⟨y, hy, by rw [map_comp', e]⟩
  exact (cl_spec d j).symm

lemma cl_nondeg {X : SSet.{u}} {n : ℕ} (y : X _⦋n⦌) (hy : y ∈ X.nonDegenerate n) (i : Fin (n+1)) :
    cl y Finset.univ i = i := by
  have d : Dat y Finset.univ (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) := ⟨fun i => ⟨fun _ => ⟨i, rfl⟩, fun _ => Finset.mem_univ _⟩,
    fun i => ⟨i, rfl⟩, y, hy, rfl⟩
  exact cl_spec d i

open Classical in
def b {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F G : Finset (Fin (n+1))) (i : Fin (n+1)) : ℝ :=
  if i ∈ F ∧ ∀ j ∈ F, cl x G j = cl x G i → i ≤ j then ((F.image (cl x G)).card : ℝ)⁻¹ else 0

lemma b_nonneg {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F G : Finset (Fin (n+1))) (i : Fin (n+1)) : 0 ≤ b x F G i := by
  unfold b; split_ifs <;> positivity

lemma b_mem {X : SSet.{u}} {n : ℕ} {x : X _⦋n⦌} {F G : Finset (Fin (n+1))} {i : Fin (n+1)} (h : b x F G i ≠ 0) : i ∈ F := by
  unfold b at h; split_ifs at h with h1
  · exact h1.1
  · exact absurd rfl h

lemma b_pos {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F G : Finset (Fin (n+1))) (i : Fin (n+1))
    (h : i ∈ F ∧ ∀ j ∈ F, cl x G j = cl x G i → i ≤ j) : 0 < b x F G i := by
  classical
  unfold b; rw [if_pos h]
  have : (F.image (cl x G)).Nonempty := ⟨_, Finset.mem_image_of_mem _ h.1⟩
  have := this.card_pos
  positivity

lemma exists_min {n : ℕ} (F : Finset (Fin (n+1))) (f : Fin (n+1) → ℕ) (c : ℕ) (hc : c ∈ F.image f) :
    ∃ i, (i ∈ F ∧ ∀ j ∈ F, f j = f i → i ≤ j) ∧ f i = c := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
  have hne : (F.filter (fun j => f j = f a)).Nonempty := ⟨a, by simp [ha]⟩
  have h1 := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at h1
  refine ⟨_, ⟨h1.1, fun j hj hjj => Finset.min'_le _ _ ?_⟩, h1.2⟩
  rw [Finset.mem_filter]; exact ⟨hj, hjj.trans h1.2⟩

lemma b_sum {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F G : Finset (Fin (n+1))) (hF : F.Nonempty) : ∑ i, b x F G i = 1 := by
  classical
  unfold b
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter (fun i => i ∈ F ∧ ∀ j ∈ F, cl x G j = cl x G i → i ≤ j)).card = (F.image (cl x G)).card := by
    apply Finset.card_bij (fun i _ => cl x G i)
    · intro i hi; exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 hi).2.1
    · intro i hi j hj h
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := (Finset.mem_filter.1 hj).2
      exact le_antisymm (h1.2 j h2.1 h.symm) (h2.2 i h1.1 h)
    · intro c hc
      obtain ⟨i, h1, h2⟩ := exists_min F _ c hc
      exact ⟨i, by simpa using h1, h2⟩
  rw [this]
  apply mul_inv_cancel₀
  have : (F.image (cl x G)).Nonempty := hF.image _
  have := this.card_pos
  positivity

lemma b_nat {X : SSet.{u}} {n m : ℕ} (x : X _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (F G : Finset (Fin (m+1))) (hFG : F ⊆ G)
    (i : Fin (n+1)) : ∑ a with θ a = i, b (X.map θ.op x) F G a = b x (F.image θ) (G.image θ) i := by
  classical
  have him : F.image (cl (X.map θ.op x) G) = (F.image θ).image (cl x (G.image θ)) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun a ha => cl_nat x θ G a (hFG ha))
  unfold b
  rw [him]
  by_cases h : i ∈ F.image θ ∧ ∀ j ∈ F.image θ, cl x (G.image θ) j = cl x (G.image θ) i → i ≤ j
  · rw [if_pos h]
    obtain ⟨a0, ⟨h1, h2⟩, h3⟩ := exists_min F (cl (X.map θ.op x) G) (cl x (G.image θ) i) (by
      rw [him]; exact Finset.mem_image_of_mem _ h.1)
    have h4 : θ a0 = i := by
      apply le_antisymm
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h.1
        apply θ.toOrderHom.monotone
        apply h2 c hc
        rw [h3, cl_nat x θ G c (hFG hc)]
      · apply h.2 _ (Finset.mem_image_of_mem _ h1)
        rw [← h3, cl_nat x θ G a0 (hFG h1)]
    rw [Finset.sum_eq_single a0]
    · rw [if_pos ⟨h1, h2⟩]
    · intro c hc hne
      rw [if_neg]
      rintro ⟨h5, h6⟩
      have h7 : cl (X.map θ.op x) G c = cl (X.map θ.op x) G a0 := by
        rw [cl_nat x θ G c (hFG h5), cl_nat x θ G a0 (hFG h1), (Finset.mem_filter.1 hc).2, h4]
      exact hne (le_antisymm (h6 a0 h1 h7.symm) (h2 c h5 h7))
    · intro h5
      exact absurd (by simp [h4]) h5
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a ha
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have ha' := (Finset.mem_filter.1 ha).2
    subst ha'
    apply h
    refine ⟨Finset.mem_image_of_mem _ h1, fun j hj hjj => ?_⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    apply θ.toOrderHom.monotone
    apply h2 c hc
    rw [cl_nat x θ G c (hFG hc), cl_nat x θ G a (hFG h1), hjj]

/-- the map H -/
def H {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) : D n :=
  ⟨fun i => ∑ a, t a * ∑ c, t c * b x (vs σ a) (vs σ a ∪ vs σ c) i, by
    refine ⟨fun i => Finset.sum_nonneg fun a _ => mul_nonneg (t.2.1 a) (Finset.sum_nonneg fun c _ =>
      mul_nonneg (t.2.1 c) (b_nonneg _ _ _ _)), ?_⟩
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h1 : ∑ i, t i = 1 := t.2.2
    have h2 : ∀ a, ∑ i, ∑ c, t c * b x (vs σ a) (vs σ a ∪ vs σ c) i = 1 := by
      intro a
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, b_sum x _ _ (vs_ne σ a), mul_one]
      exact h1
    simp_rw [h2, mul_one]
    exact h1⟩

lemma H_apply {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) (i : Fin (n+1)) :
    H x σ t i = ∑ a, t a * ∑ c, t c * b x (vs σ a) (vs σ a ∪ vs σ c) i := rfl

lemma H_cont {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) : Continuous (H x σ) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hc : ∀ a : Fin (k+1), Continuous (fun t : D k => t a) := fun a => (continuous_apply a).comp continuous_subtype_val
  refine continuous_finsetSum _ fun a _ => (hc a).mul (continuous_finsetSum _ fun c _ => (hc c).mul continuous_const)

lemma H_natk {X : SSet.{u}} {n k l : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (a : ⦋l⦌ ⟶ ⦋k⦌) (t : D l) :
    H x ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ) t = H x σ (stdSimplex.map a t) := by
  apply stdSimplex.ext
  funext i
  rw [H_apply, H_apply, sum_map]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [sum_map]
  rfl

lemma H_natn {X : SSet.{u}} {n m k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} m k) (θ : ⦋m⦌ ⟶ ⦋n⦌) (t : D k) :
    stdSimplex.map θ (H (X.map θ.op x) σ t) = H x ((SimplexCategory.sd.{u}.map θ).app _ σ) t := by
  classical
  apply stdSimplex.ext
  funext i
  rw [map_apply', H_apply]
  simp_rw [H_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [vs_mapn, vs_mapn, ← Finset.image_union]
  convert b_nat x θ (vs σ a) (vs σ a ∪ vs σ c) Finset.subset_union_left i
end
end W

namespace W
noncomputable section

lemma H_surj_aux {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) : ∀ (N : ℕ) (F : Finset (Fin (n+1))), F.card = N → F.Nonempty →
    ∀ (V : Finset (Fin (n+1)) → Fin (n+1) → ℝ) (r : ℝ), 0 < r → (∀ G i, 0 ≤ V G i) → (∀ G i, V G i ≠ 0 → i ∈ G) →
    (∀ G : Finset (Fin (n+1)), G.Nonempty → ∑ i, V G i = 1 - r) →
    ∀ v : Fin (n+1) → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i ≠ 0 → i ∈ F) → ∑ i, v i = r →
    ∃ k : ℕ, k + 1 ≤ F.card ∧ ∃ (f : Fin (k+1) → Finset (Fin (n+1))) (t : Fin (k+1) → ℝ), Monotone f ∧
      (∀ i, (f i).Nonempty) ∧ (∀ i, f i ⊆ F) ∧ (∀ i, 0 ≤ t i) ∧ ∑ i, t i = r ∧
      ∀ i, v i = ∑ a, t a * (V (f a) i + ∑ c, t c * b x (f a) (f a ∪ f c) i) := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F hN hF V r hr hV0 hVs hV1 v hv0 hvs hv1
  let C : Fin (n+1) → ℝ := fun i => V F i + r * b x F F i
  have hC0 : ∀ i, 0 ≤ C i := fun i => add_nonneg (hV0 F i) (mul_nonneg hr.le (b_nonneg _ _ _ _))
  have hCs : ∀ i, C i ≠ 0 → i ∈ F := by
    intro i hi
    by_contra h
    apply hi
    have h1 : V F i = 0 := by by_contra h2; exact h (hVs F i h2)
    have h2 : b x F F i = 0 := by by_contra h2; exact h (b_mem h2)
    simp [C, h1, h2]
  have hC1 : ∑ i, C i = 1 := by
    simp only [C, Finset.sum_add_distrib, ← Finset.mul_sum, hV1 F hF, b_sum x F F hF]; ring
  have hP : (Finset.univ.filter (fun i => 0 < C i)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : ∑ i, C i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.1 (h (Finset.mem_univ i))) (hC0 i)
    rw [this] at hC1; exact zero_ne_one hC1
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image _ (fun i => v i / C i) hP
  have hCi0 : 0 < C i0 := (Finset.mem_filter.1 hi0).2
  let s : ℝ := v i0 / C i0
  have hs0 : 0 ≤ s := div_nonneg (hv0 _) hCi0.le
  have hle : ∀ i, s * C i ≤ v i := by
    intro i
    rcases (hC0 i).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact hv0 i
    · have := hmin i (by simp [h])
      exact (le_div_iff₀ h).1 this
  have hi0' : v i0 - s * C i0 = 0 := by
    simp only [s]; field_simp; ring
  have hsum : ∑ i, (v i - s * C i) = r - s := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC1, hv1]; ring
  have hrs : 0 ≤ r - s := by rw [← hsum]; exact Finset.sum_nonneg fun i _ => sub_nonneg.2 (hle i)
  rcases hrs.eq_or_lt with h | h
  · refine ⟨0, hF.card_pos, fun _ => F, fun _ => r, fun _ _ _ => le_rfl, fun _ => hF, fun _ => subset_rfl, fun _ => hr.le, by simp, ?_⟩
    intro i
    have h1 : v i - s * C i = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hle i))).1 (hsum.trans h.symm) i (Finset.mem_univ _)
    have h2 : s = r := by linarith
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Finset.union_self]
    rw [h2] at h1
    simp only [C] at h1
    linarith
  · have hi0F : i0 ∈ F := hCs i0 hCi0.ne'
    have hv' : ∀ i, v i - s * C i ≠ 0 → i ∈ F.erase i0 := by
      intro i hi
      rw [Finset.mem_erase]
      refine ⟨fun h1 => hi (h1 ▸ hi0'), ?_⟩
      by_contra h2
      apply hi
      have h3 : v i = 0 := by by_contra h3; exact h2 (hvs i h3)
      have h4 : C i = 0 := by by_contra h3; exact h2 (hCs i h3)
      rw [h3, h4]; ring
    have hne : (F.erase i0).Nonempty := by
      by_contra h1
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      have : ∑ i, (v i - s * C i) = 0 := Finset.sum_eq_zero fun i _ => by
        by_contra h2
        have := hv' i h2
        rw [h1] at this; simp at this
      rw [hsum] at this; linarith
    have hcard := Finset.card_erase_of_mem hi0F
    have hcp := hF.card_pos
    obtain ⟨k, hk, f, t, hf1, hf2, hf3, ht1, ht2, hv2⟩ := ih (F.erase i0).card (by omega) (F.erase i0) rfl hne
      (fun G i => V G i + s * b x G (G ∪ F) i) (r - s) h
      (fun G i => add_nonneg (hV0 G i) (mul_nonneg hs0 (b_nonneg _ _ _ _)))
      (fun G i hi => by
        by_contra h2
        apply hi
        have h1 : V G i = 0 := by by_contra h3; exact h2 (hVs G i h3)
        have h3 : b x G (G ∪ F) i = 0 := by by_contra h3; exact h2 (b_mem h3)
        rw [h1, h3]; ring)
      (fun G hG => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hV1 G hG, b_sum x G _ hG]; ring)
      (fun i => v i - s * C i) (fun i => sub_nonneg.2 (hle i)) hv' hsum
    refine ⟨k+1, by omega, Fin.snoc (α := fun _ => Finset (Fin (n+1))) f F, Fin.snoc (α := fun _ => ℝ) t s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a c hac
      induction c using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        induction a using Fin.lastCases with
        | last => rw [Fin.snoc_last]
        | cast a => rw [Fin.snoc_castSucc]; exact (hf3 a).trans (Finset.erase_subset _ _)
      | cast c =>
        induction a using Fin.lastCases with
        | last => exact absurd hac (not_le.2 (Fin.castSucc_lt_last c))
        | cast a => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hf1 (Fin.castSucc_le_castSucc_iff.1 hac)
    · intro a
      induction a using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hF
      | cast a => rw [Fin.snoc_castSucc]; exact hf2 a
    · intro a
      induction a using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast a => rw [Fin.snoc_castSucc]; exact (hf3 a).trans (Finset.erase_subset _ _)
    · intro a
      induction a using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hs0
      | cast a => rw [Fin.snoc_castSucc]; exact ht1 a
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, Fin.snoc_castSucc, ht2]; ring
    · intro i
      have h1 := hv2 i
      have h0 : ∀ G : Finset (Fin (n+1)), ∑ c : Fin (k+1+1), (Fin.snoc (α := fun _ => ℝ) t s c : ℝ) *
          b x G (G ∪ (Fin.snoc (α := fun _ => Finset (Fin (n+1))) f F c : Finset (Fin (n+1)))) i =
          ∑ c, t c * b x G (G ∪ f c) i + s * b x G (G ∪ F) i := fun G => by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [Fin.sum_univ_castSucc]
      simp only [h0, Fin.snoc_last, Fin.snoc_castSucc, Finset.union_self]
      have h2 : ∀ c, F ∪ f c = F := fun c => Finset.union_eq_left.2 ((hf3 c).trans (Finset.erase_subset _ _))
      simp only [h2, ← Finset.sum_mul, ht2]
      have h3 : v i = ∑ a, t a * (V (f a) i + s * b x (f a) (f a ∪ F) i + ∑ c, t c * b x (f a) (f a ∪ f c) i) + s * C i := by
        linarith
      rw [h3]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        ring
      · simp only [C]; ring

lemma H_surj {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (v : D n) : ∃ k : Fin (n+1), ∃ (σ : Sd.{u} n k) (t : D k), H x σ t = v := by
  classical
  obtain ⟨k, hk, f, t, h1, h2, -, h4, h5, h6⟩ := H_surj_aux x _ Finset.univ rfl Finset.univ_nonempty (fun _ _ => 0) 1 one_pos
    (by simp) (by simp) (by simp) v v.2.1 (by simp) v.2.2
  obtain ⟨σ, hσ⟩ := vs_mk.{u} f h1 h2
  refine ⟨⟨k, by simpa using hk⟩, σ, ⟨t, h4, h5⟩, ?_⟩
  apply stdSimplex.ext
  funext i
  rw [H_apply, h6 i]
  simp only [hσ, zero_add]
  rfl

lemma exists_pull {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α) (t : D n) (h : ∀ i ∈ supp t, ∃ j, α j = i) :
    ∃ t' : D m, stdSimplex.map α t' = t ∧ ∀ j, t' j = t (α j) := by
  classical
  have hs : ∀ i, ∑ j with α j = i, t (α j) = t i := by
    intro i
    by_cases hi : i ∈ supp t
    · obtain ⟨j, rfl⟩ := h i hi
      rw [Finset.sum_eq_single j]
      · intro c hc hne; exact absurd (hα (Finset.mem_filter.1 hc).2) hne
      · intro h; simp at h
    · rw [(not_mem_supp t i).1 hi]
      apply Finset.sum_eq_zero
      intro c hc
      rw [(Finset.mem_filter.1 hc).2]
      exact (not_mem_supp t i).1 hi
  refine ⟨⟨fun j => t (α j), fun j => t.2.1 _, ?_⟩, ?_, fun j => rfl⟩
  · rw [← Finset.sum_fiberwise Finset.univ α]
    rw [Finset.sum_congr rfl (fun i _ => hs i)]
    exact t.2.2
  · apply stdSimplex.ext
    funext i
    rw [map_apply']
    exact hs i

lemma map_inj {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : Function.Injective α) : Function.Injective (stdSimplex.map (S := ℝ) α) := by
  classical
  intro s t h
  apply stdSimplex.ext
  funext j
  have h1 := congrArg (fun z : D n => z (α j)) h
  simp only [map_apply'] at h1
  have h2 : Finset.univ.filter (fun i => α i = α j) = {j} := by ext i; simp [hα.eq_iff]
  rw [h2, Finset.sum_singleton, Finset.sum_singleton] at h1
  exact h1

lemma map_comp_map {k m n : ℕ} (γ : ⦋k⦌ ⟶ ⦋m⦌) (α : ⦋m⦌ ⟶ ⦋n⦌) (t : D k) :
    stdSimplex.map α (stdSimplex.map γ t) = stdSimplex.map (S := ℝ) (γ ≫ α) t := by
  rw [stdSimplex.map_comp_apply]; rfl

open Classical in
def T {n k : ℕ} (σ : Sd.{u} n k) (t : D k) (F : Finset (Fin (n+1))) : ℝ := ∑ a, t a * (if vs σ a = F then 1 else 0)

lemma T_natk {n k l : ℕ} (σ : Sd.{u} n k) (a : ⦋l⦌ ⟶ ⦋k⦌) (t : D l) :
    T ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ) t = T σ (stdSimplex.map a t) := by
  funext F
  unfold T
  rw [sum_map]; rfl

lemma normal {n k : ℕ} (σ : Sd.{u} n k) (t : D k) : ∃ (k' : ℕ) (σ' : Sd.{u} n k') (t' : D k') (k'' : ℕ)
    (a : ⦋k''⦌ ⟶ ⦋k⦌) (s : ⦋k''⦌ ⟶ ⦋k'⦌) (t'' : D k''), Function.Injective (vs σ') ∧ (∀ c, 0 < t' c) ∧
    stdSimplex.map a t'' = t ∧ stdSimplex.map s t'' = t' ∧
    (SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ = (SimplexCategory.sd.{u}.obj ⦋n⦌).map s.op σ' := by
  classical
  obtain ⟨k'', a, h1, h2⟩ := exists_inj (supp t) (supp_ne t)
  obtain ⟨t'', h3, h4⟩ := exists_pull a h1 t (fun i hi => (h2 i).1 hi)
  obtain ⟨k', s, σ', h5, h6, h7⟩ := ez ((SimplexCategory.sd.{u}.obj ⦋n⦌).map a.op σ)
  refine ⟨k', σ', _, k'', a, s, t'', ?_, ?_, h3, rfl, h7⟩
  · have h8 : StrictMono (show Fin (k'+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from σ').obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono (X := PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1)))) σ').1 h6
    intro c d hcd
    apply h8.injective
    apply PartialOrder.NonemptyFiniteChains.ext
    exact Finset.map_injective _ hcd
  · intro c
    rw [← mem_supp, supp_map, Finset.mem_image]
    obtain ⟨d, rfl⟩ := h5 c
    refine ⟨d, ?_, rfl⟩
    rw [mem_supp, h4, ← mem_supp]
    exact (h2 _).2 ⟨d, rfl⟩

/-- uniqueness of weights -/
lemma weights_aux {X : SSet.{u}} {n : ℕ} (y : X _⦋n⦌) (hy : y ∈ X.nonDegenerate n) (P Q : Finset (Fin (n+1)) → ℝ)
    (hP0 : ∀ F, 0 ≤ P F) (hQ0 : ∀ F, 0 ≤ Q F) (hP1 : ∑ F, P F = 1) (hQ1 : ∑ F, Q F = 1)
    (hPc : ∀ F G, 0 < P F → 0 < P G → F ⊆ G ∨ G ⊆ F) (hQc : ∀ F G, 0 < Q F → 0 < Q G → F ⊆ G ∨ G ⊆ F)
    (hPn : ∀ F, 0 < P F → F.Nonempty)
    (hPu : 0 < P Finset.univ)
    (h : ∀ i, ∑ F, P F * ∑ G, P G * b y F (F ∪ G) i = ∑ F, Q F * ∑ G, Q G * b y F (F ∪ G) i)
    (F : Finset (Fin (n+1))) (hF : ∀ G, F.card < G.card → P G = Q G) : P F ≤ Q F := by
  classical
  by_contra hlt
  push Not at hlt
  have hPF : 0 < P F := lt_of_le_of_lt (hQ0 F) hlt
  have full : ∀ i ∈ F, 0 < ∑ G, P G * b y F (F ∪ G) i := by
    intro i hi
    apply Finset.sum_pos' (fun G _ => mul_nonneg (hP0 G) (b_nonneg _ _ _ _))
    refine ⟨Finset.univ, Finset.mem_univ _, mul_pos hPu (b_pos _ _ _ _ ⟨hi, fun j _ hj => ?_⟩)⟩
    rw [Finset.union_eq_right.2 (Finset.subset_univ F), cl_nondeg y hy, cl_nondeg y hy] at hj
    exact (Fin.ext hj).ge
  -- equality of the C's
  have hC : ∀ G, F.card ≤ G.card → 0 < P G → 0 < Q G → ∀ i,
      ∑ G', P G' * b y G (G ∪ G') i = ∑ G', Q G' * b y G (G ∪ G') i := by
    intro G hFG h1 h2 i
    have key : ∀ R : Finset (Fin (n+1)) → ℝ, (∀ F, 0 ≤ R F) → ∑ F, R F = 1 →
        (∀ F G, 0 < R F → 0 < R G → F ⊆ G ∨ G ⊆ F) → 0 < R G →
        ∑ G', R G' * b y G (G ∪ G') i = ∑ G' with G.card < G'.card, R G' * b y G (G ∪ G') i
          + (1 - ∑ G' with G.card < G'.card, R G') * b y G G i := by
      intro R hR0 hR1 hRc hRG
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun G' => G.card < G'.card)]
      congr 1
      have h3 : 1 - ∑ G' with G.card < G'.card, R G' = ∑ G' with ¬ G.card < G'.card, R G' := by
        rw [← hR1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun G' => G.card < G'.card)]; ring
      rw [h3, Finset.sum_mul]
      refine Finset.sum_congr rfl fun G' hG' => ?_
      have h4 := (Finset.mem_filter.1 hG').2
      rcases (hR0 G').eq_or_lt with h5 | h5
      · rw [← h5]; ring
      · have : G ∪ G' = G := by
          rw [Finset.union_eq_left]
          rcases hRc G G' hRG h5 with h6 | h6
          · exact (Finset.eq_of_subset_of_card_le h6 (not_lt.1 h4)).ge
          · exact h6
        rw [this]
    rw [key P hP0 hP1 hPc h1, key Q hQ0 hQ1 hQc h2]
    have h3 : ∀ G' ∈ Finset.univ.filter (fun G' : Finset (Fin (n+1)) => G.card < G'.card), P G' = Q G' :=
      fun G' hG' => hF G' (lt_of_le_of_lt hFG (Finset.mem_filter.1 hG').2)
    rw [Finset.sum_congr rfl h3]
    congr 1
    exact Finset.sum_congr rfl fun G' hG' => by rw [h3 G' hG']
  have hE : ∀ i, ∑ G with ¬ F.card < G.card, P G * ∑ G', P G' * b y G (G ∪ G') i =
      ∑ G with ¬ F.card < G.card, Q G * ∑ G', Q G' * b y G (G ∪ G') i := by
    intro i
    have h1 := h i
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun G' => F.card < G'.card),
      ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (fun G' => F.card < G'.card) (f := fun F => Q F * ∑ G, Q G * b y F (F ∪ G) i)] at h1
    have h2 : ∑ G with F.card < G.card, P G * ∑ G', P G' * b y G (G ∪ G') i =
      ∑ G with F.card < G.card, Q G * ∑ G', Q G' * b y G (G ∪ G') i := by
      refine Finset.sum_congr rfl fun G hG => ?_
      have h3 := (Finset.mem_filter.1 hG).2
      have h4 := hF G h3
      rcases (hP0 G).eq_or_lt with h5 | h5
      · rw [← h4, ← h5]; ring
      · rw [hC G h3.le h5 (h4 ▸ h5), h4]
    rw [h2] at h1
    exact add_left_cancel h1
  obtain ⟨i, hi, hi2⟩ : ∃ i ∈ F, ∀ G, 0 < Q G → G.card ≤ F.card → G ≠ F → i ∉ G := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i1, hi1⟩ := hPn F hPF
    obtain ⟨G1, h1, h2, h3, h4⟩ := hcon i1 hi1
    obtain ⟨G0, hG0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun G : Finset (Fin (n+1)) => 0 < Q G ∧ G.card ≤ F.card ∧ G ≠ F))
      Finset.card ⟨G1, by simp [h1, h2, h3]⟩
    obtain ⟨-, h5, h6, h7⟩ := Finset.mem_filter.1 hG0
    apply h7
    symm
    apply Finset.eq_of_subset_of_card_le _ h6
    intro j hj
    obtain ⟨G, h8, h9, h10, h11⟩ := hcon j hj
    rcases hQc G G0 h8 h5 with h12 | h12
    · exact h12 h11
    · have := Finset.eq_of_subset_of_card_le h12 (hmax G (by simp [h8, h9, h10]))
      rw [this]; exact h11
  have hL : P F * ∑ G', P G' * b y F (F ∪ G') i ≤ ∑ G with ¬ F.card < G.card, P G * ∑ G', P G' * b y G (G ∪ G') i := by
    apply Finset.single_le_sum (f := fun G => P G * ∑ G', P G' * b y G (G ∪ G') i)
    · intro G _; exact mul_nonneg (hP0 G) (Finset.sum_nonneg fun G' _ => mul_nonneg (hP0 _) (b_nonneg _ _ _ _))
    · simp
  have hR : ∑ G with ¬ F.card < G.card, Q G * ∑ G', Q G' * b y G (G ∪ G') i = Q F * ∑ G', Q G' * b y F (F ∪ G') i := by
    apply Finset.sum_eq_single F
    · intro G hG hne
      rcases (hQ0 G).eq_or_lt with h5 | h5
      · rw [← h5]; ring
      · have h6 := hi2 G h5 (not_lt.1 (Finset.mem_filter.1 hG).2) hne
        rw [Finset.sum_eq_zero, mul_zero]
        intro G' _
        have : b y G (G ∪ G') i = 0 := by by_contra h7; exact h6 (b_mem h7)
        rw [this, mul_zero]
    · intro h1; simp at h1
  have hE' := hE i
  rw [hR] at hE'
  have hf := full i hi
  rcases (hQ0 F).eq_or_lt with h5 | h5
  · rw [← h5, zero_mul] at hE'
    have := mul_pos hPF hf
    linarith
  · rw [← hC F le_rfl hPF h5] at hE'
    have := mul_lt_mul_of_pos_right hlt hf
    linarith

lemma weights_unique {X : SSet.{u}} {n : ℕ} (y : X _⦋n⦌) (hy : y ∈ X.nonDegenerate n) (P Q : Finset (Fin (n+1)) → ℝ)
    (hP0 : ∀ F, 0 ≤ P F) (hQ0 : ∀ F, 0 ≤ Q F) (hP1 : ∑ F, P F = 1) (hQ1 : ∑ F, Q F = 1)
    (hPc : ∀ F G, 0 < P F → 0 < P G → F ⊆ G ∨ G ⊆ F) (hQc : ∀ F G, 0 < Q F → 0 < Q G → F ⊆ G ∨ G ⊆ F)
    (hPn : ∀ F, 0 < P F → F.Nonempty) (hQn : ∀ F, 0 < Q F → F.Nonempty)
    (hPu : 0 < P Finset.univ) (hQu : 0 < Q Finset.univ)
    (h : ∀ i, ∑ F, P F * ∑ G, P G * b y F (F ∪ G) i = ∑ F, Q F * ∑ G, Q G * b y F (F ∪ G) i) : P = Q := by
  classical
  by_contra hne
  have h1 : (Finset.univ.filter (fun F => P F ≠ Q F)).Nonempty := by
    by_contra h2
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h2
    exact hne (funext fun F => not_not.1 (h2 (Finset.mem_univ F)))
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image _ Finset.card h1
  have h3 : ∀ G, F.card < G.card → P G = Q G := by
    intro G hG
    by_contra h4
    exact absurd (hmax G (by simp [h4])) (not_le.2 hG)
  exact (Finset.mem_filter.1 hF).2 (le_antisymm
    (weights_aux y hy P Q hP0 hQ0 hP1 hQ1 hPc hQc hPn hPu h F h3)
    (weights_aux y hy Q P hQ0 hP0 hQ1 hP1 hQc hPc hQn hQu (fun i => (h i).symm) F (fun G hG => (h3 G hG).symm)))

lemma T_nonneg {n k : ℕ} (σ : Sd.{u} n k) (t : D k) (F : Finset (Fin (n+1))) : 0 ≤ T σ t F :=
  Finset.sum_nonneg fun a _ => mul_nonneg (t.2.1 a) (by split_ifs <;> norm_num)

lemma T_pos {n k : ℕ} (σ : Sd.{u} n k) (t : D k) (F : Finset (Fin (n+1))) (h : 0 < T σ t F) : ∃ a, 0 < t a ∧ vs σ a = F := by
  classical
  by_contra hcon
  push Not at hcon
  refine h.ne' (Finset.sum_eq_zero fun a _ => ?_)
  rcases (t.2.1 a).eq_or_lt with h5 | h5
  · have : t a = 0 := h5.symm
    rw [this, zero_mul]
  · rw [if_neg (hcon a h5), mul_zero]

lemma T_sum {n k : ℕ} (σ : Sd.{u} n k) (t : D k) (g : Finset (Fin (n+1)) → ℝ) : ∑ F, T σ t F * g F = ∑ a, t a * g (vs σ a) := by
  classical
  unfold T
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (vs σ a)]
  · simp
  · intro F _ hF; rw [if_neg (fun h => hF h.symm)]; ring
  · simp

lemma H_T {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) (i : Fin (n+1)) :
    H x σ t i = ∑ F, T σ t F * ∑ G, T σ t G * b x F (F ∪ G) i := by
  simp_rw [T_sum]; rfl

lemma T_eq {X : SSet.{u}} {n k l : ℕ} (y : X _⦋n⦌) (hy : y ∈ X.nonDegenerate n) (σ : Sd.{u} n k) (t : D k)
    (σ' : Sd.{u} n l) (t' : D l) (h : H y σ t = H y σ' t') (h1 : 0 < T σ t Finset.univ) (h2 : 0 < T σ' t' Finset.univ) :
    T σ t = T σ' t' := by
  have s1 : ∀ {m : ℕ} (σ : Sd.{u} n m) (t : D m), ∑ F, T σ t F = 1 := by
    intro m σ t
    have h3 := T_sum σ t (fun _ => 1)
    simp only [mul_one] at h3
    rw [h3]; exact t.2.2
  have s2 : ∀ {m : ℕ} (σ : Sd.{u} n m) (t : D m) (F G), 0 < T σ t F → 0 < T σ t G → F ⊆ G ∨ G ⊆ F := by
    intro m σ t F G hF hG
    obtain ⟨a, -, rfl⟩ := T_pos _ _ _ hF
    obtain ⟨c, -, rfl⟩ := T_pos _ _ _ hG
    exact (le_total a c).imp (fun h => vs_mono σ h) (fun h => vs_mono σ h)
  have s3 : ∀ {m : ℕ} (σ : Sd.{u} n m) (t : D m) (F), 0 < T σ t F → F.Nonempty := by
    intro m σ t F hF
    obtain ⟨a, -, rfl⟩ := T_pos _ _ _ hF
    exact vs_ne σ a
  apply weights_unique y hy _ _ (T_nonneg _ _) (T_nonneg _ _) (s1 _ _) (s1 _ _) (s2 _ _) (s2 _ _) (s3 _ _) (s3 _ _) h1 h2
  intro i
  rw [← H_T, ← H_T, h]

lemma class_of_T {n k l : ℕ} (σ : Sd.{u} n k) (t : D k) (σ' : Sd.{u} n l) (t' : D l) (h : T σ t = T σ' t')
    {X : SSet.{u}} (x : X _⦋n⦌) : pt (q x σ) t = pt (q x σ') t' := by
  classical
  obtain ⟨k1, σ1, t1, k2, a, s, t2, h1, h2, h3, h4, h5⟩ := normal σ t
  obtain ⟨k1', σ1', t1', k2', a', s', t2', h1', h2', h3', h4', h5'⟩ := normal σ' t'
  have e1 : pt (q x σ) t = pt (q x σ1) t1 := by
    rw [← h3, ← pt_map, q_mapk, h5, ← q_mapk, pt_map, h4]
  have e2 : pt (q x σ') t' = pt (q x σ1') t1' := by
    rw [← h3', ← pt_map, q_mapk, h5', ← q_mapk, pt_map, h4']
  have hT : T σ1 t1 = T σ1' t1' := by
    rw [← h4, ← T_natk, ← h5, T_natk, h3, h, ← h3', ← T_natk, h5', T_natk, h4']
  rw [e1, e2]
  have v1 : ∀ c, T σ1 t1 (vs σ1 c) = t1 c := by
    intro c
    unfold T
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd; rw [if_neg (fun h => hd (h1 h)), mul_zero]
    · simp
  have v2 : ∀ c, T σ1' t1' (vs σ1' c) = t1' c := by
    intro c
    unfold T
    rw [Finset.sum_eq_single c]
    · simp
    · intro d _ hd; rw [if_neg (fun h => hd (h1' h)), mul_zero]
    · simp
  obtain ⟨γ, hγ⟩ := factorG (vs σ1) (vs σ1') (vs_mono _) (vs_mono _) (fun c => by
    have h6 : 0 < T σ1' t1' (vs σ1 c) := by rw [← hT, v1]; exact h2 c
    obtain ⟨d, -, hd⟩ := T_pos _ _ _ h6
    exact ⟨d, hd⟩)
  have h7 : σ1 = (SimplexCategory.sd.{u}.obj ⦋n⦌).map γ.op σ1' := vs_ext _ _ hγ
  have h8 : stdSimplex.map γ t1 = t1' := by
    apply stdSimplex.ext
    funext c
    rw [← v2 c, ← hT, map_apply', Finset.sum_filter]
    unfold T
    refine Finset.sum_congr rfl fun d _ => ?_
    have : (γ d = c) ↔ vs σ1 d = vs σ1' c := by rw [hγ d]; exact ⟨fun h => by rw [h], fun h => h1' h⟩
    by_cases h9 : γ d = c
    · rw [if_pos h9, if_pos (this.1 h9), mul_one]
    · rw [if_neg h9, if_neg (fun h => h9 (this.2 h)), mul_zero]
  rw [h7, ← q_mapk, pt_map, h8]

lemma reduce {X : SSet.{u}} {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) :
    ∃ (k' m l : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌) (s : ⦋m⦌ ⟶ ⦋l⦌) (y : X _⦋l⦌) (ρ : Sd.{u} l k') (t' : D k') (w : D m),
      Function.Injective α ∧ Function.Surjective s ∧ y ∈ X.nonDegenerate l ∧ X.map α.op x = X.map s.op y ∧
      pt (q x σ) t = pt (q y ρ) t' ∧ H x σ t = stdSimplex.map α w ∧ stdSimplex.map s w = H y ρ t' ∧
      0 < T ρ t' Finset.univ ∧ supp (H y ρ t') = Finset.univ := by
  classical
  obtain ⟨k1, σ1, t1, k2, a, r, t2, h1, h2, h3, h4, h5⟩ := normal σ t
  have e1 : pt (q x σ) t = pt (q x σ1) t1 := by
    rw [← h3, ← pt_map, q_mapk, h5, ← q_mapk, pt_map, h4]
  have e2 : H x σ t = H x σ1 t1 := by
    rw [← h3, ← H_natk, h5, H_natk, h4]
  obtain ⟨m, α, hα, hα2⟩ := exists_inj (vs σ1 (Fin.last k1)) (vs_ne _ _)
  have him : ∀ c, (Finset.univ.filter (fun j => α j ∈ vs σ1 c)).image α = vs σ1 c := by
    intro c
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hi
      obtain ⟨j, rfl⟩ := (hα2 i).1 (vs_mono σ1 (Fin.le_last c) hi)
      exact ⟨j, hi, rfl⟩
  obtain ⟨σ2, hσ2⟩ := vs_mk.{u} (fun c => Finset.univ.filter (fun j => α j ∈ vs σ1 c))
    (fun c d hcd => Finset.monotone_filter_right _ (fun j _ hj => vs_mono σ1 hcd hj))
    (fun c => by
      have := vs_ne σ1 c
      rw [← him c] at this
      exact Finset.image_nonempty.1 this)
  have e3 : σ1 = (SimplexCategory.sd.{u}.map α).app _ σ2 := vs_ext _ _ fun c => by rw [vs_mapn, hσ2, him]
  obtain ⟨l, s, y, hs, hy, hxy⟩ := ez (X.map α.op x)
  have hlast : vs ((SimplexCategory.sd.{u}.map s).app _ σ2 : Sd.{u} l k1) (Fin.last k1) = Finset.univ := by
    rw [vs_mapn, hσ2]
    have : Finset.univ.filter (fun j => α j ∈ vs σ1 (Fin.last k1)) = Finset.univ := by
      ext j; simpa using (hα2 (α j)).2 ⟨j, rfl⟩
    rw [this]
    exact Finset.image_univ_of_surjective hs
  refine ⟨k1, m, l, α, s, y, (SimplexCategory.sd.{u}.map s).app _ σ2, t1, H (X.map α.op x) σ2 t1, hα, hs, hy, hxy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e3, ← q_mapn, hxy, q_mapn]
  · rw [e2, H_natn, ← e3]
  · rw [hxy, H_natn]
  · unfold T
    apply Finset.sum_pos' (fun a _ => mul_nonneg (t1.2.1 a) (by split_ifs <;> norm_num))
    refine ⟨Fin.last k1, Finset.mem_univ _, ?_⟩
    rw [if_pos hlast, mul_one]; exact h2 _
  · ext i
    simp only [Finset.mem_univ, iff_true]
    rw [mem_supp, H_apply]
    apply Finset.sum_pos' (fun a _ => mul_nonneg (t1.2.1 a) (Finset.sum_nonneg fun c _ => mul_nonneg (t1.2.1 c) (b_nonneg _ _ _ _)))
    refine ⟨Fin.last k1, Finset.mem_univ _, mul_pos (h2 _) ?_⟩
    apply Finset.sum_pos' (fun c _ => mul_nonneg (t1.2.1 c) (b_nonneg _ _ _ _))
    refine ⟨Fin.last k1, Finset.mem_univ _, mul_pos (h2 _) (b_pos _ _ _ _ ?_)⟩
    rw [hlast, Finset.union_self]
    refine ⟨Finset.mem_univ _, fun j _ hj => ?_⟩
    rw [cl_nondeg y hy, cl_nondeg y hy] at hj
    exact (Fin.ext hj).ge

theorem star {X : SSet.{u}} {n k k' : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) (σ' : Sd.{u} n k') (t' : D k')
    (h : H x σ t = H x σ' t') : pt (q x σ) t = pt (q x σ') t' := by
  classical
  obtain ⟨k1, m, l, α, s, y, ρ, t1, w, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := reduce x σ t
  obtain ⟨k1', m', l', α', s', y', ρ', t1', w', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := reduce x σ' t'
  rw [a5, b5]
  obtain ⟨j, ε, c1, c2⟩ := exists_inj (supp (H x σ t)) (supp_ne _)
  obtain ⟨w0, c3, -⟩ := exists_pull ε c1 (H x σ t) (fun i hi => (c2 i).1 hi)
  have f1 : ∀ i, ∃ j, α j = ε i := by
    intro i
    have := (c2 (ε i)).2 ⟨i, rfl⟩
    rw [a6, supp_map] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  have f2 : ∀ i, ∃ j, α' j = ε i := by
    intro i
    have := (c2 (ε i)).2 ⟨i, rfl⟩
    rw [h, b6, supp_map] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  obtain ⟨δ, hδ⟩ := factor ε α f1
  obtain ⟨δ', hδ'⟩ := factor ε α' f2
  have g1 : w = stdSimplex.map δ w0 := by
    apply map_inj α a1
    rw [map_comp_map, ← hδ, c3, a6]
  have g2 : w' = stdSimplex.map δ' w0 := by
    apply map_inj α' b1
    rw [map_comp_map, ← hδ', c3, h, b6]
  have h1 : H y ρ t1 = stdSimplex.map (δ ≫ s) w0 := by rw [← a7, g1, map_comp_map]
  have h2 : H y' ρ' t1' = stdSimplex.map (δ' ≫ s') w0 := by rw [← b7, g2, map_comp_map]
  have i1 : Function.Surjective (δ ≫ s) := by
    intro c
    have : c ∈ supp (H y ρ t1) := by rw [a9]; exact Finset.mem_univ _
    rw [h1, supp_map] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  have i2 : Function.Surjective (δ' ≫ s') := by
    intro c
    have : c ∈ supp (H y' ρ' t1') := by rw [b9]; exact Finset.mem_univ _
    rw [h2, supp_map] at this
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
    exact ⟨j, hj⟩
  obtain ⟨e, he⟩ := ez_unique (x := X.map ε.op x) (δ ≫ s) (δ' ≫ s') i1 i2 y y' a3 b3
    (by rw [hδ, map_comp', a4, ← map_comp']) (by rw [hδ', map_comp', b4, ← map_comp'])
  subst e
  obtain ⟨rfl, he⟩ := he
  apply class_of_T
  apply T_eq y a3 _ _ _ _ _ a8 b8
  rw [h1, h2, he]
end
end W

namespace W
noncomputable section

instance finSd (n k : ℕ) : Finite (Sd.{u} n k) := by
  classical
  exact Finite.of_injective (fun σ : Sd.{u} n k => vs σ) (fun σ τ h => vs_ext σ τ (fun i => congrFun h i))

theorem homeo (X : SSet.{u}) : ∃ e : SSet.toTop.obj (SSet.sd.obj X) ≃ₜ SSet.toTop.obj X,
    ∀ (n : ℕ) (x : X _⦋n⦌) (k : ℕ) (σ : Sd.{u} n k) (t : D k), e (pt (q x σ) t) = pt x (H x σ t) := by
  classical
  obtain ⟨g, hg⟩ := liftSd (X := X) (Z := SSet.toTop.obj X)
    (fun n x k σ => ⟨fun t => pt x (H x σ t), (pt_cont x).comp (H_cont x σ)⟩)
    (fun m n θ x k σ t => by
      simp only [ContinuousMap.coe_mk]
      rw [pt_map, H_natn])
    (fun n x k l a σ t => by
      simp only [ContinuousMap.coe_mk]
      rw [H_natk])
  simp only [ContinuousMap.coe_mk] at hg
  choose K Sg Tt hH using fun (n : ℕ) (x : X _⦋n⦌) (v : D n) => H_surj x v
  obtain ⟨f, hf⟩ := liftSet (X := X) (Z := SSet.toTop.obj (SSet.sd.obj X)) (fun n x v => pt (q x (Sg n x v)) (Tt n x v))
    (fun m n θ x v => by
      rw [q_mapn]
      apply star
      rw [hH, ← H_natn, hH])
  have hf2 : ∀ (n : ℕ) (x : X _⦋n⦌) (k : ℕ) (σ : Sd.{u} n k) (t : D k), f (pt x (H x σ t)) = pt (q x σ) t := by
    intro n x k σ t
    rw [hf]
    apply star
    rw [hH]
  have hfc : Continuous f := by
    rw [continuous_def]
    intro U hU
    apply isOpen_of
    intro n x
    rw [← isClosed_compl_iff]
    have : ((pt x) ⁻¹' (f ⁻¹' U))ᶜ = ⋃ k : Fin (n+1), ⋃ σ : Sd.{u} n k, (H x σ) '' {t | pt (q x σ) t ∉ U} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨k, σ, t, rfl⟩ := H_surj x v
        refine ⟨k, σ, t, ?_, rfl⟩
        rwa [hf2] at h
      · rintro ⟨k, σ, t, h, rfl⟩
        rwa [hf2]
    rw [this]
    refine isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun σ => ?_
    apply IsCompact.isClosed
    apply IsCompact.image _ (H_cont x σ)
    have : CompactSpace (D k) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (k+1)))
    apply IsClosed.isCompact
    exact (hU.preimage (pt_cont (q x σ))).isClosed_compl
  refine ⟨{ toFun := g, invFun := f, left_inv := ?_, right_inv := ?_, continuous_toFun := g.continuous, continuous_invFun := hfc }, hg⟩
  · intro p
    obtain ⟨n, x, k, σ, t, rfl⟩ := ptq_surj p
    rw [hg, hf2]
  · intro p
    obtain ⟨n, x, v, rfl⟩ := pt_surj p
    obtain ⟨k, σ, t, rfl⟩ := H_surj x v
    rw [hf2, hg]

/-! membership in A -/
def fm {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ} (x : X _⦋n⦌) (F : Finset (Fin (n+1))) : Prop :=
  ∃ (m : ℕ) (α : ⦋m⦌ ⟶ ⦋n⦌), (∀ i, i ∈ F ↔ ∃ j, α j = i) ∧ X.map α.op x ∈ A.obj (op ⦋m⦌)

lemma fm_of_le {X : SSet.{u}} {A : X.Subcomplex} {n m : ℕ} {x : X _⦋n⦌} {F : Finset (Fin (n+1))} (h : fm A x F)
    (α : ⦋m⦌ ⟶ ⦋n⦌) (hα : ∀ j, α j ∈ F) : X.map α.op x ∈ A.obj (op ⦋m⦌) := by
  obtain ⟨m', β, h1, h2⟩ := h
  obtain ⟨γ, rfl⟩ := factor α β (fun i => (h1 _).1 (hα i))
  rw [map_comp']
  exact A.map γ.op h2

lemma fm_mono {X : SSet.{u}} {A : X.Subcomplex} {n : ℕ} {x : X _⦋n⦌} {F G : Finset (Fin (n+1))} (h : fm A x G)
    (hF : F.Nonempty) (hFG : F ⊆ G) : fm A x F := by
  obtain ⟨m, α, -, h2⟩ := exists_inj F hF
  exact ⟨m, α, h2, fm_of_le h α (fun j => hFG ((h2 _).2 ⟨j, rfl⟩))⟩

lemma fm_nat {X : SSet.{u}} (A : X.Subcomplex) {n m : ℕ} (x : X _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (F : Finset (Fin (m+1))) (hF : F.Nonempty) :
    fm A (X.map θ.op x) F ↔ fm A x (F.image θ) := by
  classical
  constructor
  · rintro ⟨k, α, h1, h2⟩
    refine ⟨k, α ≫ θ, fun i => ?_, by rwa [map_comp']⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨j, rfl⟩ := (h1 a).1 ha
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨α j, (h1 _).2 ⟨j, rfl⟩, rfl⟩
  · intro h
    obtain ⟨k, α, -, h2⟩ := exists_inj F hF
    refine ⟨k, α, h2, ?_⟩
    rw [← map_comp']
    exact fm_of_le h _ (fun j => Finset.mem_image.2 ⟨α j, (h2 _).2 ⟨j, rfl⟩, rfl⟩)

lemma fm_all {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ} (x : X _⦋n⦌) (hx : x ∈ A.obj (op ⦋n⦌)) (F : Finset (Fin (n+1))) (hF : F.Nonempty) :
    fm A x F := by
  obtain ⟨k, α, -, h2⟩ := exists_inj F hF
  exact ⟨k, α, h2, A.map α.op hx⟩

lemma mem_real {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ} (x : X _⦋n⦌) (v : D n) :
    pt x v ∈ Set.range (SSet.toTop.map A.ι) ↔ fm A x (supp v) := by
  classical
  constructor
  · obtain ⟨F, hF⟩ := liftSet (X := X) (Z := ULift.{u} Prop) (fun n x v => ⟨fm A x (supp v)⟩) (by
      intro m n θ x t
      congr 1
      rw [fm_nat A x θ _ (supp_ne t), supp_map])
    rintro ⟨p, hp⟩
    have h1 := hF n x v
    rw [← hp] at h1
    obtain ⟨m, a, w, rfl⟩ := pt_surj p
    rw [pt_nat, hF] at h1
    have h2 := congrArg ULift.down h1
    simp only at h2
    rw [← h2]
    exact fm_all A _ a.2 _ (supp_ne w)
  · rintro ⟨m, α, h1, h2⟩
    obtain ⟨k, β, h3, h4⟩ := exists_inj (supp v) (supp_ne v)
    obtain ⟨v', h5, -⟩ := exists_pull β h3 v (fun i hi => (h4 i).1 hi)
    have h6 : X.map β.op x ∈ A.obj (op ⦋k⦌) := fm_of_le ⟨m, α, h1, h2⟩ β (fun j => (h4 _).2 ⟨j, rfl⟩)
    let a : (A : SSet.{u}) _⦋k⦌ := ⟨_, h6⟩
    refine ⟨pt a v', (pt_nat A.ι a v').trans ?_⟩
    change pt (X.map β.op x) v' = _
    rw [pt_map, h5]

lemma fm_core {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ} (x : X _⦋n⦌) (G F : Finset (Fin (n+1))) (hG : G.Nonempty)
    (hF : ∀ i, 0 < b x G G i → i ∈ F) (h : fm A x F) : fm A x G := by
  classical
  obtain ⟨m, l, α, s, h1, h2⟩ := exists_dat x G hG
  obtain ⟨y, hy, hxy⟩ := h2.ex
  refine ⟨m, α, h2.ran, ?_⟩
  have hne : (Finset.univ.filter (fun i => 0 < b x G G i)).Nonempty := by
    obtain ⟨i, hi⟩ := hG
    obtain ⟨a, ha, -⟩ := exists_min G (cl x G) _ (Finset.mem_image_of_mem _ hi)
    exact ⟨a, by simpa using b_pos _ _ _ _ ha⟩
  obtain ⟨k, β, h3, h4⟩ := exists_inj _ hne
  have h5 := fm_of_le h β (fun j => hF _ (by simpa using (h4 _).2 ⟨j, rfl⟩))
  obtain ⟨γ, rfl⟩ := factor β α (fun i => (h2.ran _).1 (b_mem (by simpa using (h4 _).2 ⟨i, rfl⟩ : 0 < b x G G (β i)).ne'))
  have hs : ∀ c, ∃ j, (γ ≫ s) j = c := by
    intro c
    obtain ⟨j, hj⟩ := h2.surj c
    obtain ⟨a, ha, hac⟩ := exists_min G (cl x G) (c : ℕ) (by
      rw [Finset.mem_image]; exact ⟨α j, (h2.ran _).2 ⟨j, rfl⟩, by rw [cl_spec h2, hj]⟩)
    obtain ⟨i, hi⟩ := (h4 a).1 (by simpa using b_pos _ _ _ _ ha)
    refine ⟨i, ?_⟩
    have h6 := cl_spec h2 (γ i)
    have h7 : α (γ i) = a := hi
    rw [h7, hac] at h6
    exact (Fin.ext h6).symm
  obtain ⟨δ, hδ⟩ := factor (𝟙 ⦋l⦌) (γ ≫ s) (fun i => hs _)
  rw [map_comp', hxy, ← map_comp'] at h5
  have h8 : y ∈ A.obj (op ⦋l⦌) := by
    have h9 := A.map δ.op h5
    have h10 : X.map δ.op (X.map (γ ≫ s).op y) = y := by
      rw [← map_comp', ← hδ]; simp
    rw [← h10]; exact h9
  rw [hxy]
  exact A.map s.op h8

lemma supp_H {X : SSet.{u}} (A : X.Subcomplex) {n k : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n k) (t : D k) :
    fm A x (supp (H x σ t)) ↔ ∀ a, 0 < t a → fm A x (vs σ a) := by
  classical
  constructor
  · intro h a ha
    refine fm_core A x _ _ (vs_ne σ a) (fun i hi => ?_) h
    rw [mem_supp, H_apply]
    apply Finset.sum_pos' (fun a _ => mul_nonneg (t.2.1 a) (Finset.sum_nonneg fun c _ => mul_nonneg (t.2.1 c) (b_nonneg _ _ _ _)))
    refine ⟨a, Finset.mem_univ _, mul_pos ha ?_⟩
    apply Finset.sum_pos' (fun c _ => mul_nonneg (t.2.1 c) (b_nonneg _ _ _ _))
    refine ⟨a, Finset.mem_univ _, mul_pos ha ?_⟩
    rwa [Finset.union_self]
  · intro h
    have h1 := (supp t).max'_mem (supp_ne t)
    refine fm_mono (h _ ((mem_supp _ _).1 h1)) (supp_ne _) (fun i hi => ?_)
    rw [mem_supp, H_apply] at hi
    by_contra hcon
    refine hi.ne' (Finset.sum_eq_zero fun a _ => ?_)
    rcases (t.2.1 a).eq_or_lt with h5 | h5
    · have : t a = 0 := h5.symm
      rw [this, zero_mul]
    · have h6 : a ≤ (supp t).max' (supp_ne t) := Finset.le_max' _ _ ((mem_supp _ _).2 h5)
      rw [Finset.sum_eq_zero, mul_zero]
      intro c _
      have : b x (vs σ a) (vs σ a ∪ vs σ c) i = 0 := by
        by_contra h7; exact hcon (vs_mono σ h6 (b_mem h7))
      rw [this, mul_zero]

lemma mem_sdA {X : SSet.{u}} (A : X.Subcomplex) {n : ℕ} (x : X _⦋n⦌) (σ : Sd.{u} n 0) :
    q x σ ∈ Set.range ((SSet.sd.map A.ι).app (op ⦋0⦌)) ↔ fm A x (vs σ 0) := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨m, a, σ', rfl⟩ := q_surj w
    rw [q_nat] at hw
    obtain ⟨e, he⟩ := homeo X
    have h1 := he m (A.ι.app _ a) 0 σ' (stdSimplex.vertex 0)
    rw [hw, he] at h1
    have h2 : pt (A.ι.app _ a) (H (A.ι.app _ a) σ' (stdSimplex.vertex 0)) ∈ Set.range (SSet.toTop.map A.ι) :=
      (mem_real _ _ _).2 (fm_all A _ a.2 _ (supp_ne _))
    rw [← h1, mem_real, supp_H] at h2
    exact h2 0 (by simp)
  · intro h
    obtain ⟨k, β, h3, h4⟩ := exists_inj (vs σ 0) (vs_ne _ _)
    have h6 : X.map β.op x ∈ A.obj (op ⦋k⦌) := fm_of_le h β (fun j => (h4 _).2 ⟨j, rfl⟩)
    obtain ⟨σ', hσ'⟩ := vs_mk.{u} (n := k) (k := 0) (fun _ => Finset.univ) (fun _ _ _ => le_rfl) (fun _ => Finset.univ_nonempty)
    let a : (A : SSet.{u}) _⦋k⦌ := ⟨_, h6⟩
    refine ⟨q a σ', (q_nat A.ι a σ').trans ?_⟩
    change q (X.map β.op x) σ' = _
    rw [q_mapn]
    congr 1
    apply vs_ext
    intro i
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [vs_mapn, hσ']
    ext j
    rw [h4]; simp

/-! finiteness -/
lemma finite_sdn (n : ℕ) : (SimplexCategory.sd.{u}.obj ⦋n⦌).Finite := by
  classical
  have : (SimplexCategory.sd.{u}.obj ⦋n⦌).HasDimensionLT (Fintype.card (Finset (Fin (n+1)))) := by
    refine ⟨fun k hk => ?_⟩
    refine Set.eq_univ_of_forall fun σ => ?_
    rw [SSet.mem_degenerate_iff_notMem_nonDegenerate]
    intro h6
    have h8 : StrictMono (show Fin (k+1) ⥤ PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1))) from σ).obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono (X := PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n+1)))) σ).1 h6
    have h9 : Function.Injective (vs (n := n) (k := k) σ) := by
      intro c d hcd
      apply h8.injective
      apply PartialOrder.NonemptyFiniteChains.ext
      exact Finset.map_injective _ hcd
    have := Fintype.card_le_of_injective _ h9
    rw [Fintype.card_fin] at this
    omega
  apply SSet.finite_of_hasDimensionLT _ (Fintype.card (Finset (Fin (n+1))))
  intro i _
  have : Finite (Sd.{u} n i) := finSd n i
  exact Subtype.finite

lemma finite_sd (X : SSet.{u}) (hX : X.Finite) : (SSet.sd.obj X).Finite := by
  rw [← SSet.finite_subcomplex_top_iff]
  have h1 : (⊤ : (SSet.sd.obj X).Subcomplex) = ⨆ y : X.N, SSet.Subcomplex.range (qh (n := y.dim) y.simplex) := by
    symm
    rw [eq_top_iff]
    rintro ⟨k⟩ w -
    induction k using SimplexCategory.rec with | _ k
    obtain ⟨n, x, σ, rfl⟩ := q_surj w
    obtain ⟨l, s, y, hs, hy, rfl⟩ := ez x
    rw [q_mapn]
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨SSet.N.mk y hy, ⟨_, rfl⟩⟩
  rw [h1, SSet.finite_iSup_iff]
  intro y
  have := finite_sdn.{u} y.dim
  infer_instance
end
end W

namespace W
noncomputable section

abbrev cst (k : ℕ) (a : Fin (k+1)) : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ a

open Classical in
/-- indicator of the good vertices -/
def chi {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (a : Fin (k+1)) : ℝ :=
  if Y.map (cst k a).op w ∈ S then 1 else 0

lemma chi_nat {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k l : ℕ} (w : Y _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) (a : Fin (l+1)) :
    chi S (Y.map θ.op w) a = chi S w (θ a) := by
  unfold chi
  rw [← map_comp']
  rfl

lemma chi_nonneg {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (a : Fin (k+1)) : 0 ≤ chi S w a := by
  unfold chi; split_ifs <;> norm_num

lemma chi_sq {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (a : Fin (k+1)) : chi S w a * chi S w a = chi S w a := by
  unfold chi; split_ifs <;> norm_num

lemma chi_ne {Y : SSet.{u}} {S : Set (Y _⦋0⦌)} {k : ℕ} {w : Y _⦋k⦌} {a : Fin (k+1)} (h : chi S w a ≠ 0) :
    Y.map (cst k a).op w ∈ S := by
  unfold chi at h; split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

def wt {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (t : D k) : ℝ := ∑ a, t a * chi S w a

lemma wt_nat {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k l : ℕ} (w : Y _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) (t : D l) :
    wt S (Y.map θ.op w) t = wt S w (stdSimplex.map θ t) := by
  unfold wt
  rw [sum_map]
  simp_rw [chi_nat]

lemma coord_cont {k : ℕ} (a : Fin (k+1)) : Continuous (fun t : D k => t a) := (continuous_apply a).comp continuous_subtype_val

lemma wt_cont {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) : Continuous (wt S w) :=
  continuous_finsetSum _ fun a _ => (coord_cont a).mul continuous_const

def cut {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) : D k :=
  ⟨fun a => t a * chi S w a / wt S w t, fun a => div_nonneg (mul_nonneg (t.2.1 a) (chi_nonneg _ _ _)) h.le, by
    rw [← Finset.sum_div]; exact div_self h.ne'⟩

lemma cut_apply {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) (a : Fin (k+1)) :
    cut S w t h a = t a * chi S w a / wt S w t := rfl

lemma cut_nat {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k l : ℕ} (w : Y _⦋k⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) (t : D l)
    (h : 0 < wt S (Y.map θ.op w) t) (h' : 0 < wt S w (stdSimplex.map θ t)) :
    stdSimplex.map θ (cut S (Y.map θ.op w) t h) = cut S w (stdSimplex.map θ t) h' := by
  classical
  apply stdSimplex.ext
  funext i
  rw [map_apply', cut_apply, map_apply']
  simp_rw [cut_apply, chi_nat, wt_nat]
  rw [← Finset.sum_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2]

lemma cut_supp {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) (a : Fin (k+1))
    (ha : a ∈ supp (cut S w t h)) : Y.map (cst k a).op w ∈ S := by
  rw [mem_supp, cut_apply] at ha
  apply chi_ne
  intro h0
  rw [h0, mul_zero, zero_div] at ha
  exact lt_irrefl _ ha

lemma wt_cut {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) :
    wt S w (cut S w t h) = 1 := by
  have h2 : wt S w (cut S w t h) = ∑ a, t a * chi S w a / wt S w t := by
    unfold wt
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cut_apply, div_mul_eq_mul_div, mul_assoc, chi_sq]; rfl
  rw [h2, ← Finset.sum_div]; exact div_self h.ne'

lemma cut_cont {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) :
    Continuous (fun t : {t : D k // 0 < wt S w t} => cut S w t.1 t.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  apply Continuous.div
  · exact ((coord_cont a).comp continuous_subtype_val).mul continuous_const
  · exact (wt_cont S w).comp continuous_subtype_val
  · intro t; exact t.2.ne'

def mix {k : ℕ} (s : unitInterval) (t t' : D k) : D k :=
  ⟨fun a => s * t a + (1 - s) * t' a, fun a => add_nonneg (mul_nonneg s.2.1 (t.2.1 a)) (mul_nonneg (sub_nonneg.2 s.2.2) (t'.2.1 a)), by
    have h1 : ∑ i, t i = 1 := t.2.2
    have h2 : ∑ i, t' i = 1 := t'.2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]; ring⟩

lemma mix_apply {k : ℕ} (s : unitInterval) (t t' : D k) (a : Fin (k+1)) : mix s t t' a = s * t a + (1 - s) * t' a := rfl

lemma mix_nat {k l : ℕ} (s : unitInterval) (t t' : D l) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    stdSimplex.map θ (mix s t t') = mix s (stdSimplex.map θ t) (stdSimplex.map θ t') := by
  classical
  apply stdSimplex.ext
  funext i
  rw [map_apply', mix_apply, map_apply', map_apply', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

lemma wt_mix {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (s : unitInterval) (t t' : D k) :
    wt S w (mix s t t') = s * wt S w t + (1 - s) * wt S w t' := by
  unfold wt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mix_apply]; ring

lemma mix_pos {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (s : unitInterval) (t : D k) (h : 0 < wt S w t) :
    0 < wt S w (mix s t (cut S w t h)) := by
  rw [wt_mix, wt_cut]
  have h1 := s.2.1
  have h2 := s.2.2
  rcases h1.eq_or_lt with h3 | h3
  · have : (s : ℝ) = 0 := h3.symm
    rw [this]; norm_num
  · have := mul_pos h3 h
    linarith

/-- retraction onto a nonempty subset -/
lemma exists_retr {k : ℕ} (F : Finset (Fin (k+1))) (hF : F.Nonempty) :
    ∃ ρ : ⦋k⦌ ⟶ ⦋k⦌, (∀ i, ρ i ∈ F) ∧ ∀ i ∈ F, ρ i = i := by
  classical
  let f : Fin (k+1) → Fin (k+1) := fun i => if h : (F.filter (· ≤ i)).Nonempty then (F.filter (· ≤ i)).max' h else F.min' hF
  have h1 : ∀ i, f i ∈ F := by
    intro i
    simp only [f]
    split_ifs with h
    · exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).1
    · exact Finset.min'_mem _ _
  have h2 : Monotone f := by
    intro i j hij
    by_cases h : (F.filter (· ≤ i)).Nonempty
    · have hsub : F.filter (· ≤ i) ⊆ F.filter (· ≤ j) := Finset.monotone_filter_right _ (fun a _ ha => le_trans ha hij)
      have h' := h.mono hsub
      simp only [f, dif_pos h, dif_pos h']
      exact Finset.max'_subset h hsub
    · simp only [f, dif_neg h]
      exact Finset.min'_le _ _ (h1 j)
  refine ⟨SimplexCategory.mkHom ⟨f, h2⟩, h1, fun i hi => ?_⟩
  have h : (F.filter (· ≤ i)).Nonempty := ⟨i, by simp [hi]⟩
  change f i = i
  simp only [f, dif_pos h]
  apply le_antisymm
  · exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2
  · exact Finset.le_max' _ _ (by simp [hi])

lemma exists_rho {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) (h : ∃ t, 0 < wt S w t) :
    ∃ ρ : ⦋k⦌ ⟶ ⦋k⦌, (∀ i, Y.map (cst k (ρ i)).op w ∈ S) ∧ ∀ i, Y.map (cst k i).op w ∈ S → ρ i = i := by
  classical
  have hne : (Finset.univ.filter (fun i => Y.map (cst k i).op w ∈ S)).Nonempty := by
    obtain ⟨t, ht⟩ := h
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
    refine ht.ne' (Finset.sum_eq_zero fun a _ => ?_)
    have : chi S w a = 0 := by unfold chi; rw [if_neg (hcon (Finset.mem_univ a))]
    rw [this, mul_zero]
  obtain ⟨ρ, h1, h2⟩ := exists_retr _ hne
  exact ⟨ρ, fun i => by simpa using h1 i, fun i hi => h2 i (by simpa using hi)⟩

lemma exists_rho' {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) {k : ℕ} (w : Y _⦋k⦌) :
    ∃ ρ : ⦋k⦌ ⟶ ⦋k⦌, (∃ t, 0 < wt S w t) →
      (∀ i, Y.map (cst k (ρ i)).op w ∈ S) ∧ ∀ i, Y.map (cst k i).op w ∈ S → ρ i = i := by
  by_cases h : ∃ t, 0 < wt S w t
  · obtain ⟨ρ, h1⟩ := exists_rho S w h
    exact ⟨ρ, fun _ => h1⟩
  · exact ⟨𝟙 _, fun h' => absurd h' h⟩

variable {Y : SSet.{u}} (S : Set (Y _⦋0⦌)) (m : C(SSet.toTop.obj Y, ULift.{u} ℝ))

abbrev QQ := {p : SSet.toTop.obj Y // 0 < (m p).down}

lemma liftQ (hm : ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k), (m (pt w t)).down = wt S w t) {Z : Type u} [TopologicalSpace Z] (φ : ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k), 0 < wt S w t → Z)
    (hn : ∀ (l k : ℕ) (θ : ⦋l⦌ ⟶ ⦋k⦌) (w : Y _⦋k⦌) (t : D l) (h : 0 < wt S (Y.map θ.op w) t) (h' : 0 < wt S w (stdSimplex.map θ t)),
      φ l (Y.map θ.op w) t h = φ k w (stdSimplex.map θ t) h')
    (hc : ∀ (k : ℕ) (w : Y _⦋k⦌), Continuous (fun t : {t : D k // 0 < wt S w t} => φ k w t.1 t.2)) :
    ∃ F : C(QQ m, Z), ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) (h' : 0 < (m (pt w t)).down),
      F ⟨pt w t, h'⟩ = φ k w t h := by
  classical
  obtain ⟨G, hG⟩ := liftSet (X := Y) (Z := Option Z) (fun k w t => if h : 0 < wt S w t then some (φ k w t h) else none) (by
    intro l k θ w t
    by_cases h : 0 < wt S (Y.map θ.op w) t
    · have h' := h
      rw [wt_nat] at h'
      rw [dif_pos h, dif_pos h', hn]
    · have h' := h
      rw [wt_nat] at h'
      rw [dif_neg h, dif_neg h'])
  have hs : ∀ p : QQ m, (G p.1).isSome := by
    rintro ⟨p, hp⟩
    obtain ⟨k, w, t, rfl⟩ := pt_surj p
    have := hp
    rw [hm] at this
    simp only [hG, dif_pos this]; rfl
  let F : QQ m → Z := fun p => (G p.1).get (hs p)
  have hF : ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) (h' : 0 < (m (pt w t)).down),
      F ⟨pt w t, h'⟩ = φ k w t h := by
    intro k w t h h'
    simp only [F, hG, dif_pos h, Option.get_some]
  refine ⟨⟨F, ?_⟩, hF⟩
  rw [continuous_def]
  intro U hU
  have h1 : IsOpen (Subtype.val '' (F ⁻¹' U) : Set (SSet.toTop.obj Y)) := by
    apply isOpen_of
    intro k w
    have h2 : (pt w) ⁻¹' (Subtype.val '' (F ⁻¹' U)) = Subtype.val '' ((fun t : {t : D k // 0 < wt S w t} => φ k w t.1 t.2) ⁻¹' U) := by
      ext t
      constructor
      · rintro ⟨⟨p, hp⟩, hpU, hpt⟩
        have hpt' : p = pt w t := hpt
        subst hpt'
        have h3 := hp
        rw [hm] at h3
        refine ⟨⟨t, h3⟩, ?_, rfl⟩
        have h4 : F ⟨pt w t, hp⟩ ∈ U := hpU
        rw [hF k w t h3] at h4
        exact h4
      · rintro ⟨⟨t', h3⟩, h4, rfl⟩
        have h5 : 0 < (m (pt w t')).down := by rw [hm]; exact h3
        refine ⟨⟨pt w t', h5⟩, ?_, rfl⟩
        change F ⟨pt w t', h5⟩ ∈ U
        rw [hF k w t' h3]; exact h4
    rw [h2]
    exact (isOpen_lt continuous_const (wt_cont S w)).isOpenMap_subtype_val _ (hU.preimage (hc k w))
  have h2 : F ⁻¹' U = Subtype.val ⁻¹' (Subtype.val '' (F ⁻¹' U) : Set (SSet.toTop.obj Y)) :=
    (Set.preimage_image_eq _ Subtype.val_injective).symm
  rw [h2]
  exact h1.preimage continuous_subtype_val

lemma ptK_congr (K : Y.Subcomplex) {k l : ℕ} (w : Y _⦋k⦌) (α β : ⦋l⦌ ⟶ ⦋k⦌) (hα : Y.map α.op w ∈ K.obj (op ⦋l⦌))
    (hβ : Y.map β.op w ∈ K.obj (op ⦋l⦌)) (t : D l) (h : ∀ i ∈ supp t, α i = β i) :
    pt (X := (K : SSet.{u})) (⟨_, hα⟩ : {x // x ∈ K.obj (op ⦋l⦌)}) t = pt (X := (K : SSet.{u})) (⟨_, hβ⟩ : {x // x ∈ K.obj (op ⦋l⦌)}) t := by
  obtain ⟨j, δ, h1, h2⟩ := exists_inj (supp t) (supp_ne t)
  obtain ⟨t', h3, -⟩ := exists_pull δ h1 t (fun i hi => (h2 i).1 hi)
  have h4 : δ ≫ α = δ ≫ β := hom_ext' _ _ fun i => h _ ((h2 _).2 ⟨i, rfl⟩)
  let a : (K : SSet.{u}) _⦋l⦌ := ⟨_, hα⟩
  let b : (K : SSet.{u}) _⦋l⦌ := ⟨_, hβ⟩
  change pt a t = pt b t
  rw [← h3, ← pt_map, ← pt_map]
  congr 1
  apply Subtype.ext
  change Y.map δ.op (Y.map α.op w) = Y.map δ.op (Y.map β.op w)
  rw [← map_comp', ← map_comp', h4]

theorem retract (hm : ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k), (m (pt w t)).down = wt S w t) (K : Y.Subcomplex) (hK : ∀ (k : ℕ) (w : Y _⦋k⦌), w ∈ K.obj (op ⦋k⦌) ↔ ∀ i, Y.map (cst k i).op w ∈ S) :
    Nonempty (ContinuousMap.HomotopyEquiv (SSet.toTop.obj (K : SSet.{u})) (QQ m)) := by
  classical
  choose ρ hρ using fun (k : ℕ) (w : Y _⦋k⦌) => exists_rho' S w
  have hρ1 := fun (k : ℕ) (w : Y _⦋k⦌) (h : ∃ t, 0 < wt S w t) => (hρ k w h).1
  have hρ2 := fun (k : ℕ) (w : Y _⦋k⦌) (h : ∃ t, 0 < wt S w t) => (hρ k w h).2
  have hρK : ∀ (k : ℕ) (w : Y _⦋k⦌) (h : ∃ t, 0 < wt S w t), Y.map (ρ k w).op w ∈ K.obj (op ⦋k⦌) := by
    intro k w h
    rw [hK]
    intro i
    rw [← map_comp']
    exact hρ1 k w h i
  -- retraction
  obtain ⟨r, hr⟩ := liftQ S m hm (Z := SSet.toTop.obj (K : SSet.{u}))
    (fun k w t h => pt (X := (K : SSet.{u})) (⟨_, hρK k w ⟨t, h⟩⟩ : {x // x ∈ K.obj (op ⦋k⦌)}) (cut S w t h)) (by
      intro l k θ w t h h'
      rw [← cut_nat S w θ t h h']
      have e1 : Y.map (ρ l (Y.map θ.op w) ≫ θ).op w ∈ K.obj (op ⦋l⦌) := by
        rw [map_comp']; exact hρK l _ ⟨t, h⟩
      have e2 : Y.map (θ ≫ ρ k w).op w ∈ K.obj (op ⦋l⦌) := by
        rw [map_comp']; exact K.map θ.op (hρK k w ⟨_, h'⟩)
      have e3 := ptK_congr K w _ _ e1 e2 (cut S (Y.map θ.op w) t h) (by
        intro i hi
        have h5 := cut_supp S _ t h i hi
        have h6 : ρ l (Y.map θ.op w) i = i := hρ2 l _ ⟨t, h⟩ i h5
        have h7 : ρ k w (θ i) = θ i := by
          apply hρ2 k w ⟨_, h'⟩
          rw [← map_comp'] at h5
          exact h5
        change θ (ρ l (Y.map θ.op w) i) = ρ k w (θ i)
        rw [h6, h7])
      let a : (K : SSet.{u}) _⦋k⦌ := ⟨_, hρK k w ⟨_, h'⟩⟩
      change _ = pt a (stdSimplex.map θ _)
      rw [← pt_map]
      have e4 : (K : SSet.{u}).map θ.op a = (⟨_, e2⟩ : {x // x ∈ K.obj (op ⦋l⦌)}) := Subtype.ext (map_comp' θ (ρ k w) w).symm
      rw [e4, ← e3]
      congr 1
      exact Subtype.ext (map_comp' (ρ l (Y.map θ.op w)) θ w).symm)
    (by
      intro k w
      by_cases h : ∃ t, 0 < wt S w t
      · exact (pt_cont (X := (K : SSet.{u})) (⟨_, hρK k w h⟩ : {x // x ∈ K.obj (op ⦋k⦌)})).comp (cut_cont S w)
      · have : IsEmpty {t : D k // 0 < wt S w t} := ⟨fun t => h ⟨t.1, t.2⟩⟩
        exact continuous_of_const fun t => isEmptyElim t)
  -- path
  have jc : ∀ (k : ℕ) (w : Y _⦋k⦌), Continuous (fun z : {t : D k // 0 < wt S w t} × unitInterval => mix z.2 z.1.1 (cut S w z.1.1 z.1.2)) := by
    intro k w
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    have c1 : Continuous (fun z : {t : D k // 0 < wt S w t} × unitInterval => (z.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have c2 : Continuous (fun z : {t : D k // 0 < wt S w t} × unitInterval => z.1.1 a) :=
      (coord_cont a).comp (continuous_subtype_val.comp continuous_fst)
    have c3 : Continuous (fun z : {t : D k // 0 < wt S w t} × unitInterval => cut S w z.1.1 z.1.2 a) :=
      (coord_cont a).comp ((cut_cont S w).comp continuous_fst)
    exact (c1.mul c2).add ((continuous_const.sub c1).mul c3)
  have mp : ∀ (k : ℕ) (w : Y _⦋k⦌) (t : D k) (h : 0 < wt S w t) (s : unitInterval), 0 < (m (pt w (mix s t (cut S w t h)))).down := by
    intro k w t h s; rw [hm]; exact mix_pos S w s t h
  have jc2 : ∀ (k : ℕ) (w : Y _⦋k⦌), Continuous (fun z : {t : D k // 0 < wt S w t} × unitInterval =>
      (⟨pt w (mix z.2 z.1.1 (cut S w z.1.1 z.1.2)), mp k w _ z.1.2 z.2⟩ : QQ m)) :=
    fun k w => ((pt_cont w).comp (jc k w)).subtype_mk _
  obtain ⟨P, hP⟩ := liftQ S m hm (Z := C(unitInterval, QQ m))
    (fun k w t h => ⟨fun s => ⟨pt w (mix s t (cut S w t h)), mp k w t h s⟩,
      (jc2 k w).comp (Continuous.prodMk (continuous_const (y := (⟨t, h⟩ : {t : D k // 0 < wt S w t}))) continuous_id)⟩)
    (by
      intro l k θ w t h h'
      ext s
      change pt (Y.map θ.op w) _ = pt w _
      rw [pt_map, mix_nat, cut_nat S w θ t h h'])
    (by
      intro k w
      exact ContinuousMap.continuous_of_continuous_uncurry _ (jc2 k w))
  -- inclusion
  have hone : ∀ (k : ℕ) (w : (K : SSet.{u}) _⦋k⦌) (t : D k), wt S (K.ι.app _ w) t = 1 := by
    intro k w t
    have h1 := (hK k _).1 w.2
    have h2 : ∀ a, chi S (K.ι.app (op ⦋k⦌) w) a = 1 := fun a => by unfold chi; exact if_pos (h1 a)
    unfold wt
    simp_rw [h2, mul_one]
    exact t.2.2
  have ipos : ∀ p : SSet.toTop.obj (K : SSet.{u}), 0 < (m (SSet.toTop.map K.ι p)).down := by
    intro p
    obtain ⟨k, w, t, rfl⟩ := pt_surj p
    rw [pt_nat, hm, hone]; exact one_pos
  let i : C(SSet.toTop.obj (K : SSet.{u}), QQ m) :=
    ⟨fun p => ⟨SSet.toTop.map K.ι p, ipos p⟩, (SSet.toTop.map K.ι).hom.continuous.subtype_mk ipos⟩
  refine ⟨⟨i, r, ?_, ?_⟩⟩
  · have : r.comp i = ContinuousMap.id _ := by
      ext p
      obtain ⟨k, w, t, rfl⟩ := pt_surj p
      have h1 : 0 < wt S (K.ι.app _ w) t := by rw [hone]; exact one_pos
      have h2 : 0 < (m (pt (K.ι.app _ w) t)).down := by rw [hm]; exact h1
      have h3 : i (pt w t) = ⟨pt (K.ι.app _ w) t, h2⟩ := Subtype.ext (pt_nat K.ι w t)
      change r (i (pt w t)) = pt w t
      rw [h3, hr k _ t h1]
      have h4 : cut S (K.ι.app _ w) t h1 = t := by
        apply stdSimplex.ext
        funext a
        rw [cut_apply, hone, div_one]
        have : chi S (K.ι.app (op ⦋k⦌) w) a = 1 := by unfold chi; exact if_pos ((hK k _).1 w.2 a)
        rw [this, mul_one]
      rw [h4]
      congr 1
      apply Subtype.ext
      have h5 : ρ k (K.ι.app _ w) = 𝟙 _ := hom_ext' _ _ fun a => hρ2 k _ ⟨t, h1⟩ a ((hK k _).1 w.2 a)
      change Y.map (ρ k (K.ι.app _ w)).op _ = _
      rw [h5]; simp
    rw [this]
  · refine ⟨⟨⟨fun z => P z.2 z.1, ?_⟩, ?_, ?_⟩⟩
    · exact continuous_eval.comp ((P.continuous.comp continuous_snd).prodMk continuous_fst)
    · rintro ⟨p, hp⟩
      obtain ⟨k, w, t, rfl⟩ := pt_surj p
      have h1 := hp
      rw [hm] at h1
      change P ⟨pt w t, hp⟩ 0 = i (r ⟨pt w t, hp⟩)
      rw [hP k w t h1, hr k w t h1]
      apply Subtype.ext
      let a : (K : SSet.{u}) _⦋k⦌ := ⟨_, hρK k w ⟨t, h1⟩⟩
      change pt w _ = SSet.toTop.map K.ι (pt a _)
      rw [pt_nat]
      change _ = pt (Y.map (ρ k w).op w) _
      rw [pt_map]
      congr 1
      have h3 : mix 0 t (cut S w t h1) = cut S w t h1 := by
        apply stdSimplex.ext; funext a; rw [mix_apply]; simp
      rw [h3]
      symm
      apply stdSimplex.ext
      funext c
      rw [map_apply']
      have h4 : ∀ a, cut S w t h1 a ≠ 0 → ρ k w a = a := by
        intro a ha
        apply hρ2 k w ⟨t, h1⟩
        apply cut_supp S w t h1
        by_contra h5
        exact ha ((not_mem_supp _ _).1 h5)
      rw [Finset.sum_filter, Finset.sum_eq_single c]
      · by_cases h5 : cut S w t h1 c = 0
        · rw [h5]; simp
        · rw [if_pos (h4 c h5)]
      · intro a _ hac
        by_cases h5 : cut S w t h1 a = 0
        · rw [h5]; simp
        · rw [if_neg (by rw [h4 a h5]; exact hac)]
      · simp
    · rintro ⟨p, hp⟩
      obtain ⟨k, w, t, rfl⟩ := pt_surj p
      have h1 := hp
      rw [hm] at h1
      change P ⟨pt w t, hp⟩ 1 = ⟨pt w t, hp⟩
      rw [hP k w t h1]
      apply Subtype.ext
      change pt w _ = pt w t
      congr 1
      apply stdSimplex.ext; funext a; rw [mix_apply]; simp
end
end W

namespace W
noncomputable section

theorem final (X : SSet.{u}) (A : X.Subcomplex) (K : (SSet.sd.obj X).Subcomplex)
    (hK : ∀ (k : ℕ) (w : (SSet.sd.obj X) _⦋k⦌), w ∈ K.obj (op ⦋k⦌) ↔ ∀ v : ⦋0⦌ ⟶ ⦋k⦌,
      (SSet.sd.obj X).map v.op w ∉ Set.range ((SSet.sd.map A.ι).app (op ⦋0⦌))) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (K : SSet.{u}))
      {p : SSet.toTop.obj X // p ∉ Set.range (SSet.toTop.map A.ι)}) ∧
    (X.Finite → (K : SSet.{u}).Finite) := by
  classical
  refine ⟨?_, fun hX => ?_⟩
  swap
  · have := finite_sd X hX
    infer_instance
  let S : Set ((SSet.sd.obj X) _⦋0⦌) := (Set.range ((SSet.sd.map A.ι).app (op ⦋0⦌)))ᶜ
  obtain ⟨m, hm⟩ := lift (X := SSet.sd.obj X) (Z := ULift.{u} ℝ)
    (fun k w => ⟨fun t => ⟨wt S w t⟩, continuous_uliftUp.comp (wt_cont S w)⟩) (fun l k θ w t => by
      simp only [ContinuousMap.coe_mk]; rw [wt_nat])
  have hm' : ∀ (k : ℕ) (w : (SSet.sd.obj X) _⦋k⦌) (t : D k), (m (pt w t)).down = wt S w t := by
    intro k w t; rw [hm]; rfl
  obtain ⟨E⟩ := retract S m hm' K (by
    intro k w
    rw [hK]
    constructor
    · intro h i; exact h _
    · intro h v
      have : v = cst k (v 0) := by
        apply hom_ext'
        intro i
        obtain rfl : i = 0 := Fin.ext (by change i.val = 0; have h9 : i.val < 0 + 1 := i.isLt; omega)
        rfl
      rw [this]; exact h _)
  obtain ⟨e, he⟩ := homeo X
  have hiff : ∀ p : SSet.toTop.obj (SSet.sd.obj X), 0 < (m p).down ↔ e p ∉ Set.range (SSet.toTop.map A.ι) := by
    intro p
    obtain ⟨n, x, k, σ, t, rfl⟩ := ptq_surj p
    rw [he, hm', mem_real, supp_H]
    have h1 : ∀ a, (SSet.sd.obj X).map (cst k a).op (q x σ) ∈ S ↔ ¬ fm A x (vs σ a) := by
      intro a
      rw [q_mapk]
      change (¬ _) ↔ _
      rw [mem_sdA]
      rfl
    push Not
    unfold wt
    have h0 := Finset.sum_pos_iff_of_nonneg (s := Finset.univ) (f := fun a => t a * chi S (q x σ) a)
      (fun a _ => mul_nonneg (t.2.1 a) (chi_nonneg _ _ _))
    refine h0.trans ?_
    constructor
    · rintro ⟨a, -, ha⟩
      have h2 : 0 < t a := by
        rcases (t.2.1 a).eq_or_lt with h5 | h5
        · have : t a = 0 := h5.symm
          rw [this, zero_mul] at ha; exact absurd ha (lt_irrefl _)
        · exact h5
      refine ⟨a, h2, (h1 a).1 (chi_ne fun h3 => ?_)⟩
      rw [h3, mul_zero] at ha; exact lt_irrefl _ ha
    · rintro ⟨a, h2, h3⟩
      refine ⟨a, Finset.mem_univ _, ?_⟩
      have : chi S (q x σ) a = 1 := by unfold chi; exact if_pos ((h1 a).2 h3)
      rw [this, mul_one]; exact h2
  exact ⟨E.trans (e.subtype hiff).toHomotopyEquiv⟩
end
end W

theorem OMA.solution : type_of% @OMA.S_mo_127561_c2.main := by
  intro X A
  exact W.final X A (OMA.S_mo_127561_c2.sdAvoiding A) (fun k w => Iff.rfl)
