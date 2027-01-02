import OMAReductions.R_mo_450420_R1
import Mathlib

/-!
# Step mo-450420.R1.H2: derived direct images of bounded-below torsion complexes are torsion

Let `f : X ⟶ Y` be a proper morphism of schemes and `I` a K-injective complex of abelian sheaves on
the small étale site of `X`. Suppose the homology sheaves of `I` are torsion, and zero in all small
degrees. The step says that the degree-zero homology sheaf of `f_* I` is torsion.

This is a known result: Stacks Project, Lemma 59.78.2 (https://stacks.math.columbia.edu/tag/0DDD),
which covers every quasi-compact and quasi-separated `f` and every degree. Nothing new is claimed.
The proof there writes a torsion sheaf as the union of its `n`-torsion subsheaves and uses that
étale cohomology commutes with filtered colimits. Here a direct argument with cochains is used.

* `I` is homotopy equivalent to a bounded-below complex `L` of injective sheaves, and `f_*`
  preserves homotopy equivalences.
* `main_claim`: for `V` étale over `X`, quasi-compact and quasi-separated, each cocycle `c` of `L`
  over `V` has a positive multiple that is a boundary. By induction on the degree. Since the homology
  is torsion, this holds on a finite affine cover of `V`. The solutions there need not agree on
  overlaps. Their difference is a cocycle one degree lower on the Čech nerve, and induction together
  with exactness of the Čech complex of an injective presheaf corrects them (`correct`, `cech`).
  Then they glue.
* If `V` is affine and étale over `Y`, then `V ×_Y X` is quasi-compact and quasi-separated. Such `V`
  cover every object, so the homology of `f_* L` is torsion.

What this does not show: nothing is said about complexes that are not bounded below, which is what
the question mo-450420 is about, nor about base change or the hypotheses H1 and H3 of the reduction.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry OMA.S_mo_450420

namespace OMA.Torsion
noncomputable section

section SheafSections
/-! ### Sections of homology sheaves -/

variable {X : Scheme.{0}}

/-- Sections over `V`, as a functor to abelian groups. -/
abbrev sec (V : X.Etale) : AbSh X ⥤ AddCommGrpCat.{0} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)

instance (V : X.Etale) : PreservesFiniteLimits (sec V) := inferInstance
instance (V : X.Etale) : (sec V).Additive where
  map_add := rfl

/-- Restriction commutes with maps of sheaves. -/
lemma res_map {F G : AbSh X} (u : F ⟶ G) {V W : X.Etale} (i : W ⟶ V) (s : F.obj.obj (op V)) :
    G.obj.map i.op (u.hom.app (op V) s) = u.hom.app (op W) (F.obj.map i.op s) :=
  (NatTrans.naturality_apply u.hom i.op s).symm

lemma comp_sec {F G H : AbSh X} (u : F ⟶ G) (v : G ⟶ H) (V : X.Etale)
    (s : F.obj.obj (op V)) :
    (u ≫ v).hom.app (op V) s = v.hom.app (op V) (u.hom.app (op V) s) := rfl

lemma ker_lift {F G H : AbSh X} (u : F ⟶ G) (v : G ⟶ H) [Mono u] (w : u ≫ v = 0)
    (h : (ShortComplex.mk u v w).Exact) (V : X.Etale) (c : G.obj.obj (op V))
    (hc : v.hom.app (op V) c = 0) : ∃ z, u.hom.app (op V) z = c := by
  have h' := h.map_of_mono_of_preservesKernel (sec V) (by dsimp; infer_instance) inferInstance
  exact (ShortComplex.ab_exact_iff _).1 h' c hc

lemma inj_sec {F G : AbSh X} (u : F ⟶ G) [Mono u] (V : X.Etale) :
    Function.Injective (u.hom.app (op V)) := by
  have : Mono ((sec V).map u) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

lemma epi_loc {F G : AbSh X} (u : F ⟶ G) [Epi u] (V : X.Etale) (s : G.obj.obj (op V)) :
    ∃ S ∈ X.smallEtaleTopology V, ∀ ⦃W : X.Etale⦄ (i : W ⟶ V), S i →
      ∃ t, u.hom.app (op W) t = G.obj.map i.op s := by
  have h : Sheaf.IsLocallySurjective u :=
    (Sheaf.isLocallySurjective_iff_epi' _ u).2 inferInstance
  exact ⟨_, h.imageSieve_mem s, fun W i hi => hi⟩

lemma exact_loc {F G H : AbSh X} (u : F ⟶ G) (v : G ⟶ H) (w : u ≫ v = 0)
    (h : (ShortComplex.mk u v w).Exact) (V : X.Etale) (c : G.obj.obj (op V))
    (hc : v.hom.app (op V) c = 0) :
    ∃ S ∈ X.smallEtaleTopology V, ∀ ⦃W : X.Etale⦄ (i : W ⟶ V), S i →
      ∃ t, u.hom.app (op W) t = G.obj.map i.op c := by
  have he : Epi (kernel.lift v u w) := h.epi_kernelLift
  obtain ⟨z, hz⟩ := ker_lift (kernel.ι v) v (kernel.condition v)
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel v)) V c hc
  obtain ⟨S, hS, ht⟩ := epi_loc (kernel.lift v u w) V z
  refine ⟨S, hS, fun W i hi => ?_⟩
  obtain ⟨t, ht⟩ := ht i hi
  refine ⟨t, ?_⟩
  rw [← hz, res_map, ← ht, ← comp_sec, kernel.lift_ι]

/-- A cocycle with a torsion class is locally a boundary up to a positive multiple. -/
lemma torsion_loc (K : CochainComplex (AbSh X) ℤ) (n : ℤ) (h : IsTorsionSheaf (K.homology n))
    (V : X.Etale) (c : (K.X n).obj.obj (op V)) (hc : (K.d n (n+1)).hom.app (op V) c = 0) :
    ∃ S ∈ X.smallEtaleTopology V, ∀ ⦃W : X.Etale⦄ (i : W ⟶ V), S i →
      ∃ m : ℕ, 0 < m ∧ ∃ b : (K.X (n-1)).obj.obj (op W),
        (K.d (n-1) n).hom.app (op W) b = m • (K.X n).obj.map i.op c := by
  obtain ⟨z, hz⟩ := ker_lift (K.iCycles n) (K.d n (n+1)) (K.iCycles_d _ _)
    (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n+1) (by simp))) V c hc
  obtain ⟨S, hS, ht⟩ := h V ((K.homologyπ n).hom.app (op V) z)
  let T : Sieve V :=
    { arrows := fun W i => ∃ m : ℕ, 0 < m ∧ ∃ b : (K.X (n-1)).obj.obj (op W),
        (K.d (n-1) n).hom.app (op W) b = m • (K.X n).obj.map i.op c
      downward_closed := by
        rintro W W' i ⟨m, hm, b, hb⟩ j
        refine ⟨m, hm, (K.X (n-1)).obj.map j.op b, ?_⟩
        rw [← res_map, hb, map_nsmul, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] }
  refine ⟨T, ?_, fun _ _ hi => hi⟩
  refine X.smallEtaleTopology.transitive hS _ ?_
  intro W i hi
  obtain ⟨m, hm, he⟩ := ht i hi
  have hz' : (K.homologyπ n).hom.app (op W) (m • (K.cycles n).obj.map i.op z) = 0 := by
    rw [map_nsmul, ← res_map, he]
  obtain ⟨S', hS', hb⟩ := exact_loc (K.toCycles (n-1) n) (K.homologyπ n) (K.toCycles_comp_homologyπ _ _)
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n-1) n (by simp))) W _ hz'
  refine X.smallEtaleTopology.superset_covering ?_ hS'
  intro W' j hj
  obtain ⟨b, hb⟩ := hb j hj
  refine ⟨m, hm, b, ?_⟩
  rw [← K.toCycles_i (n-1) n, comp_sec, hb, map_nsmul, map_nsmul, ← res_map, ← res_map, hz,
    op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5712a76bdf4d0f60434d06e48d2f86da2f163c5c/reductions/mo-450420.R1.lean (via LTS Wiki)
-- The sieve of torsion restrictions below follows the lemma torsionEpi in that reduction.
/-- Conversely, if cocycles are torsion modulo boundaries on a cover, the homology is torsion. -/
lemma torsion_of_loc (K : CochainComplex (AbSh X) ℤ) (n : ℤ)
    (h : ∀ V : X.Etale, ∃ (ι : Type) (U : ι → X.Etale) (π : ∀ i, U i ⟶ V),
      Sieve.ofArrows U π ∈ X.smallEtaleTopology V ∧
      ∀ i, ∀ c : (K.X n).obj.obj (op (U i)), (K.d n (n+1)).hom.app (op (U i)) c = 0 →
        ∃ m : ℕ, 0 < m ∧ ∃ b : (K.X (n-1)).obj.obj (op (U i)),
          (K.d (n-1) n).hom.app (op (U i)) b = m • c) : IsTorsionSheaf (K.homology n) := by
  intro U x
  obtain ⟨S, hS, hx⟩ := epi_loc (K.homologyπ n) U x
  let T : Sieve U :=
    { arrows := fun _ i => ∃ m : ℕ, 0 < m ∧ m • (K.homology n).obj.map i.op x = 0
      downward_closed := by
        rintro V W i ⟨m, hm, he⟩ k
        refine ⟨m, hm, ?_⟩
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
          ← map_nsmul, he, map_zero] }
  refine ⟨T, ?_, fun _ _ hi => hi⟩
  refine X.smallEtaleTopology.transitive hS _ ?_
  intro V i hi
  obtain ⟨y, hy⟩ := hx i hi
  obtain ⟨ι, U', π, hS', hb⟩ := h V
  refine X.smallEtaleTopology.superset_covering ?_ hS'
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨l⟩
  let W := U' l
  let j : W ⟶ V := π l
  have hd : (K.d n (n+1)).hom.app (op W) ((K.iCycles n).hom.app (op W)
      ((K.cycles n).obj.map j.op y)) = 0 := by
    rw [← comp_sec, K.iCycles_d]; rfl
  obtain ⟨m, hm, b, hb⟩ := hb l _ hd
  refine ⟨m, hm, ?_⟩
  change m • (K.homology n).obj.map (j ≫ i).op x = 0
  have e : (K.toCycles (n-1) n).hom.app (op W) b = m • (K.cycles n).obj.map j.op y := by
    apply inj_sec (K.iCycles n)
    rw [← comp_sec, K.toCycles_i, hb, map_nsmul]
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ← hy, res_map, ← map_nsmul, ← e,
    ← comp_sec, K.toCycles_comp_homologyπ]; rfl

end SheafSections

section CechSets
/-! ### The Čech complex of free presheaves -/

section Sets
/-! Tuples in a set over a base, and the contraction of their alternating complex. -/
variable {T B : Type} (p : T → B)

/-- `(k+1)`-tuples with one common image. -/
abbrev Tup (k : ℕ) := {t : Fin (k+1) → T // ∀ i, p (t i) = p (t 0)}

variable {p}
lemma Tup.eq {k : ℕ} (t : Tup p k) (i j) : p (t.1 i) = p (t.1 j) := by rw [t.2 i, t.2 j]

def Tup.pre {k l : ℕ} (t : Tup p k) (θ : Fin (l+1) → Fin (k+1)) : Tup p l :=
  ⟨t.1 ∘ θ, fun _ => t.eq _ _⟩

def face {k : ℕ} (i : Fin (k+2)) (t : Tup p (k+1)) : Tup p k := t.pre i.succAbove

def bd (k : ℕ) : FreeAbelianGroup (Tup p (k+1)) →+ FreeAbelianGroup (Tup p k) :=
  FreeAbelianGroup.lift fun t => ∑ i : Fin (k+2), (-1 : ℤ)^(i:ℕ) • FreeAbelianGroup.of (face i t)

/-- A choice in each fibre that only depends on the fibre. -/
def pick (t : T) : T := (⟨t, rfl⟩ : ∃ s, p s = p t).choose
lemma p_pick (t : T) : p (pick (p := p) t) = p t := (⟨t, rfl⟩ : ∃ s, p s = p t).choose_spec
lemma pick_eq {s t : T} (h : p s = p t) : pick (p := p) s = pick (p := p) t := by
  unfold pick; congr 1; simp [h]

def cons {k : ℕ} (t : Tup p k) : Tup p (k+1) :=
  ⟨Fin.cons (pick (p := p) (t.1 0)) t.1, by
    intro i
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.cons_succ, Fin.cons_zero, p_pick]
    exact t.2 j⟩

def contr (k : ℕ) : FreeAbelianGroup (Tup p k) →+ FreeAbelianGroup (Tup p (k+1)) :=
  FreeAbelianGroup.map cons

lemma face_zero_cons {k : ℕ} (t : Tup p k) : face 0 (cons t) = t := by
  apply Subtype.ext; funext j
  simp [face, Tup.pre, cons]

lemma face_succ_cons {k : ℕ} (t : Tup p (k+1)) (i : Fin (k+2)) :
    face i.succ (cons t) = cons (face i t) := by
  apply Subtype.ext; funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [face, Tup.pre, cons, Function.comp, Fin.succ_succAbove_zero, Fin.cons_zero]
    exact pick_eq (t.eq _ _)
  · simp only [face, Tup.pre, cons, Function.comp, Fin.succ_succAbove_succ, Fin.cons_succ]

lemma bd_contr (k : ℕ) (x : FreeAbelianGroup (Tup p (k+1))) :
    bd (k+1) (contr (k+1) x) + contr k (bd k x) = x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of t =>
    rw [contr, FreeAbelianGroup.map_of_apply, bd, FreeAbelianGroup.lift_apply_of, Fin.sum_univ_succ]
    rw [bd, FreeAbelianGroup.lift_apply_of, map_sum]
    simp only [face_zero_cons, face_succ_cons, map_zsmul, contr, FreeAbelianGroup.map_of_apply,
      Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib]
    abel
  | neg t h => rw [map_neg, map_neg, map_neg, map_neg, ← neg_add, h]
  | add x y hx hy =>
    simp only [map_add]
    nth_rewrite 3 [← hx]
    nth_rewrite 3 [← hy]
    abel
end Sets

variable {C : Type 1} [Category.{0} C] {ι : Type} {V : C} (U : ι → C) (π : ∀ i, U i ⟶ V)

/-- Maps from `Z` to one of the `U i`, with the composite to `V`. -/
abbrev Map1 (Z : C) := Σ i, (Z ⟶ U i)
variable {U}
abbrev toV (Z : C) : Map1 U Z → (Z ⟶ V) := fun t => t.2 ≫ π t.1

def Tup.res {k : ℕ} {Z Z' : C} (j : Z' ⟶ Z) (t : Tup (toV π Z) k) : Tup (toV π Z') k :=
  ⟨fun i => ⟨(t.1 i).1, j ≫ (t.1 i).2⟩, fun i => by
    have := t.2 i
    simp only [toV, Category.assoc] at this ⊢
    rw [this]⟩

/-- The Čech nerve as a simplicial presheaf of sets. -/
def nerve : SimplicialObject (Cᵒᵖ ⥤ Type) where
  obj n := { obj := fun Z => Tup (toV π Z.unop) n.unop.len
             map := fun j => TypeCat.ofHom (Tup.res π j.unop)
             map_id := by
               intro Z; apply ConcreteCategory.hom_ext; intro t; apply Subtype.ext; funext i
               exact Sigma.ext rfl (heq_of_eq (Category.id_comp _))
             map_comp := by
               intro _ _ _ f g; apply ConcreteCategory.hom_ext; intro t; apply Subtype.ext; funext i
               exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _)) }
  map θ := { app := fun Z => TypeCat.ofHom (fun t => t.pre θ.unop.toOrderHom)
             naturality := by intro _ _ f; rfl }
  map_id := by intro; rfl
  map_comp := by intros; rfl

def fr : (Cᵒᵖ ⥤ Type) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

/-- The Čech complex of free abelian presheaves. -/
def cx : SimplicialObject (Cᵒᵖ ⥤ AddCommGrpCat.{0}) := ((SimplicialObject.whiskering _ _).obj fr).obj (nerve π)

abbrev P (k : ℕ) : Cᵒᵖ ⥤ AddCommGrpCat.{0} := (cx π).obj (op ⦋k⦌)
abbrev del (k : ℕ) : P π (k+1) ⟶ P π k := AlgebraicTopology.AlternatingFaceMapComplex.objD (cx π) k

lemma del_del (k : ℕ) : del π (k+1) ≫ del π k = 0 :=
  AlgebraicTopology.AlternatingFaceMapComplex.d_squared _ _

lemma del_app (k : ℕ) (Z : Cᵒᵖ) (x : (P π (k+1)).obj Z) :
    (del π k).app Z x = bd (p := toV π Z.unop) k x := by
  have e : ((del π k).app Z).hom = bd (p := toV π Z.unop) k := by
    apply FreeAbelianGroup.lift.symm.injective
    funext t
    have h1 : (del π k).app Z = ∑ i : Fin (k+2), (-1 : ℤ)^(i:ℕ) • ((cx π).δ i).app Z := by
      simp only [del, AlgebraicTopology.AlternatingFaceMapComplex.objD, NatTrans.app_sum,
        NatTrans.app_zsmul]
    rw [h1, show (∑ i : Fin (k+2), (-1 : ℤ)^(i:ℕ) • ((cx π).δ i).app Z).hom = _ from
      map_sum AddCommGrpCat.homAddEquiv _ _]
    change (∑ i : Fin (k+2), ((-1 : ℤ)^(i:ℕ) • ((cx π).δ i).app Z).hom) (FreeAbelianGroup.of t) = _
    refine (AddMonoidHom.finsetSum_apply _ _ _).trans ?_
    refine Eq.trans ?_ (FreeAbelianGroup.lift_apply_of _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun y : FreeAbelianGroup (Tup (toV π Z.unop) k) => (-1 : ℤ)^(i:ℕ) • y)
      (FreeAbelianGroup.map_of_apply (f := fun t : Tup (toV π Z.unop) (k+1) => face i t) t)
  exact DFunLike.congr_fun e x

lemma exact_del (k : ℕ) : (ShortComplex.mk _ _ (del_del π k)).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  have (Z : Cᵒᵖ) : Epi ((kernel.lift (del π k) (del π (k+1)) (del_del π k)).app Z) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro x
    let y : (P π (k+1)).obj Z := (kernel.ι (del π k)).app Z x
    have hy : bd (p := toV π Z.unop) k y = 0 := by
      rw [← del_app]
      change ((kernel.ι (del π k)) ≫ del π k).app Z x = 0
      rw [kernel.condition]; rfl
    refine ⟨contr (p := toV π Z.unop) (k+1) y, ?_⟩
    have mono : Mono ((kernel.ι (del π k)).app Z) := inferInstance
    apply (AddCommGrpCat.mono_iff_injective _).1 mono
    change (kernel.lift (del π k) (del π (k+1)) (del_del π k) ≫ kernel.ι (del π k)).app Z _ = y
    rw [kernel.lift_ι]
    refine (del_app π (k+1) Z _).trans ?_
    have := bd_contr (p := toV π Z.unop) k y
    rw [hy, map_zero, add_zero] at this
    exact this
  exact NatTrans.epi_of_epi_app _

lemma factor {J : Cᵒᵖ ⥤ AddCommGrpCat.{0}} [Injective J] (k : ℕ) (h : P π (k+1) ⟶ J)
    (w : del π (k+1) ≫ h = 0) : ∃ h', del π k ≫ h' = h :=
  ⟨(exact_del π k).descToInjective h w, (exact_del π k).comp_descToInjective h w⟩

end CechSets

section CechMaps
/-! ### Maps out of the Čech complex -/

variable {C : Type 1} [Category.{0} C] {ι : Type} {V : C} {U : ι → C} (π : ∀ i, U i ⟶ V)

abbrev gen {k : ℕ} {Z : C} (t : Tup (toV π Z) k) : (P π k).obj (op Z) := FreeAbelianGroup.of t

lemma map_gen {k : ℕ} {Z Z' : C} (j : Z' ⟶ Z) (t : Tup (toV π Z) k) :
    (P π k).map j.op (gen π t) = gen π (t.res π j) :=
  FreeAbelianGroup.map_of_apply _

lemma hom_ext_gen {k : ℕ} {A : Cᵒᵖ ⥤ AddCommGrpCat.{0}} {g h : P π k ⟶ A}
    (e : ∀ Z (t : Tup (toV π Z) k), g.app (op Z) (gen π t) = h.app (op Z) (gen π t)) : g = h := by
  ext1; funext ⟨Z⟩
  apply AddCommGrpCat.hom_ext
  apply FreeAbelianGroup.lift.symm.injective
  funext t
  exact e Z t

/-- A natural family of sections gives a map out of the free presheaf. -/
def mk {k : ℕ} {A : Cᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : ∀ Z, Tup (toV π Z) k → A.obj (op Z))
    (nat : ∀ ⦃Z Z'⦄ (j : Z' ⟶ Z) t, A.map j.op (φ Z t) = φ Z' (t.res π j)) : P π k ⟶ A where
  app Z := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (φ Z.unop))
  naturality := by
    intro Z Z' j
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift.symm.injective
    funext t
    change FreeAbelianGroup.lift (φ Z'.unop) ((P π k).map j (gen π t)) =
      A.map j (FreeAbelianGroup.lift (φ Z.unop) (FreeAbelianGroup.of t))
    refine (congrArg (FreeAbelianGroup.lift (φ Z'.unop)) (map_gen π j.unop t)).trans
      ((FreeAbelianGroup.lift_apply_of _ _).trans ((nat j.unop t).symm.trans ?_))
    exact congrArg (A.map j) (FreeAbelianGroup.lift_apply_of (φ Z.unop) t).symm

lemma mk_gen {k : ℕ} {A : Cᵒᵖ ⥤ AddCommGrpCat.{0}} (φ : ∀ Z, Tup (toV π Z) k → A.obj (op Z))
    (nat) {Z : C} (t : Tup (toV π Z) k) : (mk π φ nat).app (op Z) (gen π t) = φ Z t :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Tuples are a finite disjoint union of representables. -/
lemma rep [HasPullbacks C] [Fintype ι] (Q : C → Prop) (hU : ∀ i, Q (U i)) (hV : Q V)
    (hQ : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g)) (k : ℕ) :
    ∃ (F : Type) (_ : Fintype F) (W : F → C) (_ : ∀ f, Q (W f)) (τ : ∀ f, Tup (toV π (W f)) k),
      ∀ Z (t : Tup (toV π Z) k), ∃! p : Σ f, (Z ⟶ W f), (τ p.1).res π p.2 = t := by
  induction k with
  | zero =>
    refine ⟨ι, inferInstance, U, hU, fun i => ⟨fun _ => ⟨i, 𝟙 _⟩, fun _ => rfl⟩, ?_⟩
    intro Z t
    refine ⟨t.1 0, ?_, ?_⟩
    · apply Subtype.ext; funext i
      obtain rfl : i = 0 := by
        apply Fin.ext; have := i.2; change i.1 = 0; simp at this; omega
      exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))
    · rintro ⟨i, u⟩ rfl
      exact Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm)
  | succ k ih =>
    obtain ⟨F, _, W, hW, τ, h⟩ := ih
    refine ⟨F × ι, inferInstance, fun x => pullback (toV π _ ((τ x.1).1 0)) (π x.2),
      fun x => hQ _ _ (hW _) (hU _) hV,
      fun x => ⟨Fin.cons ⟨x.2, pullback.snd _ _⟩ ((τ x.1).res π (pullback.fst _ _)).1, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [Fin.cons_succ, Fin.cons_zero]
      refine (((τ x.1).res π (pullback.fst _ _)).2 j).trans ?_
      change (pullback.fst _ _ ≫ ((τ x.1).1 0).2) ≫ π _ = _
      rw [Category.assoc]
      exact pullback.condition
    · intro Z t
      let t' : Tup (toV π Z) k := ⟨fun i => t.1 i.succ, fun i => t.eq _ _⟩
      obtain ⟨⟨f, w⟩, hw, uniq⟩ := h Z t'
      have hw0 : ∀ j, (⟨((τ f).1 j).1, w ≫ ((τ f).1 j).2⟩ : Map1 U Z) = t.1 j.succ :=
        fun j => congrFun (congrArg Subtype.val hw) j
      have cond : w ≫ toV π _ ((τ f).1 0) = (t.1 0).2 ≫ π (t.1 0).1 := by
        have e1 : toV π Z (⟨((τ f).1 0).1, w ≫ ((τ f).1 0).2⟩ : Map1 U Z) = toV π Z (t.1 0) := by
          rw [hw0]; exact t.eq _ _
        simpa only [toV, Category.assoc] using e1
      refine ⟨⟨(f, (t.1 0).1), pullback.lift w (t.1 0).2 cond⟩, ?_, ?_⟩
      · apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact Sigma.ext rfl (heq_of_eq (pullback.lift_snd _ _ _))
        · refine Eq.trans ?_ (hw0 j)
          refine Sigma.ext rfl (heq_of_eq ?_)
          change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
          exact pullback.lift_fst_assoc _ _ _ _
      · rintro ⟨⟨f', i'⟩, v⟩ hv
        have hv' := congrArg Subtype.val hv
        have e0 : (⟨i', v ≫ pullback.snd _ _⟩ : Map1 U Z) = t.1 0 := congrFun hv' 0
        have e1 : (⟨f', v ≫ pullback.fst _ _⟩ : Σ f, (Z ⟶ W f)) = ⟨f, w⟩ := by
          apply uniq
          apply Subtype.ext; funext j
          refine Eq.trans ?_ (congrFun hv' j.succ)
          refine Sigma.ext rfl (heq_of_eq ?_)
          exact Category.assoc _ _ _
        obtain ⟨rfl, e1⟩ := Sigma.mk.inj e1
        obtain rfl := eq_of_heq e1
        clear uniq hw hv hv'
        revert cond
        rw [← e0]
        intro cond
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
        · rw [pullback.lift_snd]

/-- Sections solving `D b = m g` on the representing objects assemble to one solution. -/
lemma assemble {k : ℕ} {F : Type} [Fintype F] {W : F → C} (τ : ∀ f, Tup (toV π (W f)) k)
    (h : ∀ Z (t : Tup (toV π Z) k), ∃! p : Σ f, (Z ⟶ W f), (τ p.1).res π p.2 = t)
    {A A' : Cᵒᵖ ⥤ AddCommGrpCat.{0}} (D : A ⟶ A') (g : P π k ⟶ A')
    (H : ∀ f, ∃ m : ℕ, 0 < m ∧ ∃ b : A.obj (op (W f)),
      D.app _ b = m • g.app _ (gen π (τ f))) :
    ∃ m : ℕ, 0 < m ∧ ∃ b : P π k ⟶ A, b ≫ D = m • g := by
  classical
  choose m hm b hb using H
  let M := ∏ f, m f
  have dvd f : m f ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ f)
  let b' f := (M / m f) • b f
  have hb' f : D.app _ (b' f) = M • g.app _ (gen π (τ f)) := by
    simp only [b', map_nsmul, hb, smul_smul, Nat.div_mul_cancel (dvd f)]
  let q Z (t : Tup (toV π Z) k) := (h Z t).choose
  have hq Z t : (τ (q Z t).1).res π (q Z t).2 = t := (h Z t).choose_spec.1
  have uq Z t (p : Σ f, (Z ⟶ W f)) (hp : (τ p.1).res π p.2 = t) : p = q Z t :=
    (h Z t).choose_spec.2 p hp
  refine ⟨M, Finset.prod_pos fun f _ => hm f,
    mk π (fun Z t => A.map (q Z t).2.op (b' (q Z t).1)) ?_, ?_⟩
  · intro Z Z' j t
    have e : (⟨(q Z t).1, j ≫ (q Z t).2⟩ : Σ f, (Z' ⟶ W f)) = q Z' (t.res π j) := by
      apply uq
      conv_rhs => rw [← hq Z t]
      apply Subtype.ext; funext i
      exact Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _))
    rw [← e]
    simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  · apply hom_ext_gen
    intro Z t
    change D.app (op Z) ((mk π _ _).app (op Z) (gen π t)) = M • g.app (op Z) (gen π t)
    rw [mk_gen, NatTrans.naturality_apply, hb', map_nsmul, ← NatTrans.naturality_apply, map_gen, hq]

end CechMaps

section Induction
/-! ### The induction on the degree -/

variable {X : Scheme.{0}} (L : CochainComplex (AbSh X) ℤ)

/-- Cocycles over good objects are torsion modulo boundaries, in degree `n`. -/
def Claim (Q : X.Etale → Prop) (n : ℤ) : Prop :=
  ∀ V, Q V → ∀ c : (L.X n).obj.obj (op V), (∀ j, (L.d n j).hom.app (op V) c = 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ b : (L.X (n-1)).obj.obj (op V), (L.d (n-1) n).hom.app (op V) b = m • c

section Cover
variable {ι : Type} {V : X.Etale} {U : ι → X.Etale} (π : ∀ i, U i ⟶ V)

/-- The same statement for cocycles on the Čech nerve that are also Čech cocycles. -/
def CechClaim (n : ℤ) (k : ℕ) : Prop :=
  ∀ g : P π k ⟶ (L.X n).obj, del π k ≫ g = 0 → (∀ j, g ≫ (L.d n j).hom = 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ h : P π k ⟶ (L.X (n-1)).obj, del π k ≫ h = 0 ∧
      h ≫ (L.d (n-1) n).hom = m • g

lemma dd (a b c : ℤ) : (L.d a b).hom ≫ (L.d b c).hom = 0 := by
  have := congrArg (fun u => u.hom) (L.d_comp_d a b c)
  exact this

lemma cocycle_of (n : ℤ) {A : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}} (g : A ⟶ (L.X (n-1)).obj)
    (h : g ≫ (L.d (n-1) n).hom = 0) (j : ℤ) : g ≫ (L.d (n-1) j).hom = 0 := by
  by_cases e : j = n
  · subst e; exact h
  · rw [L.shape (n-1) j (by simp; omega)]
    exact comp_zero

/-- Correct a solution along the Čech direction. -/
lemma correct (hinj : ∀ n, Injective (L.X n).obj) (n : ℤ) (k : ℕ) (hB : CechClaim L π (n-1) (k+1))
    (g : P π k ⟶ (L.X n).obj) (hg : del π k ≫ g = 0) (m : ℕ) (hm : 0 < m)
    (b : P π k ⟶ (L.X (n-1)).obj) (hb : b ≫ (L.d (n-1) n).hom = m • g) :
    ∃ m : ℕ, 0 < m ∧ ∃ h : P π k ⟶ (L.X (n-1)).obj, del π k ≫ h = 0 ∧
      h ≫ (L.d (n-1) n).hom = m • g := by
  obtain ⟨m', hm', h1, hh1, hd⟩ := hB (del π k ≫ b)
    (by rw [← Category.assoc, del_del, zero_comp])
    (cocycle_of L n _ (by rw [Category.assoc, hb, Preadditive.comp_nsmul, hg, smul_zero]))
  have := hinj (n-1-1)
  obtain ⟨h2, hh2⟩ := factor π k h1 hh1
  refine ⟨m' * m, Nat.mul_pos hm' hm, m' • b - h2 ≫ (L.d (n-1-1) (n-1)).hom, ?_, ?_⟩
  · rw [Preadditive.comp_sub, Preadditive.comp_nsmul, ← Category.assoc, hh2, hd, sub_self]
  · rw [Preadditive.sub_comp, Preadditive.nsmul_comp, hb, Category.assoc, dd, comp_zero, sub_zero,
      smul_smul]

/-- Downward induction on the degree: `Claim` below `n` gives `CechClaim` below `n`. -/
lemma cech [Fintype ι] {Q : X.Etale → Prop} (hU : ∀ i, Q (U i)) (hV : Q V)
    (hQ : ∀ {A B D : X.Etale} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g))
    (hinj : ∀ n, Injective (L.X n).obj) (N : ℤ) (hN : ∀ n < N, IsZero (L.X n))
    (n : ℤ) (hc : ∀ a < n, Claim L Q a) (r : ℕ) :
    ∀ a < n, a < N + r → ∀ k, CechClaim L π a k := by
  induction r with
  | zero =>
    intro a _ ha k g _ _
    have z : IsZero (L.X a).obj := (sheafToPresheaf _ _).map_isZero (hN a (by simpa using ha))
    exact ⟨1, one_pos, 0, comp_zero, by rw [z.eq_of_tgt g 0]; simp⟩
  | succ r ih =>
    intro a ha ha' k g hg hd
    obtain ⟨F, _, W, hW, τ, h⟩ := rep π Q hU hV hQ k
    obtain ⟨m, hm, b, hb⟩ := assemble π τ h (L.d (a-1) a).hom g (fun f => by
      apply hc a ha (W f) (hW f)
      intro j
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hd j) (op (W f))) _)
    exact correct L π hinj a k (ih (a-1) (by omega) (by push_cast at ha'; omega) (k+1)) g hg m hm b hb
end Cover

lemma glue {ι : Type} {V : X.Etale} {U : ι → X.Etale} (π : ∀ i, U i ⟶ V)
    (hπ : Sieve.ofArrows U π ∈ X.smallEtaleTopology V) (F : AbSh X)
    (x : ∀ i, F.obj.obj (op (U i)))
    (hx : ∀ i j Z (a : Z ⟶ U i) (b : Z ⟶ U j), a ≫ π i = b ≫ π j →
      F.obj.map a.op (x i) = F.obj.map b.op (x j)) :
    ∃! t : F.obj.obj (op V), ∀ i, F.obj.map (π i).op t = x i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{0})).obj F).property
  have h' : Presieve.IsSheafFor (F.obj ⋙ forget _) (Presieve.ofArrows U π) :=
    (Presieve.isSheafFor_iff_generate _).2 (h _ hπ)
  exact (Presieve.isSheafFor_arrows_iff _ _).1 h' x (fun i j Z a b e => hx i j Z a b e)

theorem main_claim (hinj : ∀ n, Injective (L.X n).obj) (N : ℤ) (hN : ∀ n < N, IsZero (L.X n))
    (htor : ∀ n, IsTorsionSheaf (L.homology n)) (Q : X.Etale → Prop)
    (hQ : ∀ {A B D : X.Etale} (f : A ⟶ D) (g : B ⟶ D), Q A → Q B → Q D → Q (pullback f g))
    (hcov : ∀ V, Q V → ∀ S ∈ X.smallEtaleTopology V, ∃ (ι : Type) (_ : Fintype ι)
      (U : ι → X.Etale) (π : ∀ i, U i ⟶ V), (∀ i, Q (U i)) ∧ (∀ i, S (π i)) ∧
        Sieve.ofArrows U π ∈ X.smallEtaleTopology V) (n : ℤ) : Claim L Q n := by
  have key (r : ℕ) : ∀ n < N + r, Claim L Q n := by
    induction r with
    | zero =>
      intro n hn V _ c _
      have z : IsZero ((L.X n).obj.obj (op V)) :=
        (sec V).map_isZero (hN n (by simpa using hn))
      have := AddCommGrpCat.subsingleton_of_isZero z
      exact ⟨1, one_pos, 0, Subsingleton.elim _ _⟩
    | succ r ih =>
      intro n hn V hV c hc
      have ih' : ∀ a < n, Claim L Q a := fun a ha => ih a (by push_cast at hn; omega)
      obtain ⟨S, hS, hloc⟩ := torsion_loc L n (htor n) V c (hc _)
      obtain ⟨ι, _, U, π, hU, hπ, hco⟩ := hcov V hV S hS
      let g : P π 0 ⟶ (L.X n).obj := mk π (fun Z t => (L.X n).obj.map (toV π Z (t.1 0)).op c) (by
        intro Z Z' j t
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
        congr 3)
      have hgen Z (t : Tup (toV π Z) 0) : g.app (op Z) (gen π t) =
        (L.X n).obj.map (toV π Z (t.1 0)).op c := mk_gen π _ _ t
      have del0 {A : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{0}} (u : P π 0 ⟶ A) Z (t : Tup (toV π Z) 1) :
          (del π 0 ≫ u).app (op Z) (gen π t) =
            u.app (op Z) (gen π (face 0 t)) - u.app (op Z) (gen π (face 1 t)) := by
        have e : (del π 0).app (op Z) (gen π t) = gen π (face 0 t) - gen π (face 1 t) := by
          refine (del_app π 0 (op Z) _).trans ?_
          refine (FreeAbelianGroup.lift_apply_of _ _).trans ?_
          rw [Fin.sum_univ_two]
          simp [sub_eq_add_neg]
          rfl
        change u.app (op Z) ((del π 0).app (op Z) (gen π t)) = _
        rw [e, map_sub]
      have hg : del π 0 ≫ g = 0 := by
        apply hom_ext_gen
        intro Z t
        rw [del0, hgen, hgen]
        have : toV π Z ((face 0 t).1 0) = toV π Z ((face 1 t).1 0) := t.eq _ _
        rw [this, sub_self]; rfl
      obtain ⟨m, hm, b, hb⟩ := assemble π (fun i => (⟨fun _ => ⟨i, 𝟙 _⟩, fun _ => rfl⟩ : Tup (toV π (U i)) 0))
        (fun Z t => by
          refine ⟨t.1 0, ?_, ?_⟩
          · apply Subtype.ext; funext i
            obtain rfl : i = 0 := by
              apply Fin.ext; have := i.2; change i.1 = 0; simp at this; omega
            exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))
          · rintro ⟨i, u⟩ rfl
            exact Sigma.ext rfl (heq_of_eq (Category.comp_id _).symm)) (L.d (n-1) n).hom g (fun i => by
          obtain ⟨m, hm, b, hb⟩ := hloc (π i) (hπ i)
          refine ⟨m, hm, b, ?_⟩
          rw [hb, hgen]
          congr 4)
      obtain ⟨m, hm, h, hh, hd⟩ := correct L π hinj n 0
        (cech L π hU hV hQ hinj N hN n ih' r (n-1) (by omega) (by push_cast at hn; omega) 1) g hg m hm b hb
      let x i : (L.X (n-1)).obj.obj (op (U i)) :=
        h.app _ (gen π (⟨fun _ => ⟨i, 𝟙 _⟩, fun _ => rfl⟩ : Tup (toV π (U i)) 0))
      have hx i Z (a : Z ⟶ U i) : (L.X (n-1)).obj.map a.op (x i) =
          h.app _ (gen π (⟨fun _ => ⟨i, a⟩, fun _ => rfl⟩ : Tup (toV π Z) 0)) := by
        rw [← NatTrans.naturality_apply, map_gen]
        congr 2
      obtain ⟨t, ht, -⟩ := glue π hco (L.X (n-1)) x (by
        intro i j Z a b' e
        rw [hx, hx]
        let T : Tup (toV π Z) 1 := ⟨Fin.cons ⟨i, a⟩ (fun _ => ⟨j, b'⟩), by
          intro l
          refine Fin.cases rfl (fun _ => ?_) l
          simpa using e.symm⟩
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hh (op Z)) (gen π T)
        rw [del0] at this
        have e0 : face 0 T = (⟨fun _ => ⟨j, b'⟩, fun _ => rfl⟩ : Tup (toV π Z) 0) := by
          apply Subtype.ext; funext l; rfl
        have e1 : face 1 T = (⟨fun _ => ⟨i, a⟩, fun _ => rfl⟩ : Tup (toV π Z) 0) := by
          apply Subtype.ext; funext l
          obtain rfl : l = 0 := by
            apply Fin.ext; have := l.2; change l.1 = 0; simp at this; omega
          rfl
        rw [e0, e1] at this
        exact (sub_eq_zero.1 this).symm)
      refine ⟨m, hm, t, ?_⟩
      refine (glue π hco (L.X n) (fun i => m • (L.X n).obj.map (π i).op c) ?_).unique ?_ ?_
      · intro i j Z a b' e
        rw [map_nsmul, map_nsmul]
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e]
      · intro i
        rw [res_map, ht]
        have := ConcreteCategory.congr_hom (NatTrans.congr_app hd (op (U i)))
          (gen π (⟨fun _ => ⟨i, 𝟙 _⟩, fun _ => rfl⟩ : Tup (toV π (U i)) 0))
        refine this.trans ?_
        change m • g.app _ _ = _
        rw [hgen]
        congr 4
      · intro i
        rw [map_nsmul]
  exact key (n - N + 1).toNat n (by omega)

end Induction

section Schemes
/-! ### Schemes -/

variable {X Y : Scheme.{0}}

/-- Quasi-compact and quasi-separated. -/
def Qcqs (V : X.Etale) : Prop := CompactSpace V.left ∧ QuasiSeparatedSpace V.left

lemma qcqs_pullback {A B D : X.Etale} (f : A ⟶ D) (g : B ⟶ D) (hA : Qcqs A) (hB : Qcqs B)
    (hD : Qcqs D) : Qcqs (pullback f g) := by
  obtain ⟨_, _⟩ := hA
  obtain ⟨_, _⟩ := hB
  obtain ⟨_, _⟩ := hD
  have sq : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X ⋙ CategoryTheory.Over.forget X)
  have h1 : QuasiCompact g.left := inferInstance
  have h2 : QuasiSeparated g.left := inferInstance
  have h3 : QuasiCompact (pullback.fst f g).left := MorphismProperty.of_isPullback sq.flip h1
  have h4 : QuasiSeparated (pullback.fst f g).left := MorphismProperty.of_isPullback sq.flip h2
  exact ⟨QuasiCompact.compactSpace_of_compactSpace (pullback.fst f g).left,
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst f g).left⟩

/-- An affine piece of an étale `X`-scheme. -/
def piece (W : X.Etale) (j : W.left.affineCover.I₀) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (W.left.affineCover.f j ≫ W.hom)
    (by have : Etale W.hom := W.prop; infer_instance)

def pieceHom (W : X.Etale) (j : W.left.affineCover.I₀) : piece W j ⟶ W :=
  MorphismProperty.Over.homMk (W.left.affineCover.f j) rfl trivial

lemma qcqs_piece (W : X.Etale) (j) : Qcqs (piece W j) := by
  have : IsAffine (piece W j).left := inferInstanceAs (IsAffine (W.left.affineCover.X j))
  exact ⟨inferInstance, inferInstance⟩

lemma piece_cover (W : X.Etale) :
    Sieve.ofArrows (piece W) (pieceHom W) ∈ X.smallEtaleTopology W := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact W.left.affineCover.iUnion_range

/-- Étale covers of a quasi-compact object refine to finite covers by affines. -/
lemma finite_cover (V : X.Etale) (hV : Qcqs V) (S : Sieve V) (hS : S ∈ X.smallEtaleTopology V) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → X.Etale) (π : ∀ i, U i ⟶ V), (∀ i, Qcqs (U i)) ∧
      (∀ i, S (π i)) ∧ Sieve.ofArrows U π ∈ X.smallEtaleTopology V := by
  obtain ⟨_, _⟩ := hV
  obtain ⟨ι, Z, g, rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  have pt (x : V.left) : ∃ (W : X.Etale) (p : W ⟶ V), Qcqs W ∧ Sieve.ofArrows Z g p ∧
      x ∈ Set.range p.left := by
    have hx : x ∈ ⋃ i, Set.range (g i).left := hS ▸ Set.mem_univ x
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, z, hz⟩ := hx
    refine ⟨piece (Z i) ((Z i).left.affineCover.idx z), pieceHom (Z i) _ ≫ g i, qcqs_piece _ _,
      Sieve.downward_closed _ (Sieve.ofArrows_mk _ _ i) _, ?_⟩
    obtain ⟨y, hy⟩ := (Z i).left.affineCover.covers z
    exact ⟨y, (congrArg (g i).left hy).trans hz⟩
  choose W p hW hp hx using pt
  have hop (x : V.left) : IsOpen (Set.range (p x).left) := by
    have hw : (p x).left ≫ V.hom = (W x).hom := CategoryTheory.Over.w _
    have h1 : Etale V.hom := V.prop
    have h2 : Etale ((p x).left ≫ V.hom) := hw ▸ (W x).prop
    have h3 : Etale (p x).left := Etale.of_comp _ V.hom
    exact (p x).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hop
    (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  let e := t.equivFin
  refine ⟨Fin t.card, inferInstance, fun i => W (e.symm i), fun i => p (e.symm i),
    fun _ => hW _, fun _ => hp _, ?_⟩
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact Set.mem_iUnion.2 ⟨e ⟨y, hy⟩, by rw [e.symm_apply_apply]; exact hxy⟩

lemma qcqs_baseChange (f : X ⟶ Y) [IsProper f] (V : Y.Etale) (hV : Qcqs V) :
    Qcqs ((etaleBaseChange f).obj V) := by
  have h1 : CompactSpace ((𝟭 Scheme).obj V.left) := hV.1
  have h2 : QuasiSeparatedSpace ((𝟭 Scheme).obj V.left) := hV.2
  change CompactSpace ↑(pullback V.hom f) ∧ QuasiSeparatedSpace ↑(pullback V.hom f)
  exact ⟨inferInstance, quasiSeparatedSpace_of_quasiSeparated (pullback.fst V.hom f)⟩

/-- The theorem for a bounded-below complex of injectives. -/
lemma pushforward_torsion (f : X ⟶ Y) [IsProper f] (L : CochainComplex (AbSh X) ℤ)
    (hinj : ∀ n, Injective (L.X n)) (N : ℤ) (hN : ∀ n < N, IsZero (L.X n))
    (htor : ∀ n, IsTorsionSheaf (L.homology n)) (n : ℤ) :
    IsTorsionSheaf ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology n) := by
  have hinj' (n : ℤ) : Injective (L.X n).obj := by
    have := hinj n
    exact Injective.injective_of_adjoint (sheafificationAdjunction X.smallEtaleTopology AddCommGrpCat.{0}) (L.X n)
  have H := main_claim L hinj' N hN htor Qcqs qcqs_pullback finite_cover n
  apply torsion_of_loc
  intro V
  refine ⟨_, piece V, pieceHom V, piece_cover V, fun i c hc => ?_⟩
  refine H _ (qcqs_baseChange f _ (qcqs_piece V i)) c fun j => ?_
  by_cases e : j = n + 1
  · subst e; exact hc
  · rw [L.shape n j (by simp; omega)]; rfl

lemma torsion_iso {A B : AbSh X} (e : A ≅ B) (h : IsTorsionSheaf A) : IsTorsionSheaf B := by
  intro U s
  obtain ⟨S, hS, ht⟩ := h U (e.inv.hom.app _ s)
  refine ⟨S, hS, fun V i hi => ?_⟩
  obtain ⟨m, hm, he⟩ := ht i hi
  refine ⟨m, hm, ?_⟩
  apply inj_sec e.inv
  rw [map_nsmul, ← res_map, he, map_zero]

theorem bounded_below (f : X ⟶ Y) [IsProper f] (I : CochainComplex (AbSh X) ℤ) [I.IsKInjective]
    (htor : ∀ n, IsTorsionSheaf (I.homology n)) (N : ℤ) (hN : ∀ n < N, IsZero (I.homology n))
    (n : ℤ) :
    IsTorsionSheaf ((((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology n) := by
  have ge : I.IsGE N := (CochainComplex.isGE_iff _ _).2 fun i hi =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 (hN i hi)
  have q1 : QuasiIso (I.πTruncGE N) := (I.quasiIso_πTruncGE_iff N).2 ge
  obtain ⟨L, i, _, hinj, _⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (I.truncGE N) N
  have : L.IsKInjective := CochainComplex.isKInjective_of_injective L N
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff (I.πTruncGE N ≫ i)).1 inferInstance
  have t := pushforward_torsion f L hinj N (fun n hn => L.isZero_of_isStrictlyGE N n hn)
    (fun n => torsion_iso (e.toHomologyIso n) (htor n)) n
  exact torsion_iso (((pushforward f).mapHomotopyEquiv e).toHomologyIso n).symm t

end Schemes

end
end OMA.Torsion

theorem OMA.solution : OMA.R_mo_450420_R1.H2 := by
  intro X Y f hf I hI ht hN
  obtain ⟨N, hN⟩ := hN
  exact OMA.Torsion.bounded_below f I ht N hN 0
