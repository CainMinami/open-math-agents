import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# The homology of a good pair in degree three

Let `A` be a nonempty closed subset of a compact Hausdorff space `X`, and suppose some open
neighborhood of `A` deformation retracts onto `A`, fixing `A` throughout. Then the third homology
of `(X, A)` with coefficients in `ZMod 2` is the third homology of `X / A`.

This is a known theorem: A. Hatcher, *Algebraic Topology*, Proposition 2.22. The proof is the
usual one. Enlarge `A` to the neighborhood `V`, excise `A`, and compare with the same steps for
the point `A / A` in `X / A`; off `A` the quotient map is a homeomorphism.

`collapse_quasiIso` shows that the quotient map itself induces a quasi-isomorphism of relative
chains, over any field. `collapse_iso` gives every positive degree. The step is degree three.

The first part, through `chain_quasiIso_of_homotopyInverse`, is barycentric subdivision, excision
and maps of pairs, copied from the merged proof `proofs/mo-314704.lean` with `private` removed and
a new namespace. The part from `Retracts` on is new here.
-/

namespace OMA.GoodPair

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e7406787e9f1449d1420d8272af75c6ecae03fa/proofs/mo-314704.lean#L17-L1689 (via LTS Wiki)
universe u

open scoped BigOperators
open Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def faceMean {ι : Type*} (v : ι → E) (s : Finset ι) : E :=
  (s.card : ℝ)⁻¹ • ∑ x ∈ s, v x

lemma faceMean_mem_convexHull {ι : Type*} (v : ι → E) {s : Finset ι}
    (hs : s.Nonempty) : faceMean v s ∈ convexHull ℝ (range v) := by
  rw [faceMean, ← show s.centerMass (fun _ => (1 : ℝ)) v =
    (s.card : ℝ)⁻¹ • ∑ x ∈ s, v x by simp [Finset.centerMass]]
  apply Finset.centerMass_mem_convexHull
  · intro i hi
    exact zero_le_one
  · simpa using (show (0 : ℝ) < s.card by exact_mod_cast hs.card_pos)
  · exact fun i _ => mem_range_self i

lemma faceMean_sdiff_sub {ι : Type*} [DecidableEq ι] (v : ι → E)
    {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t) (hu : (t \ s).Nonempty) :
    faceMean v t - faceMean v s =
      ((t \ s).card / (t.card : ℝ)) • (faceMean v (t \ s) - faceMean v s) := by
  have hs' : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have ht' : (t.card : ℝ) ≠ 0 := by exact_mod_cast (hs.mono hst).card_ne_zero
  have hu' : ((t \ s).card : ℝ) ≠ 0 := by exact_mod_cast hu.card_ne_zero
  have hcard : ((t \ s).card : ℝ) + s.card = t.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
  have hcoeff : (t.card : ℝ)⁻¹ - (s.card : ℝ)⁻¹ =
      -((t \ s).card / (t.card : ℝ) * (s.card : ℝ)⁻¹) := by
    field_simp
    linarith
  have hcoeff' : ((t \ s).card / (t.card : ℝ)) * ((t \ s).card : ℝ)⁻¹ =
      (t.card : ℝ)⁻¹ := by field_simp
  simp only [faceMean, smul_sub, smul_smul, hcoeff']
  rw [← Finset.sum_sdiff hst (f := v), smul_add, add_sub_assoc, ← sub_smul, hcoeff, neg_smul]
  rw [← sub_eq_add_neg]

lemma dist_faceMean_le {N : ℕ} (v : Fin (N + 1) → E) {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (v i) (v j) ≤ D) {s t : Finset (Fin (N + 1))}
    (hs : s.Nonempty) (hst : s ⊆ t) :
    dist (faceMean v s) (faceMean v t) ≤ (N / ((N : ℝ) + 1)) * D := by
  have hN : (0 : ℝ) ≤ N / ((N : ℝ) + 1) := by positivity
  by_cases heq : s = t
  · subst t
    simpa using mul_nonneg hN hD
  have hu : (t \ s).Nonempty := Finset.sdiff_nonempty.mpr fun hts =>
    heq (Finset.Subset.antisymm hst hts)
  have hd : dist (faceMean v (t \ s)) (faceMean v s) ≤ D := by
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := convexHull_exists_dist_ge2
      (faceMean_mem_convexHull v hu) (faceMean_mem_convexHull v hs)
    exact hij.trans (hdist i j)
  have hcoeff : ((t \ s).card / (t.card : ℝ)) ≤ N / ((N : ℝ) + 1) := by
    have ht : (0 : ℝ) < t.card := by exact_mod_cast (hs.mono hst).card_pos
    have htmax : (t.card : ℝ) ≤ N + 1 := by
      exact_mod_cast (show t.card ≤ N + 1 by simpa using Finset.card_le_univ t)
    have hsone : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have hc : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    apply (div_le_div_iff₀ ht (by positivity)).2
    nlinarith
  rw [dist_comm, dist_eq_norm_sub, faceMean_sdiff_sub v hs hst hu, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm_sub]
  exact mul_le_mul hcoeff hd dist_nonneg hN

lemma barycentric_child_bound {N : ℕ} (v : Fin (N + 1) → E) {D : ℝ}
    (hD : 0 ≤ D) (hdist : ∀ i j, dist (v i) (v j) ≤ D)
    (s : Fin (N + 1) → Finset (Fin (N + 1))) (hs : ∀ i, (s i).Nonempty)
    (hmono : ∀ i j, s i ⊆ s j ∨ s j ⊆ s i) (i j : Fin (N + 1)) :
    dist (faceMean v (s i)) (faceMean v (s j)) ≤ (N / ((N : ℝ) + 1)) * D := by
  rcases hmono i j with h | h
  · exact dist_faceMean_le v hD hdist (hs i) h
  · rw [dist_comm]
    exact dist_faceMean_le v hD hdist (hs j) h

inductive BarycentricRefinement {N : ℕ} (v : Fin (N + 1) → E) :
    ℕ → (Fin (N + 1) → E) → Prop
  | root : BarycentricRefinement v 0 v
  | child {m w} : BarycentricRefinement v m w →
      (s : Fin (N + 1) → Finset (Fin (N + 1))) →
      (∀ i, (s i).Nonempty) → (∀ i j, s i ⊆ s j ∨ s j ⊆ s i) →
      BarycentricRefinement v (m + 1) (fun i => faceMean w (s i))

lemma refinement_bound {N m : ℕ} {v w : Fin (N + 1) → E}
    (h : BarycentricRefinement v m w) {D : ℝ} (hD : 0 ≤ D)
    (hdist : ∀ i j, dist (v i) (v j) ≤ D) (i j : Fin (N + 1)) :
    dist (w i) (w j) ≤ (N / ((N : ℝ) + 1)) ^ m * D := by
  induction h generalizing i j with
  | root => simpa using hdist i j
  | @child m w h s hs hmono ih =>
    rw [pow_succ', mul_assoc]
    exact barycentric_child_bound w (by positivity) ih s hs hmono i j

lemma refinement_convexHull_subset {N m : ℕ} {v w : Fin (N + 1) → E}
    (h : BarycentricRefinement v m w) :
    convexHull ℝ (range w) ⊆ convexHull ℝ (range v) := by
  induction h with
  | root => exact Subset.rfl
  | @child m w h s hs hmono ih =>
    refine (convexHull_min ?_ (convex_convexHull ℝ (range w))).trans ih
    rintro _ ⟨i, rfl⟩
    exact faceMean_mem_convexHull w (hs i)

lemma refinement_subordinate {N : ℕ} (v : Fin (N + 1) → E)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hv : ∀ i, v i ∈ K)
    {ι : Type*} (W : ι → Set E) (hW : ∀ a, IsOpen (W a)) (hcover : K ⊆ ⋃ a, W a) :
    ∃ m, ∀ l ≥ m, ∀ w, BarycentricRefinement v l w →
      ∃ a, convexHull ℝ (range w) ⊆ W a := by
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric hK hW hcover
  let D := Metric.diam (range v)
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hdist (i j : Fin (N + 1)) : dist (v i) (v j) ≤ D :=
    Metric.dist_le_diam_of_mem (Set.finite_range v).isBounded (mem_range_self i) (mem_range_self j)
  have hq : (N / ((N : ℝ) + 1)) < 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have ht : Filter.Tendsto (fun l : ℕ => (N / ((N : ℝ) + 1)) ^ l * D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const D
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨m, fun l hl w hw => ?_⟩
  have hw₀ : w 0 ∈ K :=
    ((refinement_convexHull_subset hw).trans (convexHull_min (range_subset_iff.mpr hv) hconv))
      (subset_convexHull ℝ (range w) (mem_range_self 0))
  obtain ⟨a, ha⟩ := hballs (w 0) hw₀
  refine ⟨a, fun x hx => ha ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := convexHull_exists_dist_ge hx (w 0)
  exact Metric.mem_ball.mpr ((hi.trans (refinement_bound hw hD hdist i 0)).trans_lt (hm l hl))


lemma faceMean_map {ι κ : Type*} (v : κ → E) (f : ι ↪ κ) (s : Finset ι) :
    faceMean v (s.map f) = faceMean (v ∘ f) s := by
  simp [faceMean, Finset.sum_map]

inductive SubdivisionTerm :
    ∀ n : ℕ, (Fin (n + 1) → E) → (Fin (n + 1) → E) → Prop
  | vertex (v : Fin 1 → E) : SubdivisionTerm 0 v v
  | cone {n : ℕ} (v : Fin (n + 2) → E) (i : Fin (n + 2)) {w : Fin (n + 1) → E}
      (h : SubdivisionTerm n (v ∘ i.succAbove) w) :
      SubdivisionTerm (n + 1) v (Fin.cons (faceMean v Finset.univ) w)

lemma subdivisionTerm_nested {n : ℕ} {v w : Fin (n + 1) → E}
    (h : SubdivisionTerm n v w) :
    ∃ s : Fin (n + 1) → Finset (Fin (n + 1)),
      (∀ i, (s i).Nonempty) ∧ Antitone s ∧ w = fun i => faceMean v (s i) := by
  induction h with
  | vertex v =>
    refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
    · intro i j _
      have he : j = i := Fin.ext (by omega)
      rw [he]
    · funext i
      simp [faceMean]
  | @cone n v i w h ih =>
    obtain ⟨s, hs, hsmono, rfl⟩ := ih
    let f : Fin (n + 1) ↪ Fin (n + 2) := ⟨i.succAbove, Fin.succAbove_right_injective⟩
    let t : Fin (n + 2) → Finset (Fin (n + 2)) :=
      Fin.cons Finset.univ (fun j => (s j).map f)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact Finset.univ_nonempty
      · exact (hs k).map
    · intro j k
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun _ => Finset.subset_univ _
      · refine Fin.cases ?_ (fun k' => ?_) k
        · intro hle
          exact (not_le_of_gt (show (0 : Fin (n + 2)) < j'.succ by exact Nat.succ_pos _) hle).elim
        · intro hle
          exact Finset.map_subset_map.mpr (hsmono (Fin.succ_le_succ_iff.mp hle))
    · funext j
      refine Fin.cases rfl (fun k => ?_) j
      change faceMean (v ∘ i.succAbove) (s k) = faceMean v ((s k).map f)
      exact (faceMean_map v f (s k)).symm

end

open scoped Simplicial
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicTopology

section

abbrev tupleSSet (X : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → X
  map f := TypeCat.ofHom fun v i => v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

lemma tupleSSet_δ (X : Type u) {n : ℕ} (i : Fin (n + 2))
    (v : Fin (n + 2) → X) :
    (tupleSSet X).δ i v = v ∘ i.succAbove := rfl

def tupleSSetMap {X Y : Type u} (f : X → Y) : tupleSSet X ⟶ tupleSSet Y where
  app _ := TypeCat.ofHom fun v => f ∘ v
  naturality _ _ _ := rfl

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def affineEvaluation {ι : Type*} [Fintype ι] (v : ι → E)
    (x : stdSimplex ℝ ι) : E :=
  ∑ i, x i • v i

lemma affineEvaluation_mem {ι : Type*} [Fintype ι] {v : ι → E}
    (x : stdSimplex ℝ ι) {K : Set E} (hK : Convex ℝ K) (hv : ∀ i, v i ∈ K) :
    affineEvaluation v x ∈ K :=
  hK.sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => hv i)

lemma affineEvaluation_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → κ) (v : κ → E) (x : stdSimplex ℝ ι) :
    affineEvaluation v (stdSimplex.map f x) = affineEvaluation (v ∘ f) x := by
  classical
  simp only [affineEvaluation, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_smul, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ f (fun i => x i • v (f i))]
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

noncomputable def affineSimplex {K : Set E} (hK : Convex ℝ K)
    {n : SimplexCategory} (v : Fin (n.len + 1) → K) :
    SimplexCategory.toTop.{u}.obj n ⟶ TopCat.of K :=
  TopCat.ofHom ⟨fun x => ⟨affineEvaluation (fun i => (v i : E)) x.down,
    affineEvaluation_mem _ hK (fun i => (v i).2)⟩, by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      (((continuous_apply i).comp continuous_subtype_val).comp continuous_uliftDown).smul
        continuous_const⟩

lemma affineSimplex_map {K : Set E} (hK : Convex ℝ K)
    {m n : SimplexCategory} (f : m ⟶ n) (v : Fin (n.len + 1) → K) :
    SimplexCategory.toTop.map f ≫ affineSimplex hK v =
      affineSimplex hK (v ∘ f.toOrderHom) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  exact affineEvaluation_map f.toOrderHom _ x.down

noncomputable def affineSingular {K : Set E} (hK : Convex ℝ K) :
    tupleSSet K ⟶ TopCat.toSSet.obj (TopCat.of K) where
  app n := TypeCat.ofHom fun v => ULift.up (affineSimplex hK (n := n.unop) v)
  naturality m n f := by
    ext v
    apply ULift.ext
    exact (affineSimplex_map hK f.unop v).symm

end

section

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C]

noncomputable abbrev tupleChains (R : C) (X : Type u) :=
  (tupleSSet X).chainComplex R

noncomputable def tupleCone (R : C) {X : Type u} (a : X) (n : ℕ) :
    (tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1) :=
  ((tupleSSet X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun v => (tupleSSet X).ιChainComplex (Fin.cons a v))

lemma ι_tupleCone {R : C} {X : Type u} (a : X) {n : ℕ}
    (v : Fin (n + 1) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleCone R a n =
      (tupleSSet X).ιChainComplex (R := R) (Fin.cons a v) := by
  exact ((tupleSSet X).isColimitChainComplexXCofan R n).fac _ ⟨v⟩

lemma ι_tuple_d {R : C} {X : Type u} {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex (R := R) v ≫ (tupleChains R X).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (tupleSSet X).ιChainComplex (v ∘ i.succAbove) :=
  SSet.ιChainComplex_d (tupleSSet X) R v

noncomputable def tupleAugmentation (R : C) (X : Type u) :
    (tupleChains R X).X 0 ⟶ R :=
  ((tupleSSet X).isColimitChainComplexXCofan R 0).desc (Cofan.mk _ fun _ => 𝟙 R)

lemma ι_tupleAugmentation {R : C} {X : Type u} (v : Fin 1 → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleAugmentation R X = 𝟙 R :=
  ((tupleSSet X).isColimitChainComplexXCofan R 0).fac _ ⟨v⟩

lemma tupleBoundaryAugmentation (R : C) (X : Type u) :
    (tupleChains R X).d 1 0 ≫ tupleAugmentation R X = 0 := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [← Category.assoc, ι_tuple_d (n := 0), Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp, ι_tupleAugmentation]
  rw [Fin.sum_univ_two]
  norm_num

lemma tupleCone_zero (R : C) {X : Type u} (a : X) :
    tupleCone R a 0 ≫ (tupleChains R X).d 1 0 =
      𝟙 _ - tupleAugmentation R X ≫ (tupleSSet X).ιChainComplex (fun _ => a) := by
  apply SSet.chainComplex_hom_ext
  intro v
  rw [← Category.assoc, ι_tupleCone, ι_tuple_d]
  have h₁ : Fin.cons a v ∘ (0 : Fin 2).succAbove = v := by
    funext i
    simp
  have h₂ : Fin.cons a v ∘ (1 : Fin 2).succAbove = fun _ => a := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two, h₁, h₂, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, ι_tupleAugmentation, Category.id_comp]
  norm_num [sub_eq_add_neg]

lemma tupleCone_succ (R : C) {X : Type u} (a : X) (n : ℕ) :
    tupleCone R a (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) =
      𝟙 _ - (tupleChains R X).d (n + 1) n ≫ tupleCone R a n := by
  apply SSet.chainComplex_hom_ext
  intro v
  have h₁ : Fin.cons a v ∘ (0 : Fin (n + 3)).succAbove = v := by
    funext i
    simp
  rw [← Category.assoc, ι_tupleCone, ι_tuple_d, Fin.sum_univ_succ, h₁,
    Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ι_tuple_d]
  simp_rw [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_tupleCone]
  simp_rw [Fin.cons_comp_succ_succAbove]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ' (-1 : ℤ),
    neg_one_mul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl


noncomputable def tupleSubdivisionF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) :
    (n : ℕ) → ((tupleChains R X).X n ⟶ (tupleChains R X).X n) :=
  Nat.rec (motive := fun n => (tupleChains R X).X n ⟶ (tupleChains R X).X n)
    (𝟙 _) (fun n sd =>
      ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).desc
        (Cofan.mk _ fun v =>
          (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d (n + 1) n ≫
          sd ≫ tupleCone R (b (n + 1) v) n))

lemma ι_tupleSubdivisionF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleSubdivisionF R b (n + 1) =
      (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d (n + 1) n ≫
        tupleSubdivisionF R b n ≫ tupleCone R (b (n + 1) v) n :=
  ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).fac _ ⟨v⟩

lemma tupleSubdivisionF_comm {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (n : ℕ) :
    tupleSubdivisionF R b (n + 1) ≫ (tupleChains R X).d (n + 1) n =
      (tupleChains R X).d (n + 1) n ≫ tupleSubdivisionF R b n := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF]
    have hzero : tupleSubdivisionF R b 0 = 𝟙 _ := rfl
    simp only [hzero, Category.id_comp, Category.comp_id, Category.assoc]
    change (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d 1 0 ≫
        tupleCone R (b 1 v) 0 ≫ (tupleChains R X).d 1 0 =
      (tupleSSet X).ιChainComplex v ≫ (tupleChains R X).d 1 0
    rw [tupleCone_zero, Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      tupleBoundaryAugmentation, zero_comp, sub_zero]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF]
    simp only [Category.assoc, tupleCone_succ, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionF R b (n + 1)), ih]
    simp [Category.assoc, ← Category.assoc ((tupleChains R X).d (n + 2) (n + 1))]

noncomputable def tupleSubdivision {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) :
    tupleChains R X ⟶ tupleChains R X where
  f := tupleSubdivisionF R b
  comm' i j h := by
    change j + 1 = i at h
    subst i
    exact tupleSubdivisionF_comm R b j

noncomputable abbrev tupleMap (R : C) {X Y : Type u} (f : X → Y) :
    tupleChains R X ⟶ tupleChains R Y :=
  SSet.chainComplexMap (tupleSSetMap f) R

lemma ι_tupleMap_f (R : C) {X Y : Type u} (f : X → Y) {n : ℕ}
    (v : Fin (n + 1) → X) :
    (tupleSSet X).ιChainComplex v ≫ (tupleMap R f).f n =
      (tupleSSet Y).ιChainComplex (f ∘ v) :=
  SSet.ι_chainComplexMap_f (tupleSSet X) (tupleSSet Y) (tupleSSetMap f) R v

lemma tupleCone_natural (R : C) {X Y : Type u} (f : X → Y) (a : X) (n : ℕ) :
    tupleCone R a n ≫ (tupleMap R f).f (n + 1) =
      (tupleMap R f).f n ≫ tupleCone R (f a) n := by
  apply SSet.chainComplex_hom_ext
  intro v
  simp only [← Category.assoc, ι_tupleCone, ι_tupleMap_f, Fin.comp_cons]

lemma tupleSubdivisionF_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionF R bX n ≫ (tupleMap R f).f n =
      (tupleMap R f).f n ≫ tupleSubdivisionF R bY n := by
  induction n with
  | zero =>
    change 𝟙 _ ≫ (tupleMap R f).f 0 = (tupleMap R f).f 0 ≫ 𝟙 _
    simp
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleSubdivisionF, ← Category.assoc _ ((tupleMap R f).f _),
      ι_tupleMap_f, ι_tupleSubdivisionF]
    simp only [Category.assoc]
    rw [tupleCone_natural, hf, ← Category.assoc (tupleSubdivisionF R bX n), ih,
      Category.assoc ((tupleMap R f).f n),
      ← (tupleMap R f).comm_assoc, ← Category.assoc, ι_tupleMap_f]

theorem tupleSubdivision_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v)) :
    tupleSubdivision R bX ≫ tupleMap R f = tupleMap R f ≫ tupleSubdivision R bY := by
  ext n : 1
  exact tupleSubdivisionF_natural R f bX bY hf n


noncomputable def tupleNullHomF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X) :
    (n : ℕ) → ((tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1)) :=
  Nat.rec (motive := fun n => (tupleChains R X).X n ⟶ (tupleChains R X).X (n + 1))
    0 (fun n h =>
      ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).desc
        (Cofan.mk _ fun v =>
          (tupleSSet X).ιChainComplex v ≫
            (e.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ h) ≫
              tupleCone R (b (n + 1) v) (n + 1)))

lemma ι_tupleNullHomF {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    {n : ℕ} (v : Fin (n + 2) → X) :
    (tupleSSet X).ιChainComplex v ≫ tupleNullHomF R b e (n + 1) =
      (tupleSSet X).ιChainComplex v ≫
        (e.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n) ≫
          tupleCone R (b (n + 1) v) (n + 1) :=
  ((tupleSSet X).isColimitChainComplexXCofan R (n + 1)).fac _ ⟨v⟩

lemma tupleNullHomF_step {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (n : ℕ) (h : (tupleChains R X).d (n + 1) n ≫ e.f n =
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n ≫
        (tupleChains R X).d (n + 1) n) :
    tupleNullHomF R b e (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) +
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n = e.f (n + 1) := by
  let K := tupleChains R X
  let r := e.f (n + 1) - K.d (n + 1) n ≫ tupleNullHomF R b e n
  have hr : r ≫ K.d (n + 1) n = 0 := by
    dsimp only [r]
    rw [Preadditive.sub_comp, Category.assoc, e.comm, h, sub_self]
  have heq : tupleNullHomF R b e (n + 1) ≫ K.d (n + 2) (n + 1) = r := by
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleNullHomF]
    change ((tupleSSet X).ιChainComplex v ≫ r ≫ tupleCone R (b (n + 1) v) (n + 1)) ≫
      K.d (n + 2) (n + 1) = (tupleSSet X).ιChainComplex v ≫ r
    simp only [Category.assoc, K, tupleCone_succ, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc r, hr, zero_comp, comp_zero, sub_zero]
  rw [heq]
  exact sub_add_cancel _ _

theorem tupleNullHomF_comm {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (h₀ : e.f 0 = 0) (n : ℕ) :
    tupleNullHomF R b e (n + 1) ≫ (tupleChains R X).d (n + 2) (n + 1) +
      (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R b e n = e.f (n + 1) := by
  induction n with
  | zero =>
    apply tupleNullHomF_step
    rw [h₀]
    change _ = _ ≫ 0 ≫ _
    simp
  | succ n ih =>
    apply tupleNullHomF_step
    rw [← ih, Preadditive.comp_add, HomologicalComplex.d_comp_d_assoc, zero_comp, add_zero]

noncomputable def tupleNullHomotopy {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) (e : tupleChains R X ⟶ tupleChains R X)
    (h₀ : e.f 0 = 0) : Homotopy e 0 where
  hom i j := if h : j = i + 1 then tupleNullHomF R b e i ≫ eqToHom (congrArg _ h.symm) else 0
  zero i j h := dif_neg (fun eq => h eq.symm)
  comm i := by
    cases i with
    | zero =>
      rw [h₀, Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp
      change 0 = 0 ≫ _
      simp
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.zero_f, add_zero]
      exact ((add_comm _ _).trans (tupleNullHomF_comm R b e h₀ n)).symm

noncomputable def tupleSubdivisionHomotopy {X : Type u} (R : C)
    (b : ∀ n, (Fin (n + 1) → X) → X) : Homotopy (𝟙 _) (tupleSubdivision R b) :=
  Homotopy.equivSubZero.symm (tupleNullHomotopy R b (𝟙 _ - tupleSubdivision R b) (by
    change 𝟙 _ - 𝟙 _ = 0
    exact sub_self _))

lemma tupleNullHomF_natural (R : C) {X Y : Type u} (f : X → Y)
    (bX : ∀ n, (Fin (n + 1) → X) → X) (bY : ∀ n, (Fin (n + 1) → Y) → Y)
    (hf : ∀ n v, f (bX n v) = bY n (f ∘ v))
    (eX : tupleChains R X ⟶ tupleChains R X) (eY : tupleChains R Y ⟶ tupleChains R Y)
    (he : eX ≫ tupleMap R f = tupleMap R f ≫ eY) (n : ℕ) :
    tupleNullHomF R bX eX n ≫ (tupleMap R f).f (n + 1) =
      (tupleMap R f).f n ≫ tupleNullHomF R bY eY n := by
  induction n with
  | zero =>
    change 0 ≫ _ = _ ≫ 0
    simp
  | succ n ih =>
    let g := tupleMap R f
    have hE : eX.f (n + 1) ≫ g.f (n + 1) = g.f (n + 1) ≫ eY.f (n + 1) :=
      congrArg (fun h => HomologicalComplex.Hom.f h (n + 1)) he
    have hR :
        (eX.f (n + 1) - (tupleChains R X).d (n + 1) n ≫ tupleNullHomF R bX eX n) ≫
          g.f (n + 1) =
        g.f (n + 1) ≫ (eY.f (n + 1) -
          (tupleChains R Y).d (n + 1) n ≫ tupleNullHomF R bY eY n) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hE, Category.assoc, ih,
        ← g.comm_assoc]
    apply SSet.chainComplex_hom_ext
    intro v
    rw [← Category.assoc, ι_tupleNullHomF, ← Category.assoc _ ((tupleMap R f).f _),
      ι_tupleMap_f, ι_tupleNullHomF]
    simp only [Category.assoc]
    rw [tupleCone_natural, hf]
    rw [← Category.assoc _ (g.f (n + 1)), hR]
    simp only [Category.assoc]
    change (tupleSSet X).ιChainComplex v ≫ (tupleMap R f).f (n + 1) ≫ _ = _
    rw [← Category.assoc, ι_tupleMap_f]

noncomputable def uniformSimplex (n : ℕ) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨fun _ => ((n + 1 : ℕ) : ℝ)⁻¹, fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)⟩

noncomputable def simplexBlend (N : SimplexCategory) {n : ℕ}
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (w : stdSimplex ℝ (Fin (n + 1))) : SimplexCategory.toTop.{u}.obj N :=
  ULift.up ⟨affineEvaluation (fun i => (v i).down.val) w,
    affineEvaluation_mem w (convex_stdSimplex ℝ _) (fun i => (v i).down.property)⟩

lemma simplexBlend_natural {M N : SimplexCategory} (f : M ⟶ N) {n : ℕ}
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj M)
    (w : stdSimplex ℝ (Fin (n + 1))) :
    SimplexCategory.toTop.map f (simplexBlend M v w) =
      simplexBlend N (SimplexCategory.toTop.map f ∘ v) w := by
  apply ULift.ext
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f.toOrderHom (affineEvaluation _ w) =
    affineEvaluation (fun i => FunOnFinite.linearMap ℝ ℝ f.toOrderHom (v i).down.val) w
  simp only [affineEvaluation, map_sum, map_smul]

noncomputable def simplexMean (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) : SimplexCategory.toTop.{u}.obj N :=
  simplexBlend N v (uniformSimplex n)

noncomputable def simplexVertices (N : SimplexCategory) :
    Fin (N.len + 1) → SimplexCategory.toTop.{u}.obj N :=
  fun i => ULift.up (stdSimplex.vertex i)

lemma simplexVertices_natural {M N : SimplexCategory} (f : M ⟶ N) :
    (SimplexCategory.toTop.{u}.map f) ∘ simplexVertices M =
      simplexVertices N ∘ f.toOrderHom := by
  funext i
  apply ULift.ext
  exact stdSimplex.map_vertex _ _

noncomputable def simplexAffine (N : SimplexCategory) :
    tupleSSet (SimplexCategory.toTop.{u}.obj N) ⟶
      TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N) where
  app L := TypeCat.ofHom fun v => ULift.up
    (TopCat.ofHom ⟨fun w => simplexBlend N v w.down, by
      apply continuous_uliftUp.comp
      apply Continuous.subtype_mk
      exact continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp continuous_subtype_val).comp continuous_uliftDown).smul
          continuous_const⟩)
  naturality M L f := by
    ext v
    apply ULift.ext
    apply TopCat.ext
    intro w
    apply ULift.ext
    apply Subtype.ext
    exact (affineEvaluation_map f.unop.toOrderHom (fun i => (v i).down.val) w.down).symm

lemma simplexAffine_natural {M N : SimplexCategory} (f : M ⟶ N) :
    simplexAffine M ≫ TopCat.toSSet.map (SimplexCategory.toTop.{u}.map f) =
      tupleSSetMap (SimplexCategory.toTop.{u}.map f) ≫ simplexAffine N := by
  ext L v
  apply ULift.ext
  apply TopCat.ext
  intro w
  exact simplexBlend_natural f v w.down

noncomputable abbrev singularChains (R : C) (X : TopCat.{u}) :=
  (TopCat.toSSet.obj X).chainComplex R

noncomputable abbrev singularMap (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    singularChains R X ⟶ singularChains R Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) R

noncomputable def simplexSubdivisionMap (R : C) (N : SimplexCategory) :
    tupleChains R (SimplexCategory.toTop.{u}.obj N) ⟶
      singularChains R (SimplexCategory.toTop.{u}.obj N) :=
  tupleSubdivision R (simplexMean N) ≫ SSet.chainComplexMap (simplexAffine N) R

lemma simplexSubdivisionMap_natural (R : C) {M N : SimplexCategory} (f : M ⟶ N) :
    simplexSubdivisionMap R M ≫ singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ simplexSubdivisionMap R N := by
  let F := (SSet.chainComplexFunctor C).obj R
  have e : SSet.chainComplexMap (simplexAffine M) R ≫
      singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, simplexAffine_natural]
  unfold simplexSubdivisionMap
  rw [Category.assoc, e, ← Category.assoc, tupleSubdivision_natural]
  · rw [Category.assoc]
  · exact fun n v => simplexBlend_natural f v (uniformSimplex n)


noncomputable def simplexSubdivisionGenerator (R : C) (n : ℕ) :
    R ⟶ (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X n :=
  (tupleSSet _).ιChainComplex (simplexVertices ⦋n⦌) ≫
    (simplexSubdivisionMap R ⦋n⦌).f n

lemma simplexSubdivision_face (R : C) (n : ℕ) (i : Fin (n + 2)) :
    simplexSubdivisionGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n =
      (tupleSSet _).ιChainComplex ((simplexVertices ⦋n + 1⦌) ∘ i.succAbove) ≫
        (simplexSubdivisionMap R ⦋n + 1⦌).f n := by
  unfold simplexSubdivisionGenerator
  rw [Category.assoc]
  have hn := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (simplexSubdivisionMap_natural R (SimplexCategory.δ i))
  change (simplexSubdivisionMap R ⦋n⦌).f n ≫
      (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n =
    (tupleMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n ≫
      (simplexSubdivisionMap R ⦋n + 1⦌).f n at hn
  rw [hn, ← Category.assoc, ι_tupleMap_f, simplexVertices_natural]
  rfl

lemma simplexSubdivision_boundary (R : C) (n : ℕ) :
    simplexSubdivisionGenerator R (n + 1) ≫
        (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (simplexSubdivisionGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f n) := by
  simp_rw [simplexSubdivision_face]
  unfold simplexSubdivisionGenerator
  rw [Category.assoc, (simplexSubdivisionMap R ⦋n + 1⦌).comm, ← Category.assoc,
    ι_tuple_d, Preadditive.sum_comp]
  simp_rw [Preadditive.zsmul_comp]

noncomputable def singularSubdivisionF (R : C) (X : TopCat.{u}) (n : ℕ) :
    (singularChains R X).X n ⟶ (singularChains R X).X n :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun σ => simplexSubdivisionGenerator R n ≫ (singularMap R σ.down).f n)

lemma ι_singularSubdivisionF (R : C) (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularSubdivisionF R X n =
      simplexSubdivisionGenerator R n ≫ (singularMap R σ.down).f n :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).fac _ ⟨σ⟩

lemma singularSubdivisionF_comm (R : C) (X : TopCat.{u}) (n : ℕ) :
    singularSubdivisionF R X (n + 1) ≫ (singularChains R X).d (n + 1) n =
      (singularChains R X).d (n + 1) n ≫ singularSubdivisionF R X n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  let f : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌ ⟶ X := σ.down
  rw [← Category.assoc, ι_singularSubdivisionF]
  change (simplexSubdivisionGenerator R (n + 1) ≫ (singularMap R f).f (n + 1)) ≫ _ = _
  rw [Category.assoc, (singularMap R f).comm, ← Category.assoc, simplexSubdivision_boundary,
    Preadditive.sum_comp, ← Category.assoc _ ((singularChains R X).d _ _),
    SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_singularSubdivisionF]
  apply Finset.sum_congr rfl
  intro i _
  rw [Category.assoc]
  congr 2
  let G := TopCat.toSSet ⋙ (SSet.chainComplexFunctor C).obj R
  exact (congrArg (fun g => HomologicalComplex.Hom.f g n)
    (G.map_comp (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) f)).symm


noncomputable def singularSubdivision (R : C) (X : TopCat.{u}) :
    singularChains R X ⟶ singularChains R X where
  f := singularSubdivisionF R X
  comm' i j h := by
    change j + 1 = i at h
    subst i
    exact singularSubdivisionF_comm R X j


lemma singularMap_comp (R : C) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularMap R (f ≫ g) = singularMap R f ≫ singularMap R g :=
  (TopCat.toSSet ⋙ (SSet.chainComplexFunctor C).obj R).map_comp f g

lemma singularSubdivision_natural (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    singularSubdivision R X ≫ singularMap R f = singularMap R f ≫ singularSubdivision R Y := by
  ext n : 1
  change singularSubdivisionF R X n ≫ (singularMap R f).f n =
    (singularMap R f).f n ≫ singularSubdivisionF R Y n
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularSubdivisionF,
    ← Category.assoc _ ((singularMap R f).f n), SSet.ι_chainComplexMap_f,
    ι_singularSubdivisionF, Category.assoc]
  congr 1
  let σ' : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := σ.down
  exact (congrArg (fun g => HomologicalComplex.Hom.f g n) (singularMap_comp R σ' f)).symm

noncomputable def simplexNullHomMap (R : C) (N : SimplexCategory) (n : ℕ) :
    (tupleChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶
      (singularChains R (SimplexCategory.toTop.{u}.obj N)).X (n + 1) :=
  tupleNullHomF R (simplexMean N) (𝟙 _ - tupleSubdivision R (simplexMean N)) n ≫
    (SSet.chainComplexMap (simplexAffine N) R).f (n + 1)

lemma simplexNullHomMap_natural (R : C) {M N : SimplexCategory} (f : M ⟶ N)
    (n : ℕ) :
    simplexNullHomMap R M n ≫ (singularMap R (SimplexCategory.toTop.{u}.map f)).f (n + 1) =
      (tupleMap R (SimplexCategory.toTop.{u}.map f)).f n ≫ simplexNullHomMap R N n := by
  let F := (SSet.chainComplexFunctor C).obj R
  have e : SSet.chainComplexMap (simplexAffine M) R ≫
      singularMap R (SimplexCategory.toTop.{u}.map f) =
      tupleMap R (SimplexCategory.toTop.{u}.map f) ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp, simplexAffine_natural]
  have en := congrArg (fun g => HomologicalComplex.Hom.f g (n + 1)) e
  have hf : ∀ n v, SimplexCategory.toTop.{u}.map f (simplexMean M n v) =
      simplexMean N n (SimplexCategory.toTop.{u}.map f ∘ v) :=
    fun n v => simplexBlend_natural f v (uniformSimplex n)
  unfold simplexNullHomMap
  rw [Category.assoc, show _ ≫ _ = _ ≫ _ from en, ← Category.assoc,
    tupleNullHomF_natural R _ _ _ hf, Category.assoc]
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
    tupleSubdivision_natural R _ _ _ hf]

noncomputable def simplexNullHomGenerator (R : C) (n : ℕ) :
    R ⟶ (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n⦌)).X (n + 1) :=
  (tupleSSet _).ιChainComplex (simplexVertices ⦋n⦌) ≫ simplexNullHomMap R ⦋n⦌ n

lemma simplexNullHom_face (R : C) (n : ℕ) (i : Fin (n + 2)) :
    simplexNullHomGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1) =
      (tupleSSet _).ιChainComplex ((simplexVertices ⦋n + 1⦌) ∘ i.succAbove) ≫
        simplexNullHomMap R ⦋n + 1⦌ n := by
  unfold simplexNullHomGenerator
  rw [Category.assoc, simplexNullHomMap_natural, ← Category.assoc, ι_tupleMap_f,
    simplexVertices_natural]
  rfl

noncomputable abbrev simplexIdentity (N : SimplexCategory) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)).obj (Opposite.op N) :=
  ULift.up (𝟙 (SimplexCategory.toTop.{u}.obj N))

lemma simplexAffine_vertices (N : SimplexCategory) :
    (simplexAffine.{u} N).app (Opposite.op N) (simplexVertices N) = simplexIdentity.{u} N := by
  apply ULift.ext
  apply TopCat.ext
  intro x
  apply ULift.ext
  apply Subtype.ext
  funext i
  change (simplexBlend.{u} N (simplexVertices.{u} N) x.down).down.val i = x.down.val i
  unfold simplexBlend simplexVertices affineEvaluation
  simp only [Finset.sum_apply, Pi.smul_apply]
  simp [stdSimplex.vertex, Pi.single_apply, smul_eq_mul]
  rfl

lemma simplexNullHom_boundary (R : C) (n : ℕ) :
    simplexNullHomGenerator R (n + 1) ≫
        (singularChains R (SimplexCategory.toTop.{u}.obj ⦋n + 1⦌)).d (n + 2) (n + 1) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (simplexNullHomGenerator R n ≫
        (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1)) =
      (TopCat.toSSet.obj _).ιChainComplex (simplexIdentity.{u} ⦋n + 1⦌) -
        simplexSubdivisionGenerator R (n + 1) := by
  let N : SimplexCategory := ⦋n + 1⦌
  let A := SSet.chainComplexMap (simplexAffine N) R
  let T := tupleChains R (SimplexCategory.toTop.{u}.obj N)
  let K := singularChains R (SimplexCategory.toTop.{u}.obj N)
  let e : T ⟶ T := 𝟙 _ - tupleSubdivision R (simplexMean N)
  let H := tupleNullHomF R (simplexMean N) e
  let v := simplexVertices N
  let ι := (tupleSSet _).ιChainComplex (R := R) v
  have h₀ : e.f 0 = 0 := by
    change 𝟙 _ - 𝟙 _ = 0
    exact sub_self _
  have h := tupleNullHomF_comm R (simplexMean N) e h₀ n
  have h' := congrArg (fun m => ι ≫ m ≫ A.f (n + 1)) h
  rw [Preadditive.add_comp, Preadditive.comp_add] at h'
  simp only [Category.assoc] at h'
  change ι ≫ H (n + 1) ≫ T.d (n + 2) (n + 1) ≫ A.f (n + 1) +
    ι ≫ T.d (n + 1) n ≫ H n ≫ A.f (n + 1) = ι ≫ e.f (n + 1) ≫ A.f (n + 1) at h'
  rw [← A.comm] at h'
  have hd : ι ≫ T.d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (tupleSSet _).ιChainComplex (R := R) (v ∘ i.succAbove) :=
    ι_tuple_d (R := R) v
  rw [← Category.assoc ι (T.d (n + 1) n), hd, Preadditive.sum_comp] at h'
  simp only [Preadditive.zsmul_comp, Category.assoc] at h'
  simp_rw [simplexNullHom_face]
  have hr : ι ≫ e.f (n + 1) ≫ A.f (n + 1) =
      (TopCat.toSSet.obj _).ιChainComplex (simplexIdentity.{u} ⦋n + 1⦌) -
        simplexSubdivisionGenerator R (n + 1) := by
    change ι ≫ (𝟙 _ - (tupleSubdivision R (simplexMean N)).f (n + 1)) ≫ A.f (n + 1) = _
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp]
    change ((tupleSSet _).ιChainComplex v ≫ (SSet.chainComplexMap (simplexAffine N) R).f (n + 1)) - _ = _
    rw [SSet.ι_chainComplexMap_f, simplexAffine_vertices]
    rfl
  rw [hr] at h'
  simpa only [simplexNullHomGenerator, simplexNullHomMap, Category.assoc] using h'

noncomputable def singularNullHomF (R : C) (X : TopCat.{u}) (n : ℕ) :
    (singularChains R X).X n ⟶ (singularChains R X).X (n + 1) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).desc
    (Cofan.mk _ fun σ => simplexNullHomGenerator R n ≫ (singularMap R σ.down).f (n + 1))

lemma ι_singularNullHomF (R : C) (X : TopCat.{u}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ singularNullHomF R X n =
      simplexNullHomGenerator R n ≫ (singularMap R σ.down).f (n + 1) :=
  ((TopCat.toSSet.obj X).isColimitChainComplexXCofan R n).fac _ ⟨σ⟩

lemma singularNullHomF_natural (R : C) {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    singularNullHomF R X n ≫ (singularMap R f).f (n + 1) =
      (singularMap R f).f n ≫ singularNullHomF R Y n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, ι_singularNullHomF,
    ← Category.assoc _ ((singularMap R f).f n), SSet.ι_chainComplexMap_f,
    ι_singularNullHomF, Category.assoc]
  congr 1
  let σ' : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := σ.down
  exact (congrArg (fun g => HomologicalComplex.Hom.f g (n + 1)) (singularMap_comp R σ' f)).symm

lemma singularNullHomF_zero (R : C) (X : TopCat.{u}) : singularNullHomF R X 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [ι_singularNullHomF, comp_zero]
  unfold simplexNullHomGenerator simplexNullHomMap
  rw [show tupleNullHomF R (simplexMean ⦋0⦌)
    (𝟙 _ - tupleSubdivision R (simplexMean ⦋0⦌)) 0 = 0 from rfl]
  simp

lemma singularSubdivision_zero (R : C) (X : TopCat.{u}) :
    (singularSubdivision R X).f 0 = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro σ
  change _ ≫ singularSubdivisionF R X 0 = _
  rw [ι_singularSubdivisionF, Category.comp_id]
  simp only [simplexSubdivisionGenerator, simplexSubdivisionMap, HomologicalComplex.comp_f]
  change (_ ≫ (𝟙 _ ≫ _)) ≫ _ = _
  rw [Category.id_comp, SSet.ι_chainComplexMap_f, simplexAffine_vertices, SSet.ι_chainComplexMap_f]
  change (TopCat.toSSet.obj X).ιChainComplex (ULift.up (𝟙 _ ≫ σ.down)) = _
  rw [Category.id_comp]
  rfl

lemma singularNullHomF_comm (R : C) (X : TopCat.{u}) (n : ℕ) :
    singularNullHomF R X (n + 1) ≫ (singularChains R X).d (n + 2) (n + 1) +
      (singularChains R X).d (n + 1) n ≫ singularNullHomF R X n =
      𝟙 _ - (singularSubdivision R X).f (n + 1) := by
  apply SSet.chainComplex_hom_ext
  intro σ
  let f : SimplexCategory.toTop.{u}.obj ⦋n + 1⦌ ⟶ X := σ.down
  let F := singularMap R f
  have h := congrArg (fun m => m ≫ F.f (n + 1)) (simplexNullHom_boundary R n)
  rw [Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sub_comp] at h
  simp only [Preadditive.zsmul_comp, Category.assoc] at h
  rw [← F.comm, SSet.ι_chainComplexMap_f] at h
  have hσ : (TopCat.toSSet.map f).app _ (simplexIdentity ⦋n + 1⦌) = σ := by
    change ULift.up (𝟙 _ ≫ σ.down) = σ
    rw [Category.id_comp]
    rfl
  rw [hσ] at h
  rw [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc _ (singularNullHomF R X (n + 1)), ι_singularNullHomF,
    ← Category.assoc _ ((singularChains R X).d _ _), SSet.ιChainComplex_d,
    Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_singularNullHomF]
  change _ = _ - _ ≫ singularSubdivisionF R X (n + 1)
  rw [ι_singularSubdivisionF]
  convert h using 2 <;> try simp only [Category.assoc] <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun t => (-1 : ℤ) ^ i.val • t)
  have hf := congrArg (fun g => HomologicalComplex.Hom.f g (n + 1))
    (singularMap_comp R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i)) f)
  change (singularMap R (_ ≫ f)).f (n + 1) =
    (singularMap R (SimplexCategory.toTop.{u}.map (SimplexCategory.δ i))).f (n + 1) ≫
      F.f (n + 1) at hf
  rw [← hf]
  rfl


lemma simplexBlend_assoc (M N : SimplexCategory)
    (v : Fin (M.len + 1) → SimplexCategory.toTop.{u}.obj N) {n : ℕ}
    (a : Fin (n + 1) → SimplexCategory.toTop.{u}.obj M)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    simplexBlend N v (simplexBlend M a x).down =
      simplexBlend N (fun j => simplexBlend N v (a j).down) x := by
  apply ULift.ext
  apply Subtype.ext
  funext i
  change (∑ j : Fin (M.len + 1),
      (∑ l : Fin (n + 1), x.val l • (a l).down.val) j • (v j).down.val :
        Fin (N.len + 1) → ℝ) i =
    (∑ l : Fin (n + 1), x.val l •
      (∑ j : Fin (M.len + 1), (a l).down.val j • (v j).down.val) :
        Fin (N.len + 1) → ℝ) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma simplexBlend_vertex (M N : SimplexCategory)
    (v : Fin (M.len + 1) → SimplexCategory.toTop.{u}.obj N) (i : Fin (M.len + 1)) :
    simplexBlend N v (stdSimplex.vertex i) = v i := by
  apply ULift.ext
  apply Subtype.ext
  funext j
  change ((∑ l, (stdSimplex.vertex i).val l • (v l).down.val) : Fin (N.len + 1) → ℝ) j =
    (v i).down.val j
  simp [Finset.sum_apply, stdSimplex.vertex, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
    ite_apply]

lemma ι_affine_singularSubdivision (R : C) (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) :
    (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)).ιChainComplex
        ((simplexAffine N).app _ v) ≫ singularSubdivisionF R _ n =
      (tupleSSet _).ιChainComplex v ≫ (simplexSubdivisionMap R N).f n := by
  let M : SimplexCategory := ⦋n⦌
  let σ : (TopCat.toSSet.obj (SimplexCategory.toTop.{u}.obj N)) _⦋n⦌ :=
    (simplexAffine N).app _ v
  let f : SimplexCategory.toTop.{u}.obj M ⟶ SimplexCategory.toTop.{u}.obj N := σ.down
  have hf (x : SimplexCategory.toTop.{u}.obj M) : f x = simplexBlend N v x.down := rfl
  have hblend (p : ℕ) (a : Fin (p + 1) → SimplexCategory.toTop.{u}.obj M)
      (x : stdSimplex ℝ (Fin (p + 1))) :
      f (simplexBlend M a x) = simplexBlend N (f ∘ a) x :=
    (hf _).trans (simplexBlend_assoc M N v a x)
  have ha : simplexAffine M ≫ TopCat.toSSet.map f = tupleSSetMap f ≫ simplexAffine N := by
    ext L a
    apply ULift.ext
    apply TopCat.ext
    intro x
    exact hblend L.unop.len a x.down
  let G := (SSet.chainComplexFunctor C).obj R
  have he : SSet.chainComplexMap (simplexAffine M) R ≫ singularMap R f =
      tupleMap R f ≫ SSet.chainComplexMap (simplexAffine N) R := by
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
    rw [← G.map_comp, ← G.map_comp, ha]
  have hn : simplexSubdivisionMap R M ≫ singularMap R f =
      tupleMap R f ≫ simplexSubdivisionMap R N := by
    unfold simplexSubdivisionMap
    rw [Category.assoc, he, ← Category.assoc, tupleSubdivision_natural, Category.assoc]
    exact fun p a => hblend p a (uniformSimplex p)
  have hv : f ∘ simplexVertices M = v := by
    funext i
    exact (hf _).trans (simplexBlend_vertex M N v i)
  rw [ι_singularSubdivisionF]
  unfold simplexSubdivisionGenerator
  rw [Category.assoc]
  change _ ≫ (simplexSubdivisionMap R M ≫ singularMap R f).f n = _
  rw [hn]
  change _ ≫ (tupleMap R f).f n ≫ _ = _
  rw [← Category.assoc, ι_tupleMap_f, hv]

abbrev simplexCoords (N : SimplexCategory) (x : SimplexCategory.toTop.{u}.obj N) :
    Fin (N.len + 1) → ℝ := x.down.val

lemma simplexMean_coords (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) :
    simplexCoords N (simplexMean N n v) = faceMean (simplexCoords N ∘ v) Finset.univ := by
  change (∑ i, (((n + 1 : ℕ) : ℝ)⁻¹) • simplexCoords N (v i)) = _
  rw [faceMean, Finset.smul_sum]
  simp only [Finset.card_univ, Fintype.card_fin, Function.comp_apply]

lemma subdivided_tuple_zero_of_terms (R : C) (N : SimplexCategory)
    (n : ℕ) (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N) {Y : C}
    (g : (tupleChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶ Y)
    (h : ∀ w : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N,
      SubdivisionTerm n (simplexCoords N ∘ v) (simplexCoords N ∘ w) →
        (tupleSSet _).ιChainComplex (R := R) w ≫ g = 0) :
    (tupleSSet _).ιChainComplex (R := R) v ≫ tupleSubdivisionF R (simplexMean N) n ≫ g = 0 := by
  induction n with
  | zero =>
    change (tupleSSet _).ιChainComplex v ≫ (𝟙 _) ≫ g = 0
    rw [Category.id_comp]
    exact h v (.vertex _)
  | succ n ih =>
    rw [← Category.assoc, ι_tupleSubdivisionF]
    simp only [Category.assoc]
    rw [← Category.assoc _ ((tupleChains R _).d _ _), ι_tuple_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp]
    apply Finset.sum_eq_zero
    intro i _
    have hi := ih (v ∘ i.succAbove) (tupleCone R (simplexMean N (n + 1) v) n ≫ g) (by
      intro w hw
      rw [← Category.assoc, ι_tupleCone]
      apply h
      have hw' : SubdivisionTerm n ((simplexCoords N ∘ v) ∘ i.succAbove) (simplexCoords N ∘ w) :=
        hw
      convert SubdivisionTerm.cone (simplexCoords N ∘ v) i hw' using 1
      funext j
      refine Fin.cases (simplexMean_coords N (n + 1) v) (fun _ => rfl) j)
    rw [hi, smul_zero]

lemma refinement_next_of_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {a v w : Fin (n + 1) → E} (hv : BarycentricRefinement a m v)
    (h : SubdivisionTerm n v w) : BarycentricRefinement a (m + 1) w := by
  obtain ⟨s, hs, hmono, rfl⟩ := subdivisionTerm_nested h
  refine BarycentricRefinement.child hv s hs ?_
  intro i j
  rcases le_total i j with h | h
  · exact Or.inr (hmono h)
  · exact Or.inl (hmono h)

noncomputable def singularSubdivisionEnd (R : C) (X : TopCat.{u}) :
    End (singularChains R X) := singularSubdivision R X

lemma iterated_subdivision_zero (R : C) (N : SimplexCategory) (n p : ℕ)
    (a : Fin (n + 1) → (Fin (N.len + 1) → ℝ)) {Y : C}
    (g : (singularChains R (SimplexCategory.toTop.{u}.obj N)).X n ⟶ Y)
    (l : ℕ) (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (hv : BarycentricRefinement a l (simplexCoords N ∘ v))
    (h : ∀ w : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N,
      BarycentricRefinement a (l + p) (simplexCoords N ∘ w) →
        (TopCat.toSSet.obj _).ιChainComplex ((simplexAffine N).app _ w) ≫ g = 0) :
    (TopCat.toSSet.obj _).ιChainComplex ((simplexAffine N).app _ v) ≫
      (singularSubdivisionEnd R (SimplexCategory.toTop.{u}.obj N) ^ p : End _).f n ≫ g = 0 := by
  induction p generalizing l v with
  | zero =>
    simpa only [pow_zero, End.one_def, HomologicalComplex.id_f, Category.id_comp] using h v hv
  | succ p ih =>
    let S := singularSubdivisionEnd R (SimplexCategory.toTop.{u}.obj N)
    rw [pow_succ, End.mul_def, HomologicalComplex.comp_f]
    change _ ≫ (singularSubdivisionF R _ n ≫ (S ^ p : End _).f n) ≫ g = 0
    rw [Category.assoc, ← Category.assoc _ (singularSubdivisionF R _ n),
      ι_affine_singularSubdivision]
    simp only [simplexSubdivisionMap, HomologicalComplex.comp_f, Category.assoc]
    change (tupleSSet _).ιChainComplex v ≫ tupleSubdivisionF R (simplexMean N) n ≫
      (SSet.chainComplexMap (simplexAffine N) R).f n ≫ (S ^ p : End _).f n ≫ g = 0
    apply subdivided_tuple_zero_of_terms
    intro w hw
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    apply ih (l + 1) w (refinement_next_of_term hv hw)
    intro t ht
    exact h t (by simpa only [Nat.add_assoc, Nat.add_comm 1 p] using ht)

lemma simplex_affine_range_coords (N : SimplexCategory) (n : ℕ)
    (v : Fin (n + 1) → SimplexCategory.toTop.{u}.obj N)
    (x : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    simplexCoords N (simplexBlend N v x.down) ∈ convexHull ℝ (range (simplexCoords N ∘ v)) :=
  affineEvaluation_mem _ (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (mem_range_self i))


end

section

open HomologicalComplex

theorem acyclic_of_locally_nilpotent {k : Type u} [Field k]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) (s : End K)
    (hid : ∀ i : ℕ, homologyMap s i = 𝟙 _)
    (hnil : ∀ (i : ℕ) (x : K.X i), ∃ m : ℕ, (s ^ m : End K).f i x = 0) :
    K.Acyclic := by
  intro i
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  ext y
  change y = 0
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).1 inferInstance y
  obtain ⟨m, hm⟩ := hnil i (K.iCycles i x)
  have hpow (m : ℕ) : homologyMap (s ^ m : End K) i = 𝟙 _ := by
    induction m with
    | zero => simp [End.one_def]
    | succ m ih => simp [pow_succ, End.mul_def, homologyMap_comp, ih, hid]
  have hx : cyclesMap (s ^ m : End K) i x = 0 := by
    apply (ModuleCat.mono_iff_injective (K.iCycles i)).1 inferInstance
    rw [map_zero]
    change (cyclesMap (s ^ m : End K) i ≫ K.iCycles i) x = 0
    rw [cyclesMap_i, ModuleCat.comp_apply, hm]
  have hh := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homologyπ_naturality (φ := (s ^ m : End K)) (i := i))) x
  change (K.homologyπ i ≫ homologyMap (s ^ m : End K) i) x =
    (cyclesMap (s ^ m : End K) i ≫ K.homologyπ i) x at hh
  rw [hpow, Category.comp_id, ModuleCat.comp_apply, hx, map_zero] at hh
  exact hh

theorem acyclic_of_locally_nilpotent_homotopic {k : Type u} [Field k]
    (K : ChainComplex (ModuleCat.{u} k) ℕ) (s : End K) (H : Homotopy s (𝟙 K))
    (hnil : ∀ (i : ℕ) (x : K.X i), ∃ m : ℕ, (s ^ m : End K).f i x = 0) :
    K.Acyclic :=
  acyclic_of_locally_nilpotent K s (fun i => (H.homologyMap_eq i).trans (homologyMap_id _ _)) hnil


lemma locally_nilpotent_on_quotient_of_generators {k : Type u} [Field k]
    (S : SSet.{u}) (Q : ChainComplex (ModuleCat.{u} k) ℕ)
    (π : S.chainComplex (ModuleCat.of k k) ⟶ Q) (s : End Q) [∀ i, Epi (π.f i)]
    (hgen : ∀ (i : ℕ) (v : S _⦋i⦌), ∃ m : ℕ,
      S.ιChainComplex v ≫ π.f i ≫ (s ^ m : End Q).f i = 0) :
    ∀ (i : ℕ) (x : Q.X i), ∃ m : ℕ, (s ^ m : End Q).f i x = 0 := by
  intro i x
  let P := ModuleCat.finsuppCoconeIsColimit k k (S _⦋i⦌)
  let T := S.isColimitChainComplexXCofan (ModuleCat.of k k) i
  let e : ModuleCat.of k ((S _⦋i⦌) →₀ k) ≅ (S.chainComplex (ModuleCat.of k k)).X i :=
    P.coconePointUniqueUpToIso T
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (π.f i)).1 inferInstance x
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).1 inferInstance x
  have extend (x : Q.X i) (a b : ℕ) (hab : a ≤ b)
      (h : (s ^ a : End Q).f i x = 0) : (s ^ b : End Q).f i x = 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_comm a d, pow_add, End.mul_def]
    change ((s ^ a : End Q).f i ≫ (s ^ d : End Q).f i) x = 0
    rw [ModuleCat.comp_apply, h, map_zero]
  have he (v : S _⦋i⦌) (r : k) : e.hom (Finsupp.single v r) = (S.ιChainComplex (R := ModuleCat.of k k) v) r := by
    have heq := P.comp_coconePointUniqueUpToIso_hom T ⟨v⟩
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom heq) r
  change ∃ m : ℕ, (s ^ m : End Q).f i (π.f i (e.hom w)) = 0
  induction w using Finsupp.induction_linear with
  | zero =>
    refine ⟨0, ?_⟩
    change ((s ^ 0 : End Q).f i).hom ((π.f i).hom (e.hom.hom 0)) = 0
    rw [map_zero, map_zero, map_zero]
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, ?_⟩
    change ((s ^ max a b : End Q).f i).hom ((π.f i).hom (e.hom.hom (p + q))) = 0
    simp only [map_add]
    rw [extend _ _ _ (le_max_left _ _) ha, extend _ _ _ (le_max_right _ _) hb, add_zero]
  | single v r =>
    obtain ⟨m, hm⟩ := hgen i v
    refine ⟨m, ?_⟩
    rw [he]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hm) r

lemma quasiIso_of_acyclic_cokernel {C : Type*} [Category C] [Abelian C]
    {K L : ChainComplex C ℕ} (f : K ⟶ L) [Mono f]
    (h : (cokernel f).Acyclic) : QuasiIso f := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hs : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have he : Epi (homologyMap f n) :=
    (hs.homology_exact₂ n).epi_f_iff.mpr ((h n).isZero_homology.eq_of_tgt _ _)
  have hm : Mono (homologyMap f n) :=
    (hs.homology_exact₁ (n + 1) n (by rfl)).mono_g_iff.mpr
      ((h (n + 1)).isZero_homology.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

abbrev simplexHom {X : TopCat.{u}} {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) : SimplexCategory.toTop.{u}.obj n.unop ⟶ X :=
  σ.down

def smallSingularSet (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) :
    (TopCat.toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ i, range (simplexHom σ) ⊆ V i}
  map f := by
    intro σ h
    have hsub : range (simplexHom ((TopCat.toSSet.obj X).map f σ)) ⊆ range (simplexHom σ) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨SimplexCategory.toTop.map f.unop x, rfl⟩
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hsub.trans hi⟩

noncomputable abbrev smallChainIncl (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :=
  SSet.chainComplexMap (smallSingularSet X V).ι (ModuleCat.of k k)

lemma smallChainIncl_mono (k : Type u) [Field k] (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) :
    Mono (smallChainIncl k X V) := by
  let A := smallSingularSet X V
  let P := sigmaConst.{u}.obj (ModuleCat.of k k)
  let G := alternatingFaceMapComplex (ModuleCat.{u} k)
  haveI : Mono (Functor.whiskerRight A.ι P) := inferInstance
  exact Functor.map_mono G (Functor.whiskerRight A.ι P)


lemma smallGenerator_zero_in_quotient (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌)
    (hσ : ∃ i, range (simplexHom σ) ⊆ V i) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  let A := smallSingularSet X V
  let a : A.toSSet _⦋n⦌ := ⟨σ, hσ⟩
  have e :=
    SSet.ι_chainComplexMap_f A.toSSet (TopCat.toSSet.obj X) A.ι (ModuleCat.of k k) a
  change A.toSSet.ιChainComplex a ≫ (smallChainIncl k X V).f n =
    (TopCat.toSSet.obj X).ιChainComplex σ at e
  rw [← e, Category.assoc]
  have hz := congrArg (fun f => HomologicalComplex.Hom.f f n)
    (cokernel.condition (smallChainIncl k X V))
  change (smallChainIncl k X V).f n ≫ (cokernel.π (smallChainIncl k X V)).f n = 0 at hz
  rw [hz, comp_zero]

lemma singular_inclusion_zero_in_small_quotient (k : Type u) [Field k]
    (X : TopCat.{u}) {ι : Type*} (V : ι → Set X) (T : Set X) (hT : ∃ i, T ⊆ V i) (n : ℕ) :
    (singularMap (ModuleCat.of k k)
      (TopCat.ofHom (X := TopCat.of T) (Y := X) ⟨Subtype.val, continuous_subtype_val⟩)).f n ≫
        (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  apply smallGenerator_zero_in_quotient
  have h : range (simplexHom (X := X) ((TopCat.toSSet.map
      (TopCat.ofHom (X := TopCat.of T) (Y := X)
        ⟨Subtype.val, continuous_subtype_val⟩)).app _ σ)) ⊆ T := by
    rintro _ ⟨x, rfl⟩
    exact (simplexHom (X := TopCat.of T) σ x).property
  obtain ⟨i, hi⟩ := hT
  exact ⟨i, h.trans hi⟩

lemma small_chain_map_annihilates (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n m : ℕ)
    (L : ∀ Y : TopCat.{u}, (singularChains (ModuleCat.of k k) Y).X n ⟶
      (singularChains (ModuleCat.of k k) Y).X m)
    (hL : ∀ {Y Z : TopCat.{u}} (f : Y ⟶ Z),
      L Y ≫ (singularMap (ModuleCat.of k k) f).f m =
        (singularMap (ModuleCat.of k k) f).f n ≫ L Z) :
    (smallChainIncl k X V).f n ≫ L X ≫ (cokernel.π (smallChainIncl k X V)).f m = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, comp_zero]
  let A := smallSingularSet X V
  change A.toSSet _⦋n⦌ at σ
  change (TopCat.toSSet.obj X).ιChainComplex σ.val ≫ L X ≫ _ = 0
  have aux (T : Set X) (hT : ∃ i, T ⊆ V i)
      (hσ : range (simplexHom σ.val) ⊆ T) :
      (TopCat.toSSet.obj X).ιChainComplex σ.val ≫ L X ≫
        (cokernel.π (smallChainIncl k X V)).f m = 0 := by
    let f : TopCat.of T ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let g : SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ X := simplexHom σ.val
    let τ : (TopCat.toSSet.obj (TopCat.of T)) _⦋n⦌ := ULift.up
      (TopCat.ofHom ⟨fun x => ⟨g x, hσ (mem_range_self x)⟩,
        Continuous.subtype_mk g.hom.continuous _⟩)
    have hτ : (TopCat.toSSet.map f).app _ τ = σ.val := by
      apply ULift.ext
      apply TopCat.ext
      intro x
      rfl
    rw [← hτ, ← SSet.ι_chainComplexMap_f, Category.assoc,
      ← Category.assoc ((singularMap (ModuleCat.of k k) f).f n), ← hL,
      Category.assoc, singular_inclusion_zero_in_small_quotient k X V T hT, comp_zero, comp_zero]
  obtain ⟨i, hi⟩ := σ.property
  exact aux (V i) ⟨i, Subset.rfl⟩ hi

noncomputable def smallChainSubdivision (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) : End (cokernel (smallChainIncl k X V)) :=
  cokernel.desc _ (singularSubdivision (ModuleCat.of k k) X ≫ cokernel.π _) (by
    ext n : 1
    exact small_chain_map_annihilates k X V n n
      (fun Y => (singularSubdivision (ModuleCat.of k k) Y).f n)
      (fun f => congrArg (fun g => HomologicalComplex.Hom.f g n)
        (singularSubdivision_natural (ModuleCat.of k k) f)))

lemma smallChainSubdivision_fac (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :
    cokernel.π (smallChainIncl k X V) ≫ smallChainSubdivision k X V =
      singularSubdivision (ModuleCat.of k k) X ≫ cokernel.π (smallChainIncl k X V) :=
  cokernel.π_desc _ _ _

lemma smallChainSubdivision_pow_fac (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (p : ℕ) :
    cokernel.π (smallChainIncl k X V) ≫ (smallChainSubdivision k X V ^ p : End (cokernel (smallChainIncl k X V))) =
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _) ≫ cokernel.π (smallChainIncl k X V) := by
  induction p with
  | zero => simp [End.one_def]
  | succ p ih =>
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc,
      smallChainSubdivision_fac, Category.assoc, ih, Category.assoc]
    rfl

noncomputable def smallChainNullHomData (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (n : ℕ) :
    {H : (cokernel (smallChainIncl k X V)).X n ⟶
        (cokernel (smallChainIncl k X V)).X (n + 1) //
      (cokernel.π (smallChainIncl k X V)).f n ≫ H =
        singularNullHomF (ModuleCat.of k k) X n ≫ (cokernel.π (smallChainIncl k X V)).f (n + 1)} :=
  CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit
      (HomologicalComplex.eval _ _ n) (smallChainIncl k X V))
    _ (small_chain_map_annihilates k X V n (n + 1)
      (fun Y => singularNullHomF (ModuleCat.of k k) Y n)
      (fun f => singularNullHomF_natural (ModuleCat.of k k) f n))

noncomputable def smallChainSubdivisionHomotopy (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) :
    Homotopy (𝟙 (cokernel (smallChainIncl k X V))) (smallChainSubdivision k X V) := by
  let A := smallChainIncl k X V
  let Q := cokernel A
  let π := cokernel.π A
  let H n := (smallChainNullHomData k X V n).val
  let S := smallChainSubdivision k X V
  have hπ n : π.f n ≫ H n = singularNullHomF (ModuleCat.of k k) X n ≫ π.f (n + 1) :=
    (smallChainNullHomData k X V n).property
  have hs := smallChainSubdivision_fac k X V
  have hs' (n : ℕ) : π.f n ≫ S.f n = (singularSubdivision (ModuleCat.of k k) X).f n ≫ π.f n :=
    congrArg (fun g => HomologicalComplex.Hom.f g n) hs
  refine Homotopy.equivSubZero.symm ?_
  refine { hom := fun i j => if h : j = i + 1 then H i ≫ eqToHom (congrArg Q.X h.symm) else 0
           zero := fun i j h => dif_neg (fun e => h e.symm)
           comm := ?_ }
  intro i
  rw [← cancel_epi (π.f i)]
  cases i with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
    change π.f 0 ≫ (𝟙 _ - S.f 0) = π.f 0 ≫ (0 + (H 0 ≫ 𝟙 _) ≫ Q.d 1 0 + 0)
    rw [Category.comp_id, zero_add, add_zero, Preadditive.comp_sub, hs' 0,
      singularSubdivision_zero, Category.id_comp, Category.comp_id, sub_self,
      ← Category.assoc (π.f 0) (H 0), hπ 0, singularNullHomF_zero, zero_comp, zero_comp]
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, HomologicalComplex.zero_f, add_zero]
    change π.f (n + 1) ≫ (𝟙 _ - S.f (n + 1)) =
      π.f (n + 1) ≫ (Q.d (n + 1) n ≫ H n + H (n + 1) ≫ Q.d (n + 2) (n + 1))
    rw [Preadditive.comp_sub, Category.comp_id, hs' (n + 1), Preadditive.comp_add,
      ← Category.assoc (π.f (n + 1)) (Q.d (n + 1) n), π.comm, Category.assoc, hπ n,
      ← Category.assoc (π.f (n + 1)) (H (n + 1)), hπ (n + 1), Category.assoc, π.comm]
    simp only [← Category.assoc, ← Preadditive.add_comp, add_comm
      ((singularChains (ModuleCat.of k k) X).d (n + 1) n ≫ singularNullHomF (ModuleCat.of k k) X n)]
    rw [singularNullHomF_comm (ModuleCat.of k k) X n, Preadditive.sub_comp, Category.id_comp]


lemma singular_generator_eventually_small (k : Type u) [Field k] (X : TopCat.{u})
    {ι : Type*} (V : ι → Set X) (hcover : (⋃ i, interior (V i)) = univ)
    (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ p : ℕ, (TopCat.toSSet.obj X).ιChainComplex σ ≫
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _).f n ≫
        (cokernel.π (smallChainIncl k X V)).f n = 0 := by
  let R := ModuleCat.of k k
  let N : SimplexCategory := ⦋n⦌
  let Δ := SimplexCategory.toTop.{u}.obj N
  let K := stdSimplex ℝ (Fin (n + 1))
  let f : Δ ⟶ X := σ.down
  let F := singularMap R f
  let π := cokernel.π (smallChainIncl k X V)
  let O (i : ι) := interior (V i)
  have hpre (i : ι) : IsOpen ((fun x : K => f (ULift.up x)) ⁻¹' O i) :=
    isOpen_interior.preimage (f.hom.continuous.comp continuous_uliftUp)
  choose A hA hEq using fun i => isOpen_induced_iff.mp (hpre i)
  have hC : K ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover (f (ULift.up ⟨x, hx⟩))
    refine mem_iUnion.mpr ⟨i, ?_⟩
    change (⟨x, hx⟩ : K) ∈ Subtype.val ⁻¹' A i
    rw [hEq]
    exact hi
  let v := simplexVertices.{u} N
  let a := simplexCoords N ∘ v
  have hv (i : Fin (n + 1)) : a i ∈ K := (v i).down.property
  obtain ⟨p, hp⟩ := refinement_subordinate a (isCompact_stdSimplex ℝ _)
    (convex_stdSimplex ℝ _) hv A hA hC
  refine ⟨p, ?_⟩
  let SX := singularSubdivisionEnd R X
  let SΔ := singularSubdivisionEnd R Δ
  have hc : ∀ q : ℕ, (SΔ ^ q : End _) ≫ F = F ≫ (SX ^ q : End _) := by
    intro q
    induction q with
    | zero => simp [End.one_def]
    | succ q ih =>
      rw [pow_succ, pow_succ, End.mul_def, End.mul_def, Category.assoc, ih,
        ← Category.assoc, show SΔ ≫ F = F ≫ SX from singularSubdivision_natural R f,
        Category.assoc]
  have hc' : (SΔ ^ p : End _).f n ≫ F.f n = F.f n ≫ (SX ^ p : End _).f n :=
    congrArg (fun m => HomologicalComplex.Hom.f m n) (hc p)
  have hf : (TopCat.toSSet.obj Δ).ιChainComplex (R := R) (simplexIdentity N) ≫ F.f n =
      (TopCat.toSSet.obj X).ιChainComplex (R := R) σ := by
    change _ ≫ (SSet.chainComplexMap (TopCat.toSSet.map f) R).f n = _
    rw [SSet.ι_chainComplexMap_f]
    congr 1
  change _ ≫ (SX ^ p : End _).f n ≫ π.f n = _
  rw [← hf, Category.assoc, ← Category.assoc (F.f n), ← hc', Category.assoc]
  rw [← simplexAffine_vertices N]
  apply iterated_subdivision_zero R N n p a (F.f n ≫ π.f n) 0 v BarycentricRefinement.root
  intro w hw
  obtain ⟨b, hb⟩ := hp p le_rfl _ (by simpa only [Nat.zero_add] using hw)
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  apply smallGenerator_zero_in_quotient
  have ht : range (simplexHom (X := X)
      ((TopCat.toSSet.map f).app (Opposite.op ⦋n⦌) ((simplexAffine N).app (Opposite.op ⦋n⦌) w))) ⊆ O b := by
    rintro y ⟨x, rfl⟩
    let z := simplexBlend N w x.down
    change f z ∈ O b
    change z.down ∈ (fun x : K => f (ULift.up x)) ⁻¹' O b
    rw [← hEq]
    exact hb (simplex_affine_range_coords N n w x)
  exact ⟨b, ht.trans interior_subset⟩

theorem smallChainIncl_quasiIso (k : Type u) [Field k] (X : TopCat.{u}) {ι : Type*} (V : ι → Set X)
    (hcover : (⋃ i, interior (V i)) = univ) :
    QuasiIso (smallChainIncl k X V) := by
  let A := smallChainIncl k X V
  let Q := cokernel A
  let π := cokernel.π A
  let S := smallChainSubdivision k X V
  haveI : Mono A := smallChainIncl_mono k X V
  apply quasiIso_of_acyclic_cokernel
  apply acyclic_of_locally_nilpotent_homotopic Q S (smallChainSubdivisionHomotopy k X V).symm
  apply locally_nilpotent_on_quotient_of_generators (TopCat.toSSet.obj X) Q π S
  intro n σ
  obtain ⟨p, hp⟩ := singular_generator_eventually_small k X V hcover n σ
  refine ⟨p, ?_⟩
  rw [show π.f n ≫ (S ^ p : End Q).f n =
      (singularSubdivisionEnd (ModuleCat.of k k) X ^ p : End _).f n ≫ π.f n from
    congrArg (fun m => HomologicalComplex.Hom.f m n) (smallChainSubdivision_pow_fac k X V p)]
  exact hp



abbrev smallSingularPair (X : TopCat.{u}) (V W : Set X) :=
  smallSingularSet X (fun b : Bool => if b then V else W)

theorem smallSingularPair_quasiIso (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (h : interior V ∪ interior W = univ) :
    QuasiIso (SSet.chainComplexMap (smallSingularPair X V W).ι (ModuleCat.of k k)) := by
  apply smallChainIncl_quasiIso
  apply iUnion_eq_univ_iff.mpr
  intro x
  have hx : x ∈ interior V ∪ interior W := h.symm ▸ mem_univ _
  rcases hx with hx | hx
  · exact ⟨true, hx⟩
  · exact ⟨false, hx⟩

lemma smallSingularPair_mem (X : TopCat.{u}) (V W : Set X) {n : SimplexCategoryᵒᵖ}
    (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (smallSingularPair X V W).obj n ↔ range (simplexHom σ) ⊆ V ∨ range (simplexHom σ) ⊆ W := by
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  · rintro (h | h)
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

lemma chainComplex_preserves_pushouts {k : Type u} [Field k] :
    PreservesColimitsOfShape WalkingSpan ((SSet.chainComplexFunctor (ModuleCat.{u} k)).obj
      (ModuleCat.of k k)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    (((evaluation _ _).obj (Opposite.op ⦋n⦌)) ⋙ sigmaConst.obj (ModuleCat.of k k))
  infer_instance

lemma subcomplex_isPushout {S : SSet.{u}} (A B : S.Subcomplex) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) := by
  apply IsPushout.of_forall_isPushout_app
  intro n
  have eq : Lattice.BicartSq (A.obj n ⊓ B.obj n) (A.obj n) (B.obj n) (A.obj n ⊔ B.obj n) :=
    ⟨rfl, rfl⟩
  exact Types.isPushout_of_bicartSq eq

theorem relative_subcomplex_excision (k : Type u) [Field k] {S : SSet.{u}}
    (A B : S.Subcomplex) (h : QuasiIso (SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k))) :
    QuasiIso (cokernel.map
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) (ModuleCat.of k k))
      (SSet.chainComplexMap B.ι (ModuleCat.of k k))
      (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) (ModuleCat.of k k))
      (SSet.chainComplexMap A.ι (ModuleCat.of k k))
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) := by
  let R := ModuleCat.of k k
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let c := SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)
  let d := SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)
  let e := (A ⊔ B).ι
  letI := chainComplex_preserves_pushouts (k := k)
  have hp : IsPushout (F.map a) (F.map b) (F.map c) (F.map d) :=
    (subcomplex_isPushout A B).map F
  let f := cokernel.map (F.map a) (F.map d) (F.map b) (F.map c) hp.w
  have hd : F.map d ≫ F.map e = F.map B.ι := by
    rw [← F.map_comp]
    rfl
  let g := cokernel.map (F.map d) (F.map B.ι) (𝟙 _) (F.map e) (by simpa only [Category.id_comp] using hd)
  haveI : IsIso f := isIso_cokernel_map_of_isPushout hp
  have mapMono {P Q : SSet.{u}} (t : P ⟶ Q) [Mono t] : Mono (F.map t) := by
    haveI : Mono (Functor.whiskerRight t (sigmaConst.obj R)) := inferInstance
    exact Functor.map_mono (AlgebraicTopology.alternatingFaceMapComplex _)
      (Functor.whiskerRight t (sigmaConst.obj R))
  haveI : Mono (F.map d) := mapMono d
  haveI : Mono (F.map B.ι) := mapMono B.ι
  let K₁ := ShortComplex.mk (F.map d) (cokernel.π (F.map d)) (cokernel.condition _)
  let K₂ := ShortComplex.mk (F.map B.ι) (cokernel.π (F.map B.ι)) (cokernel.condition _)
  have h₁ : K₁.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have h₂ : K₂.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  let φ : K₁ ⟶ K₂ :=
    { τ₁ := 𝟙 _
      τ₂ := F.map e
      τ₃ := g
      comm₁₂ := by change 𝟙 _ ≫ F.map B.ι = F.map d ≫ F.map e; rw [Category.id_comp, hd]
      comm₂₃ := by change F.map e ≫ cokernel.π _ = cokernel.π _ ≫ g; simp [g] }
  haveI : QuasiIso g := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ h₁ h₂
    (inferInstanceAs (QuasiIso (𝟙 _))) h
  have hf : f ≫ g =
      cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
        (by rw [← F.map_comp, ← F.map_comp]; rfl) := by
    apply (cancel_epi (cokernel.π (F.map a))).1
    simp only [f, g, Category.assoc, cokernel.π_desc_assoc, cokernel.π_desc]
    rw [← F.map_comp_assoc]
    rfl
  rw [← hf]
  infer_instance

abbrev supportedSingularSet (X : TopCat.{u}) (V : Set X) :=
  smallSingularPair X V V

lemma supportedSingularSet_inf (X : TopCat.{u}) (V W : Set X) :
    supportedSingularSet X V ⊓ supportedSingularSet X W = supportedSingularSet X (V ∩ W) := by
  ext n σ
  change (_ ∈ (smallSingularPair X V V).obj _) ∧ (_ ∈ (smallSingularPair X W W).obj _) ↔
    _ ∈ (smallSingularPair X (V ∩ W) (V ∩ W)).obj _
  simp only [smallSingularPair_mem, or_self, subset_inter_iff]

lemma supportedSingularSet_sup (X : TopCat.{u}) (V W : Set X) :
    supportedSingularSet X V ⊔ supportedSingularSet X W = smallSingularPair X V W := by
  ext n σ
  change (_ ∈ (smallSingularPair X V V).obj _) ∨ (_ ∈ (smallSingularPair X W W).obj _) ↔
    _ ∈ (smallSingularPair X V W).obj _
  simp only [smallSingularPair_mem, or_self]

noncomputable def supportedSingularIso (X : TopCat.{u}) (V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ≅ (supportedSingularSet X V).toSSet := by
  let i : TopCat.of V ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let S := supportedSingularSet X V
  haveI : Mono i := (TopCat.mono_iff_injective i).2 Subtype.val_injective
  let a := TopCat.toSSet.map i
  have m (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj (TopCat.of V)).obj n) :
      a.app n σ ∈ S.obj n := (smallSingularPair_mem X V V _).2 <| Or.inl (by
    rintro _ ⟨x, rfl⟩
    exact (simplexHom (X := TopCat.of V) σ x).property)
  let b : TopCat.toSSet.obj (TopCat.of V) ⟶ S.toSSet :=
    { app := fun n => TypeCat.ofHom fun σ => ⟨a.app n σ, m n σ⟩
      naturality := fun n l f => by
        ext σ
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (a.naturality f) σ }
  haveI : ∀ n, IsIso (b.app n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro p q h
      have hm := (TopCat.mono_iff_injective i).1 (inferInstance : Mono i)
      apply ULift.ext
      apply TopCat.ext
      intro x
      apply hm
      exact ConcreteCategory.congr_hom (congrArg ULift.down (congrArg Subtype.val h)) x
    · intro ⟨σ, hσ⟩
      let g := simplexHom σ
      have hg : range g ⊆ V := ((smallSingularPair_mem X V V σ).1 hσ).elim id id
      let τ : (TopCat.toSSet.obj (TopCat.of V)).obj n :=
        ULift.up (TopCat.ofHom ⟨fun x => ⟨g x, hg (mem_range_self x)⟩,
          g.hom.continuous.subtype_mk _⟩)
      exact ⟨τ, rfl⟩
  exact @asIso _ _ _ _ b (NatIso.isIso_of_isIso_app b)

abbrev subspaceIncl (X : TopCat.{u}) (V : Set X) : TopCat.of V ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev subspaceMap (X : TopCat.{u}) {V W : Set X} (h : V ⊆ W) :
    TopCat.of V ⟶ TopCat.of W :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

lemma supportedSingularIso_comp (X : TopCat.{u}) (V : Set X) :
    (supportedSingularIso X V).hom ≫ (supportedSingularSet X V).ι =
      TopCat.toSSet.map (subspaceIncl X V) := by
  unfold supportedSingularIso
  rfl

lemma subspace_excision_square (X : TopCat.{u}) (V W : Set X) :
    subspaceMap X (inter_subset_left : V ∩ W ⊆ V) ≫ subspaceIncl X V =
      subspaceMap X (inter_subset_right : V ∩ W ⊆ W) ≫ subspaceIncl X W :=
  TopCat.ext fun _ => rfl

noncomputable abbrev fieldChains (k : Type u) [Field k] :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (singularChainComplexFunctor _).obj (ModuleCat.of k k)

theorem relative_excision_of_interior_cover (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (hcov : interior V ∪ interior W = univ) :
    QuasiIso (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ W ⊆ V)))
      ((fieldChains k).map (subspaceIncl X W))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ W ⊆ W)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V W))) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)
  let G := TopCat.toSSet
  let A := supportedSingularSet X V
  let B := supportedSingularSet X W
  let f := subspaceMap X (inter_subset_left : V ∩ W ⊆ V)
  let g := subspaceMap X (inter_subset_right : V ∩ W ⊆ W)
  let a := SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)
  let b := SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)
  let I := supportedSingularIso X V
  let J := supportedSingularIso X W
  let hEq : supportedSingularSet X (V ∩ W) = A ⊓ B := (supportedSingularSet_inf X V W).symm
  let L := supportedSingularIso X (V ∩ W) ≪≫
    eqToIso (congrArg (fun S : (TopCat.toSSet.obj X).Subcomplex => S.toSSet) hEq)
  have hL : L.hom ≫ (A ⊓ B).ι = G.map (subspaceIncl X (V ∩ W)) := by
    have e (S T : (G.obj X).Subcomplex) (h : S = T) :
        eqToHom (congrArg (fun P : (G.obj X).Subcomplex => P.toSSet) h) ≫ T.ι = S.ι := by
      subst T
      simp
    change (_ ≫ eqToHom (congrArg _ hEq)) ≫ (A ⊓ B).ι = _
    rw [Category.assoc, e _ _ hEq, supportedSingularIso_comp]
  have hfa : G.map f ≫ I.hom = L.hom ≫ a := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hgb : G.map g ≫ J.hom = L.hom ≫ b := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, supportedSingularIso_comp, ← G.map_comp, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, hL]
    rfl
  have hI : I.hom ≫ A.ι = G.map (subspaceIncl X V) := supportedSingularIso_comp X V
  have hJ : J.hom ≫ B.ι = G.map (subspaceIncl X W) := supportedSingularIso_comp X W
  let e₀ := cokernel.mapIso (F.map (G.map f)) (F.map a) (F.mapIso L) (F.mapIso I)
    (by simp only [Functor.mapIso_hom, ← F.map_comp, hfa])
  let e₁ := cokernel.mapIso (F.map (G.map (subspaceIncl X W))) (F.map B.ι) (F.mapIso J)
    (Iso.refl _) (by simp only [Functor.mapIso_hom, Category.comp_id, Iso.refl_hom,
      ← F.map_comp, hJ])
  have hsmall : QuasiIso (SSet.chainComplexMap (A ⊔ B).ι (ModuleCat.of k k)) := by
    change QuasiIso (SSet.chainComplexMap (supportedSingularSet X V ⊔ supportedSingularSet X W).ι
      (ModuleCat.of k k))
    rw [supportedSingularSet_sup]
    exact smallSingularPair_quasiIso k X V W hcov
  let t := cokernel.map (F.map a) (F.map B.ι) (F.map b) (F.map A.ι)
    (by rw [← F.map_comp, ← F.map_comp]; rfl)
  haveI : QuasiIso t := relative_subcomplex_excision k A B hsmall
  have ht : cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V)))
      (by rw [← F.map_comp, ← F.map_comp, ← G.map_comp, ← G.map_comp]; rfl) =
        e₀.hom ≫ t ≫ e₁.inv := by
    apply (cancel_mono e₁.hom).1
    apply (cancel_epi (cokernel.π (F.map (G.map f)))).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simp only [Category.assoc, e₀, e₁, t,
      cokernel.mapIso_hom, Functor.mapIso_hom, Iso.refl_hom, cokernel.π_desc_assoc,
      Category.id_comp, ← F.map_comp_assoc, hI, cokernel.π_desc]
  change QuasiIso (cokernel.map (F.map (G.map f)) (F.map (G.map (subspaceIncl X W)))
      (F.map (G.map g)) (F.map (G.map (subspaceIncl X V))) _)
  rw [ht]
  infer_instance

theorem relative_excision (k : Type u) [Field k] (X : TopCat.{u})
    (V W : Set X) (hV : IsOpen V) (hW : IsOpen W) (hcov : V ∪ W = univ) :
    QuasiIso (cokernel.map
      ((fieldChains k).map (subspaceMap X (inter_subset_left : V ∩ W ⊆ V)))
      ((fieldChains k).map (subspaceIncl X W))
      ((fieldChains k).map (subspaceMap X (inter_subset_right : V ∩ W ⊆ W)))
      ((fieldChains k).map (subspaceIncl X V))
      (by
        simpa only [← Functor.map_comp] using
          congrArg (fieldChains k).map (subspace_excision_square X V W))) :=
  relative_excision_of_interior_cover k X V W (by simpa only [hV.interior_eq, hW.interior_eq] using hcov)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6e7406787e9f1449d1420d8272af75c6ecae03fa/proofs/mo-314704.lean#L2170-L2218 (via LTS Wiki)
noncomputable abbrev pairChains (k : Type u) [Field k] {A X : TopCat.{u}}
    (f : A ⟶ X) : ChainComplex (ModuleCat.{u} k) ℕ :=
  cokernel ((fieldChains k).map f)

noncomputable def pairChainMap (k : Type u) [Field k]
    {A X B Y : TopCat.{u}} {f : A ⟶ X} {g : B ⟶ Y}
    (a : A ⟶ B) (b : X ⟶ Y) (w : f ≫ b = a ≫ g) :
    pairChains k f ⟶ pairChains k g :=
  cokernel.map ((fieldChains k).map f) ((fieldChains k).map g)
    ((fieldChains k).map a) ((fieldChains k).map b)
    (by rw [← Functor.map_comp, ← Functor.map_comp, w])

theorem pairChainMap_quasiIso (k : Type u) [Field k]
    {A X B Y : TopCat.{u}} {f : A ⟶ X} {g : B ⟶ Y} [Mono f] [Mono g]
    (a : A ⟶ B) (b : X ⟶ Y) (w : f ≫ b = a ≫ g)
    (ha : QuasiIso ((fieldChains k).map a)) (hb : QuasiIso ((fieldChains k).map b)) :
    QuasiIso (pairChainMap k a b w) := by
  let F := fieldChains k
  let S := ShortComplex.mk (F.map f) (cokernel.π (F.map f)) (cokernel.condition _)
  let T := ShortComplex.mk (F.map g) (cokernel.π (F.map g)) (cokernel.condition _)
  let φ : S ⟶ T :=
    { τ₁ := F.map a
      τ₂ := F.map b
      τ₃ := pairChainMap k a b w
      comm₁₂ := by
        change F.map a ≫ F.map g = F.map f ≫ F.map b
        rw [← F.map_comp, ← F.map_comp, w]
      comm₂₃ := by
        change F.map b ≫ cokernel.π _ = cokernel.π _ ≫ pairChainMap k a b w
        simp [pairChainMap, F] }
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS hT ha hb

theorem chain_quasiIso_of_homotopyInverse (k : Type u) [Field k]
    {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (p : TopCat.Homotopy (f ≫ g) (𝟙 X)) (q : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso ((fieldChains k).map f) := by
  let F := fieldChains k
  let R := ModuleCat.of k k
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨homologyMap (F.map g) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, ← F.map_comp,
      p.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, homologyMap_id]
  · rw [← homologyMap_comp, ← F.map_comp,
      q.congr_homologyMap_singularChainComplexFunctor R n, F.map_id, homologyMap_id]

end

end OMA.GoodPair

namespace OMA.GoodPair

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Set Topology

/-- `A` is a strong deformation retract of `V`, both subsets of `X`. -/
def Retracts {X : Type u} [TopologicalSpace X] (A V : Set X) : Prop :=
  A ⊆ V ∧ ∃ R : C(unitInterval × V, V),
    (∀ x : V, R (0, x) = x) ∧ (∀ x : V, (R (1, x) : X) ∈ A) ∧
    ∀ (t : unitInterval) (x : V), (x : X) ∈ A → R (t, x) = x

/-- Maps of pairs compose on relative chains. -/
theorem pairChainMap_comp (k : Type u) [Field k] {A X B Y C Z : TopCat.{u}}
    {f : A ⟶ X} {g : B ⟶ Y} {h : C ⟶ Z}
    (a : A ⟶ B) (b : X ⟶ Y) (w : f ≫ b = a ≫ g)
    (a' : B ⟶ C) (b' : Y ⟶ Z) (w' : g ≫ b' = a' ≫ h) :
    pairChainMap k a b w ≫ pairChainMap k a' b' w' =
      pairChainMap k (a ≫ a') (b ≫ b') (by rw [← Category.assoc, w, Category.assoc, w',
        Category.assoc]) := by
  apply (cancel_epi (cokernel.π ((fieldChains k).map f))).1
  simp [pairChainMap]

/-- Enlarging the subspace to a neighborhood that retracts onto it changes no relative homology. -/
theorem enlarge_quasiIso (k : Type u) [Field k] (X : TopCat.{u}) {A V : Set X}
    (hAV : A ⊆ V) (h : Retracts A V) :
    QuasiIso (pairChainMap k (f := subspaceIncl X A) (g := subspaceIncl X V)
      (subspaceMap X hAV) (𝟙 X) rfl) := by
  obtain ⟨-, R, h0, h1, hA⟩ := h
  have : Mono (subspaceIncl X A) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Mono (subspaceIncl X V) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  let r : TopCat.of V ⟶ TopCat.of A :=
    TopCat.ofHom ⟨fun x => ⟨(R (1, x) : X), h1 x⟩, by fun_prop⟩
  have e : subspaceMap X hAV ≫ r = 𝟙 _ := by
    have e' (x : A) : (R (1, ⟨x.1, hAV x.2⟩) : X) = x :=
      congrArg Subtype.val (hA 1 ⟨x.1, hAV x.2⟩ x.2)
    ext x
    exact e' x
  let H : ContinuousMap.Homotopy (ContinuousMap.id V) (r ≫ subspaceMap X hAV).hom :=
    { toContinuousMap := R
      map_zero_left := h0
      map_one_left := fun x => rfl }
  refine pairChainMap_quasiIso k _ _ _ ?_ ?_
  · refine chain_quasiIso_of_homotopyInverse k _ r ?_ ?_
    · rw [e]
      exact TopCat.Homotopy.refl _
    · exact H.symm
  · rw [CategoryTheory.Functor.map_id]
    infer_instance

/-- A closed quotient map collapsing exactly `A` carries a neighborhood retraction along. -/
theorem retracts_image {X Y : Type u} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : C(X, Y)) (hs : Function.Surjective q) {A V : Set X}
    (hq : ∀ x x', q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A)) {y₀ : Y} (hy : q ⁻¹' {y₀} = A)
    {V' : Set Y} (hV : q ⁻¹' V' = V) (h : Retracts A V) : Retracts {y₀} V' := by
  obtain ⟨hAV, R, h0, h1, hA⟩ := h
  subst hV
  have memA (x : X) : x ∈ A ↔ q x = y₀ := by rw [← hy]; rfl
  refine ⟨?_, ?_⟩
  · intro y hy₁
    obtain ⟨x, rfl⟩ := hs y
    exact hAV ((memA x).2 hy₁)
  let p : q ⁻¹' V' → V' := V'.restrictPreimage q
  have hp : IsProperMap p := q.continuous.isProperMap.restrictPreimage V'
  have ps : Function.Surjective p := V'.restrictPreimage_surjective hs
  let Q : C(unitInterval × (q ⁻¹' V' : Set X), unitInterval × V') :=
    ⟨Prod.map id p, (isProperMap_id.prodMap hp).continuous⟩
  have hQ : IsQuotientMap Q :=
    (isProperMap_id.prodMap hp).isClosedMap.isQuotientMap
      (isProperMap_id.prodMap hp).continuous (Function.surjective_id.prodMap ps)
  let g : C(unitInterval × (q ⁻¹' V' : Set X), V') := ⟨fun z => p (R z), hp.continuous.comp R.continuous⟩
  have hg : Function.FactorsThrough g Q := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    have hx : q x = q x' := congrArg Subtype.val (congrArg Prod.snd h)
    rcases (hq _ _).1 hx with e | ⟨a, a'⟩
    · rw [Subtype.ext e]
    · change p (R (t, x)) = p (R (t, x'))
      rw [hA t x a, hA t x' a']
      exact Subtype.ext hx
  let S : C(unitInterval × V', V') := hQ.lift g hg
  have hS (t : unitInterval) (x : (q ⁻¹' V' : Set X)) : S (t, p x) = p (R (t, x)) :=
    DFunLike.congr_fun (hQ.lift_comp g hg) (t, x)
  refine ⟨S, fun y => ?_, fun y => ?_, fun t y hy' => ?_⟩ <;> obtain ⟨x, rfl⟩ := ps y
  · rw [hS, h0]
  · rw [hS]
    exact (memA _).1 (h1 x)
  · rw [hS, hA t x ((memA _).2 hy')]

/-- Collapsing a closed set in a compact Hausdorff space gives a Hausdorff space. -/
theorem t2_collapse {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] {q : X → Y} (hQ : IsQuotientMap q) {A : Set X} (hA : IsClosed A)
    (hq : ∀ x x', q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A)) : T2Space Y := by
  have sat {S : Set X} (h : A ⊆ S ∨ Disjoint S A) : q ⁻¹' (q '' S) = S := by
    refine Subset.antisymm ?_ (subset_preimage_image q S)
    rintro x ⟨x', hx', e⟩
    rcases (hq _ _).1 e with rfl | ⟨a', a⟩
    · exact hx'
    · rcases h with h | h
      · exact h a
      · exact (disjoint_left.1 h hx' a').elim
  have sep {S T : Set X} (hS : IsOpen S) (hT : IsOpen T) (d : Disjoint S T)
      (hs : A ⊆ S ∨ Disjoint S A) (ht : A ⊆ T ∨ Disjoint T A) :
      IsOpen (q '' S) ∧ IsOpen (q '' T) ∧ Disjoint (q '' S) (q '' T) := by
    refine ⟨hQ.isOpen_preimage.1 (by rwa [sat hs]), hQ.isOpen_preimage.1 (by rwa [sat ht]), ?_⟩
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hy
    have hx' : x ∈ q ⁻¹' (q '' T) := hy
    rw [sat ht] at hx'
    exact disjoint_left.1 d hx hx'
  -- separate the collapsed set from a point outside it
  have far {x x' : X} (hx : x ∈ A) (hx' : x' ∉ A) :
      ∃ u v : Set Y, IsOpen u ∧ IsOpen v ∧ q x ∈ u ∧ q x' ∈ v ∧ Disjoint u v := by
    obtain ⟨S, T, hS, hT, hAS, hT', d⟩ :=
      normal_separation hA (isClosed_singleton (x := x'))
        (disjoint_singleton_right.2 hx')
    obtain ⟨o, o', d'⟩ := sep hS hT d (Or.inl hAS) (Or.inr (d.symm.mono_right hAS))
    exact ⟨_, _, o, o', ⟨x, hAS hx, rfl⟩, ⟨x', hT' rfl, rfl⟩, d'⟩
  refine ⟨fun y y' hyy => ?_⟩
  obtain ⟨x, rfl⟩ := hQ.surjective y
  obtain ⟨x', rfl⟩ := hQ.surjective y'
  by_cases hx : x ∈ A
  · by_cases hx' : x' ∈ A
    · exact (hyy ((hq _ _).2 (Or.inr ⟨hx, hx'⟩))).elim
    · exact far hx hx'
  · by_cases hx' : x' ∈ A
    · obtain ⟨u, v, hu, hv, h, h', d⟩ := far hx' hx
      exact ⟨v, u, hv, hu, h', h, d.symm⟩
    · obtain ⟨S, T, hS, hT, hxS, hxT, d⟩ := t2_separation (fun e => hyy (congrArg q e))
      obtain ⟨o, o', d'⟩ := sep (hS.inter hA.isOpen_compl) (hT.inter hA.isOpen_compl)
        (d.mono inter_subset_left inter_subset_left)
        (Or.inr (disjoint_compl_left.mono_left inter_subset_right))
        (Or.inr (disjoint_compl_left.mono_left inter_subset_right))
      exact ⟨_, _, o, o', ⟨x, ⟨hxS, hx⟩, rfl⟩, ⟨x', ⟨hxT, hx'⟩, rfl⟩, d'⟩

/-- Excision in the form needed below: remove `A` from the pair `(X, V)`. -/
theorem remove_quasiIso (k : Type u) [Field k] (X : TopCat.{u}) {A V : Set X}
    (hA : IsClosed A) (hV : IsOpen V) (hAV : A ⊆ V) :
    QuasiIso (pairChainMap k (f := subspaceMap X (inter_subset_left : Aᶜ ∩ V ⊆ Aᶜ))
      (g := subspaceIncl X V) (subspaceMap X inter_subset_right) (subspaceIncl X Aᶜ) rfl) :=
  relative_excision k X Aᶜ V hA.isOpen_compl hV (by
    rw [eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ A
    · exact Or.inr (hAV hx)
    · exact Or.inl hx)

/-- **Good pairs** (Hatcher, *Algebraic Topology*, Proposition 2.22). If a closed set `A` in a
compact space has an open neighborhood retracting onto it, collapsing `A` to a point induces a
quasi-isomorphism from the chains of `(X, A)` to those of `(Y, y₀)`. -/
theorem collapse_quasiIso (k : Type u) [Field k] (X Y : TopCat.{u}) [CompactSpace X] [T2Space Y]
    (q : X ⟶ Y) (hs : Function.Surjective q) {A V : Set X} (hV : IsOpen V) (h : Retracts A V)
    (hq : ∀ x x', q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A)) {y₀ : Y} (hy : q ⁻¹' {y₀} = A) :
    QuasiIso (pairChainMap k (f := subspaceIncl X A) (g := subspaceIncl Y {y₀})
      (TopCat.ofHom ⟨fun x => ⟨q x, (Set.ext_iff.1 hy x.1).2 x.2⟩, by fun_prop⟩)
      q rfl) := by
  have hAV := h.1
  have memA (x : X) : x ∈ A ↔ q x = y₀ := by rw [← hy]; rfl
  have hQ : IsQuotientMap q := q.hom.continuous.isClosedMap.isQuotientMap q.hom.continuous hs
  let V' : Set Y := q '' V
  have hVV : q ⁻¹' V' = V := by
    ext x
    constructor
    · rintro ⟨x', hx', e⟩
      rcases (hq _ _).1 e with rfl | ⟨-, a⟩
      · exact hx'
      · exact hAV a
    · exact fun hx => ⟨x, hx, rfl⟩
  have hV' : IsOpen V' := hQ.isOpen_preimage.1 (by rw [hVV]; exact hV)
  have h' : Retracts {y₀} V' := retracts_image q.hom hs hq hy hVV h
  have hA : IsClosed A := hy ▸ isClosed_singleton.preimage q.hom.continuous
  -- the restriction of `q` off `A`
  have memV {x : X} (hx : x ∈ V) : q x ∈ V' := ⟨x, hx, rfl⟩
  let c (B : Set X) (B' : Set Y) (hB : q ⁻¹' B' = B) : TopCat.of B ⟶ TopCat.of B' :=
    TopCat.ofHom ⟨fun x => ⟨q x, (Set.ext_iff.1 hB x.1).2 x.2⟩, by fun_prop⟩
  have ciso (B : Set X) (B' : Set Y) (hB : q ⁻¹' B' = B) (hd : Disjoint B A) :
      IsIso (c B B' hB) := by
    subst hB
    have hp : IsProperMap (c _ B' rfl) := q.hom.continuous.isProperMap.restrictPreimage B'
    have hinj : Function.Injective (c _ B' rfl) := fun x x' e => by
      rcases (hq _ _).1 (congrArg Subtype.val e) with e | ⟨a, -⟩
      · exact Subtype.ext e
      · exact (disjoint_left.1 hd x.2 a).elim
    have hsur : Function.Surjective (c _ B' rfl) := B'.restrictPreimage_surjective hs
    exact (TopCat.isIso_iff_isHomeomorph _).2
      ((isHomeomorph_iff_continuous_isClosedMap_bijective).2
        ⟨hp.continuous, hp.isClosedMap, hinj, hsur⟩)
  have hc : q ⁻¹' {y₀}ᶜ = Aᶜ := by rw [preimage_compl, hy]
  have hi : q ⁻¹' ({y₀}ᶜ ∩ V') = Aᶜ ∩ V := by rw [preimage_inter, hc, hVV]
  have := ciso _ _ hc disjoint_compl_left
  have := ciso _ _ hi (disjoint_compl_left.mono_left inter_subset_left)
  have : Mono (subspaceMap X (inter_subset_left : Aᶜ ∩ V ⊆ Aᶜ)) :=
    (TopCat.mono_iff_injective _).2 (inclusion_injective inter_subset_left)
  have : Mono (subspaceMap Y (inter_subset_left : {y₀}ᶜ ∩ V' ⊆ {y₀}ᶜ)) :=
    (TopCat.mono_iff_injective _).2 (inclusion_injective inter_subset_left)
  -- off `A`, the two pairs are homeomorphic
  let m₀ := pairChainMap k (f := subspaceMap X (inter_subset_left : Aᶜ ∩ V ⊆ Aᶜ))
    (g := subspaceMap Y (inter_subset_left : {y₀}ᶜ ∩ V' ⊆ {y₀}ᶜ)) (c _ _ hi) (c _ _ hc) rfl
  have q₀ : QuasiIso m₀ := pairChainMap_quasiIso k _ _ _ inferInstance inferInstance
  let mV := pairChainMap k (f := subspaceIncl X V) (g := subspaceIncl Y V') (c _ _ hVV) q rfl
  let eX := pairChainMap k (f := subspaceMap X (inter_subset_left : Aᶜ ∩ V ⊆ Aᶜ))
      (g := subspaceIncl X V) (subspaceMap X inter_subset_right) (subspaceIncl X Aᶜ) rfl
  let eY := pairChainMap k (f := subspaceMap Y (inter_subset_left : {y₀}ᶜ ∩ V' ⊆ {y₀}ᶜ))
      (g := subspaceIncl Y V') (subspaceMap Y inter_subset_right) (subspaceIncl Y {y₀}ᶜ) rfl
  have : QuasiIso eX := remove_quasiIso k X hA hV hAV
  have : QuasiIso eY := remove_quasiIso k Y isClosed_singleton hV' h'.1
  have sq₁ : eX ≫ mV = m₀ ≫ eY := by
    rw [pairChainMap_comp, pairChainMap_comp]
    rfl
  have : QuasiIso mV := by
    have : QuasiIso (eX ≫ mV) := by rw [sq₁]; infer_instance
    exact quasiIso_of_comp_left eX mV
  let iX := pairChainMap k (f := subspaceIncl X A) (g := subspaceIncl X V)
      (subspaceMap X hAV) (𝟙 X) rfl
  let iY := pairChainMap k (f := subspaceIncl Y {y₀}) (g := subspaceIncl Y V')
      (subspaceMap Y h'.1) (𝟙 Y) rfl
  have : QuasiIso iX := enlarge_quasiIso k X hAV h
  have : QuasiIso iY := enlarge_quasiIso k Y h'.1 h'
  let m := pairChainMap k (f := subspaceIncl X A) (g := subspaceIncl Y {y₀}) (c _ _ hy) q rfl
  have sq₂ : m ≫ iY = iX ≫ mV :=
    (pairChainMap_comp k (c _ _ hy) q rfl (subspaceMap Y h'.1) (𝟙 Y) rfl).trans
      (pairChainMap_comp k (subspaceMap X hAV) (𝟙 X) rfl (c _ _ hVV) q rfl).symm
  change QuasiIso m
  have : QuasiIso (m ≫ iY) := by rw [sq₂]; infer_instance
  exact quasiIso_of_comp_right m iY

/-- In positive degrees, homology relative to a point is absolute homology. -/
theorem point_isIso (k : Type u) [Field k] (Y : TopCat.{u}) (y₀ : Y) (n : ℕ) (hn : n ≠ 0) :
    IsIso (homologyMap (cokernel.π ((fieldChains k).map (subspaceIncl Y {y₀}))) n) := by
  let F := fieldChains k
  let i := subspaceIncl Y {y₀}
  have : Mono i := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  let r : Y ⟶ TopCat.of ({y₀} : Set Y) := TopCat.ofHom (ContinuousMap.const Y ⟨y₀, rfl⟩)
  have e : i ≫ r = 𝟙 _ := by
    ext x
    exact x.2.symm
  have split (m : ℕ) : Mono (homologyMap (F.map i) m) := by
    have : homologyMap (F.map i) m ≫ homologyMap (F.map r) m = 𝟙 _ := by
      rw [← homologyMap_comp, ← F.map_comp, e, F.map_id, homologyMap_id]
    exact mono_of_mono_fac this
  have hz : IsZero ((F.obj (TopCat.of ({y₀} : Set Y))).homology n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ n _ _ hn
  have hS : (ShortComplex.mk (F.map i) (cokernel.π _) (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hm : Mono (homologyMap (cokernel.π (F.map i)) n) :=
    (hS.homology_exact₂ n).mono_g_iff.2 (hz.eq_of_src _ _)
  have he : Epi (homologyMap (cokernel.π (F.map i)) n) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine (hS.homology_exact₃ (j + 1) j rfl).epi_f_iff.2 ?_
    have := split j
    exact (cancel_mono (homologyMap (F.map i) j)).1
      ((hS.δ_comp (j + 1) j rfl).trans zero_comp.symm)
  exact isIso_of_mono_of_epi _

/-- Relative homology of a good pair is the homology of its quotient, in every positive degree. -/
theorem collapse_iso (k : Type u) [Field k] (X Y : TopCat.{u}) [CompactSpace X] [T2Space Y]
    (q : X ⟶ Y) (hs : Function.Surjective q) {A V : Set X} (hV : IsOpen V) (h : Retracts A V)
    (hq : ∀ x x', q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A)) {y₀ : Y} (hy : q ⁻¹' {y₀} = A)
    (n : ℕ) (hn : n ≠ 0) :
    Nonempty ((pairChains k (subspaceIncl X A)).homology n ≅ ((fieldChains k).obj Y).homology n) := by
  have := collapse_quasiIso k X Y q hs hV h hq hy
  have := point_isIso k Y y₀ n hn
  exact ⟨asIso (homologyMap (pairChainMap k (f := subspaceIncl X A) (g := subspaceIncl Y {y₀})
      (TopCat.ofHom ⟨fun x => ⟨q x, (Set.ext_iff.1 hy x.1).2 x.2⟩, by fun_prop⟩)
      q rfl) n) ≪≫
    (asIso (homologyMap (cokernel.π ((fieldChains k).map (subspaceIncl Y {y₀}))) n)).symm⟩

end OMA.GoodPair

open Set CategoryTheory Topology OMA.GoodPair

/-- The collapse map of the parent file, restated because that one is private. -/
noncomputable def OMA.GoodPair.collapse {X : Type} (A : Set X) (x : X) : OnePoint (Aᶜ : Set X) := by
  classical
  exact if hx : x ∈ A then OnePoint.infty else OnePoint.some ⟨x, hx⟩

theorem OMA.GoodPair.collapse_eq_iff {X : Type} (A : Set X) (x x' : X) :
    OMA.GoodPair.collapse A x = OMA.GoodPair.collapse A x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A) := by
  by_cases hx : x ∈ A <;> by_cases hx' : x' ∈ A
  · simp [OMA.GoodPair.collapse, hx, hx']
  · simpa [OMA.GoodPair.collapse, hx, hx'] using fun e : x = x' => hx' (e ▸ hx)
  · simpa [OMA.GoodPair.collapse, hx, hx'] using fun e : x = x' => hx (e ▸ hx')
  · simp [OMA.GoodPair.collapse, hx, hx']

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro X _ _ _ A hA hne hR
  obtain ⟨V, hV, hAV, R, h0, h1, hfix⟩ := hR
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Y := Quotient (Setoid.ker (OMA.GoodPair.collapse A))
  let q : X → Y := Quotient.mk _
  have hQ : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hq (x x' : X) : q x = q x' ↔ x = x' ∨ (x ∈ A ∧ x' ∈ A) :=
    Quotient.eq''.trans (OMA.GoodPair.collapse_eq_iff A x x')
  have : T2Space Y := t2_collapse hQ hA hq
  obtain ⟨a, ha⟩ := hne
  have hy : q ⁻¹' {q a} = A := by
    ext x
    refine (hq x a).trans ⟨?_, fun hx => Or.inr ⟨hx, ha⟩⟩
    rintro (rfl | ⟨hx, -⟩)
    · exact ha
    · exact hx
  exact collapse_iso (ZMod 2) (TopCat.of X) (TopCat.of Y) (TopCat.ofHom ⟨q, hQ.continuous⟩)
    hQ.surjective hV ⟨hAV, R, h0, h1, hfix⟩ hq hy 3 (by decide)
