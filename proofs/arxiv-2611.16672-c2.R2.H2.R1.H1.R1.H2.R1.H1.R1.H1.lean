import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2611.16672-c2.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @CainMinami
-- Definability and barycentric-coordinate helper patterns adapted from sibling proofs by @Qwert-ly.

namespace OMA

open FirstOrder Set Filter Module Topology
open scoped ContDiff Classical
open OMA.S_arxiv_2611_16672_c2
open Geometry.SimplicialComplex

section DefinableHelpers

private abbrev DF {ι : Type} (f : (ι → ℝ) → ℝ) : Prop :=
  Set.DefinableFun (analyticLanguage true) (univ : Set ℝ) f

private abbrev DS {ι : Type} (s : Set (ι → ℝ)) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage true) s

variable {ι κ : Type} {f g : (ι → ℝ) → ℝ}

private theorem ds_congr {s t : Set (ι → ℝ)} (hs : DS s)
    (h : ∀ x, x ∈ s ↔ x ∈ t) : DS t := by
  rw [← Set.ext h]
  exact hs

private theorem df_const (a : ℝ) : DF (fun _ : ι → ℝ => a) :=
  Language.definableFun_const (analyticLanguage true) ι (mem_univ a)

private theorem df_proj (i : ι) : DF (fun x : ι → ℝ => x i) :=
  Set.DefinableFun.proj (analyticLanguage true)

private theorem df_pre [Finite ι] (u : ι → κ) (hf : DF f) :
    DF (fun x : κ → ℝ => f (x ∘ u)) :=
  Set.DefinableFun.comp (g := fun x : κ → ℝ => x ∘ u)
    (fun i => df_proj (u i)) hf

private theorem df_pair (hf : DF f) (hg : DF g) :
    Set.DefinableMap (analyticLanguage true) (univ : Set ℝ)
      (fun x => ![f x, g x]) := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem df_add (hf : DF f) (hg : DF g) :
    DF (fun x => f x + g x) := by
  have h : DF (fun x : Fin 2 → ℝ => x 0 + x 1) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.add (exp := true)))
  exact Set.DefinableFun.comp (df_pair hf hg) h

private theorem df_mul (hf : DF f) (hg : DF g) :
    DF (fun x => f x * g x) := by
  have h : DF (fun x : Fin 2 → ℝ => x 0 * x 1) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.mul (exp := true)))
  exact Set.DefinableFun.comp (df_pair hf hg) h

private theorem df_neg (hf : DF f) : DF (fun x => -f x) := by
  have h : DF (fun x : Fin 1 → ℝ => -(x 0)) :=
    Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := ℝ) (L := analyticLanguage true)
        (AnalyticSymbol.neg (exp := true)))
  exact Set.DefinableFun.comp (g := fun x _ => f x) (fun _ => hf) h

private theorem df_sub (hf : DF f) (hg : DF g) :
    DF (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact df_add hf (df_neg hg)

private theorem ds_eq (hf : DF f) (hg : DF g) :
    DS {x | f x = g x} :=
  Set.DefinableFun.ofPred_eq hf hg

private theorem ds_lt (hf : DF f) (hg : DF g) :
    DS {x | f x < g x} := by
  have h : (∅ : Set ℝ).Definable (analyticLanguage true)
      {x : Fin 2 → ℝ | x 0 < x 1} := by
    apply Set.empty_definable_iff.mpr
    let R : (analyticLanguage true).Relations 2 := OrderSymbol.lt
    let t : Fin 2 → (analyticLanguage true).Term (Fin 2) :=
      fun i => .var i
    refine ⟨Language.Relations.formula (L := analyticLanguage true) R t, ?_⟩
    ext x
    exact (Language.Formula.realize_rel (L := analyticLanguage true)
      (v := x) (R := R) (ts := t)).symm
  exact Set.Definable.preimage_map (df_pair hf hg) (h.mono (subset_univ _))

private theorem ds_le (hf : DF f) (hg : DF g) :
    DS {x | f x ≤ g x} := by
  have h := Set.Definable.compl (ds_lt hg hf)
  change DS {x | ¬g x < f x} at h
  simpa only [not_lt] using h

private theorem df_ite {p : (ι → ℝ) → Prop} [DecidablePred p]
    (hp : DS {x | p x}) (hf : DF f) (hg : DF g) :
    DF (fun x => if p x then f x else g x) :=
  Set.DefinableFun.ite hp hf hg

private theorem df_max (hf : DF f) (hg : DF g) :
    DF (fun x => max (f x) (g x)) := by
  simp only [max_def]
  exact df_ite (p := fun x => f x ≤ g x) (ds_le hf hg) hg hf

private theorem df_sum (s : Finset κ) (u : κ → (ι → ℝ) → ℝ)
    (hu : ∀ i, DF (u i)) : DF (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact df_const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact df_add (hu i) ih

private theorem df_prod (s : Finset κ) (u : κ → (ι → ℝ) → ℝ)
    (hu : ∀ i ∈ s, DF (u i)) : DF (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact df_const 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact df_mul (hu i (Finset.mem_insert_self i s))
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

private theorem df_affine_real {n : ℕ} (a : Space n →ᵃ[ℝ] ℝ) :
    DF (fun x : Space n => a x) := by
  let e : Fin n → Space n := fun j k => if j = k then 1 else 0
  have hsum (x : Space n) : (∑ j, x j • e j) = x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [e]
    · intro j _ hj
      simp [e, hj]
    · simp
  have he : (fun x : Space n => a x) =
      fun x : Space n => (∑ j, x j * a.linear (e j)) + a 0 := by
    funext x
    have hp : a (x + 0) = a.linear x + a 0 := a.map_vadd 0 x
    rw [add_zero] at hp
    have hl : a.linear x = ∑ j, x j * a.linear (e j) := by
      calc
        a.linear x = a.linear (∑ j, x j • e j) := congrArg a.linear (hsum x).symm
        _ = ∑ j, x j * a.linear (e j) := by simp only [map_sum, map_smul, smul_eq_mul]
    rw [hp, hl]
  rw [he]
  exact df_add
    (df_sum Finset.univ (fun j (x : Space n) => x j * a.linear (e j))
      (fun j => df_mul (df_proj j) (df_const (a.linear (e j)))))
    (df_const (a 0))

private theorem definableGraph_of_df {n : ℕ} {ρ : Space n → ℝ} (hρ : DF ρ) :
    DefinableGraph true univ
      (fun x : (univ : Set (Space n)) => fun _ : Fin 1 => ρ x.val) := by
  let π : Fin n → Fin n ⊕ Fin 1 := Sum.inl
  unfold DefinableGraph
  refine ds_congr (ds_eq (df_proj (Sum.inr (0 : Fin 1))) (df_pre π hρ)) ?_
  intro z
  change z (.inr 0) = ρ (z ∘ π) ↔
    ∃ x : (univ : Set (Space n)), x.val ∈ (univ : Set (Space n)) ∧
      (∀ i, z (.inl i) = x.val i) ∧ ∀ j : Fin 1, z (.inr j) = ρ x.val
  constructor
  · intro h
    refine ⟨⟨z ∘ π, mem_univ _⟩, mem_univ _, fun _ => rfl, fun j => ?_⟩
    fin_cases j
    exact h
  · rintro ⟨x, _, hx, hy⟩
    have he : z ∘ π = x.val := funext hx
    rw [he]
    exact hy 0

end DefinableHelpers

section SmoothHelpers

private def psi (t : ℝ) : ℝ := (max 0 t) ^ 2

private lemma psi_nonneg (t : ℝ) : 0 ≤ psi t := sq_nonneg _

private lemma psi_pos_iff (t : ℝ) : 0 < psi t ↔ 0 < t := by
  unfold psi
  constructor
  · intro h
    have hm : 0 < max 0 t := by
      rcases lt_or_eq_of_le (le_max_left 0 t) with hlt | heq
      · exact hlt
      · rw [← heq, zero_pow two_ne_zero] at h
        exact absurd h (lt_irrefl 0)
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at hm
    exact lt_irrefl 0 hm
  · intro ht
    rw [max_eq_right ht.le]
    exact sq_pos_of_pos ht

private lemma psi_eq_sq {t : ℝ} (ht : 0 ≤ t) : psi t = t ^ 2 := by
  unfold psi
  rw [max_eq_right ht]

private theorem hasDerivAt_psi (t : ℝ) : HasDerivAt psi (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, mul_zero]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with u hu
    unfold psi
    rw [max_eq_left hu.le, zero_pow two_ne_zero]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨ε, hε, fun h hh hne => ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hh
    rw [mem_compl_iff, mem_singleton_iff] at hne
    rw [dist_zero_right, zero_add, psi, psi, max_self, zero_pow two_ne_zero, sub_zero,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (max 0 h))]
    have hmax : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hsq : (max 0 h) ^ 2 ≤ |h| ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 h) hmax 2
    have hpos : 0 < |h| := abs_pos.mpr hne
    calc
      |h|⁻¹ * (max 0 h) ^ 2 ≤ |h|⁻¹ * |h| ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos.le)
      _ = |h| := by field_simp [hpos.ne']
      _ < ε := hh
  · rw [max_eq_right ht.le]
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with u hu
    exact psi_eq_sq hu.le

private theorem contDiff_one_psi : ContDiff ℝ 1 psi := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_psi t).differentiableAt, ?_⟩
  have hEq : deriv psi = fun t => 2 * max 0 t := funext fun t => (hasDerivAt_psi t).deriv
  rw [hEq]
  exact continuous_const.mul (continuous_const.max continuous_id)

private theorem contDiff_affine_real {n : ℕ} (a : Space n →ᵃ[ℝ] ℝ) :
    ContDiff ℝ ∞ a := by
  let L := LinearMap.toContinuousLinearMap a.linear
  have h : ⇑a = fun x => L x + a 0 := by
    funext x
    have e : L (x - 0) = a x - a 0 := a.linearMap_vsub x 0
    rw [sub_zero] at e
    exact sub_eq_iff_eq_add.mp e.symm
  rw [h]
  exact L.contDiff.add contDiff_const

private theorem contDiff_finset_prod {n : ℕ} {κ : Type*} {r : WithTop ℕ∞}
    (s : Finset κ) (u : κ → Space n → ℝ) (hu : ∀ i ∈ s, ContDiff ℝ r (u i)) :
    ContDiff ℝ r (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact contDiff_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hu i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

private theorem df_psi {ι : Type} {f : (ι → ℝ) → ℝ} (hf : DF f) :
    DF (fun x => psi (f x)) := by
  have hm : DF (fun x => max 0 (f x)) := df_max (df_const 0) hf
  simpa only [psi, sq] using df_mul hm hm

end SmoothHelpers

section SimplexHelpers

variable {n : ℕ} {q s : Finset (Space n)} {i x : Space n}

private theorem projectedCoordinate {ι : Type} (p : ι → Space n)
    (hp : AffineIndependent ℝ p) (a : ι) :
    ∃ g : Space n →ᵃ[ℝ] ℝ, g (p a) = 1 ∧ ∀ b, b ≠ a → g (p b) = 0 := by
  let v : {b : ι // b ≠ a} → Space n := fun b => p b.val - p a
  have hv : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ p a).mp hp
  let W := Submodule.span ℝ (range v)
  let B : Basis {b : ι // b ≠ a} ℝ W := Basis.span hv
  obtain ⟨P, hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hfix (u : W) : P u = u := DFunLike.congr_fun hP u
  let l := B.sumCoords.comp P
  let g : Space n →ᵃ[ℝ] ℝ :=
    { toFun := fun y => 1 - l (y - p a)
      linear := -l
      map_vadd' := by
        intro y u
        rw [vadd_eq_add, vadd_eq_add, LinearMap.neg_apply, add_sub_assoc, map_add]
        ring }
  refine ⟨g, ?_, ?_⟩
  · change 1 - l (p a - p a) = 1
    rw [sub_self, map_zero, sub_zero]
  · intro b hb
    let j : {b : ι // b ≠ a} := ⟨b, hb⟩
    have hj : (B j : Space n) = p b - p a := Basis.coe_span_apply hv j
    change 1 - B.sumCoords (P (p b - p a)) = 0
    rw [← hj, hfix, Basis.sumCoords_self_apply, sub_self]

private def vertexValues (q : Finset (Space n)) (i : Space n) (g : Space n →ᵃ[ℝ] ℝ) : Prop :=
  g i = 1 ∧ ∀ j ∈ q, j ≠ i → g j = 0

private theorem faceCoordinate {K : OMA.S_arxiv_2611_16672_c2.Complex n}
    (hq : q ∈ K.faces) (hi : i ∈ q) :
    ∃ g : Space n →ᵃ[ℝ] ℝ, vertexValues q i g := by
  obtain ⟨g, ha, hb⟩ :=
    projectedCoordinate ((↑) : q → Space n) (K.indep hq) ⟨i, hi⟩
  refine ⟨g, ha, fun j hj hji => hb ⟨j, hj⟩ ?_⟩
  exact fun e => hji (congrArg Subtype.val e)

private theorem weightAt {g : Space n →ᵃ[ℝ] ℝ} (hg : vertexValues q i g)
    (hsq : s ⊆ q) (hi : i ∈ s) {w : Space n → ℝ} (hw : ∑ j ∈ s, w j = 1)
    (hx : ∑ j ∈ s, w j • j = x) : g x = w i := by
  have hx' : s.affineCombination ℝ id w = x :=
    (s.affineCombination_eq_linear_combination id w hw).trans hx
  rw [← hx', s.map_affineCombination id w hw,
    s.affineCombination_eq_linear_combination _ w hw, Finset.sum_eq_single_of_mem i hi]
  · change w i • g i = w i
    rw [hg.1, smul_eq_mul, mul_one]
  · intro j hj hji
    change w j • g j = 0
    rw [hg.2 j (hsq hj) hji, smul_zero]

private theorem affineWeights (hx : x ∈ affineSpan ℝ (q : Set (Space n))) :
    ∃ w : Space n → ℝ, ∑ j ∈ q, w j = 1 ∧ ∑ j ∈ q, w j • j = x := by
  have hx' : x ∈ affineSpan ℝ (id '' (q : Set (Space n))) := by
    rwa [Set.image_id]
  obtain ⟨t, w, ht, hw, he⟩ := eq_affineCombination_of_mem_affineSpan_image hx'
  have htq : t ⊆ q := ht
  let u := (t : Set (Space n)).indicator w
  have hu : ∑ j ∈ q, u j = 1 := (Finset.sum_indicator_subset w htq).trans hw
  refine ⟨u, hu, ?_⟩
  have he' : x = q.affineCombination ℝ id u :=
    he.trans (Finset.affineCombination_indicator_subset w id htq)
  exact (q.affineCombination_eq_linear_combination id u hu).symm.trans he'.symm

private theorem inPlane (hx : x ∈ hull s) : x ∈ affineSpan ℝ (s : Set (Space n)) := by
  rw [← affineSpan_convexHull (s : Set (Space n))]
  exact subset_affineSpan ℝ _ hx

private theorem hullTest {g : Space n → Space n →ᵃ[ℝ] ℝ}
    (hg : ∀ i ∈ q, vertexValues q i (g i)) (hx : x ∈ affineSpan ℝ (q : Set (Space n))) :
    x ∈ hull q ↔ ∀ i ∈ q, 0 ≤ g i x := by
  unfold hull
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, hsum, he⟩ i hi
    rw [weightAt (hg i hi) (Finset.Subset.refl q) hi hsum he]
    exact hw i hi
  · intro h
    obtain ⟨w, hsum, he⟩ := affineWeights hx
    refine ⟨w, ?_, hsum, he⟩
    intro i hi
    rw [← weightAt (hg i hi) (Finset.Subset.refl q) hi hsum he]
    exact h i hi

private theorem affine_eval_lam {g : Space n → Space n →ᵃ[ℝ] ℝ}
    (hg : ∀ i ∈ s, vertexValues s i (g i))
    (hx : x ∈ affineSpan ℝ (s : Set (Space n))) :
    (∑ i ∈ s, g i x = 1) ∧ (∑ i ∈ s, g i x • i = x) := by
  obtain ⟨w, hsum, he⟩ := affineWeights hx
  have hgw : ∀ i ∈ s, g i x = w i :=
    fun i hi => weightAt (hg i hi) Finset.Subset.rfl hi hsum he
  constructor
  · rw [Finset.sum_congr rfl hgw, hsum]
  · rw [Finset.sum_congr rfl fun i hi => by rw [hgw i hi], he]

private theorem mem_hull_diff_D_iff {K : OMA.S_arxiv_2611_16672_c2.Complex n}
    (hs : s ∈ K.faces) {g : Space n → Space n →ᵃ[ℝ] ℝ}
    (hg : ∀ i ∈ s, vertexValues s i (g i))
    (hx : x ∈ affineSpan ℝ (s : Set (Space n))) :
    x ∈ hull s \ {y | ∃ q ∈ K.faces, q ⊂ s ∧ y ∈ hull q} ↔ ∀ i ∈ s, 0 < g i x := by
  constructor
  · rintro ⟨hx_hull, hx_nD⟩ i hi
    have hnn : ∀ j ∈ s, 0 ≤ g j x := (hullTest hg hx).mp hx_hull
    refine lt_of_le_of_ne (hnn i hi) (Ne.symm ?_)
    intro hzero
    obtain ⟨hsum, he⟩ := affine_eval_lam hg hx
    let t := s.erase i
    have ht_sum : ∑ j ∈ t, g j x = 1 := by
      have h := Finset.add_sum_erase s (fun j => g j x) hi
      linarith
    have ht_ne : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at ht_sum
      exact zero_ne_one ht_sum
    have ht_eq : ∑ j ∈ t, g j x • j = x := by
      have h := Finset.add_sum_erase s (fun j => g j x • j) hi
      rw [hzero, zero_smul, zero_add] at h
      exact h.trans he
    have ht_hull : x ∈ hull t := by
      unfold hull
      rw [Finset.mem_convexHull']
      exact ⟨fun j => g j x, fun j hj => hnn j (Finset.mem_of_mem_erase hj), ht_sum, ht_eq⟩
    exact hx_nD ⟨t, K.down_closed hs (Finset.erase_subset i s) ht_ne,
      Finset.erase_ssubset hi, ht_hull⟩
  · intro hpos
    refine ⟨(hullTest hg hx).mpr fun i hi => (hpos i hi).le, ?_⟩
    rintro ⟨q, _, hqs, hxq⟩
    obtain ⟨i, hi_s, hi_nq⟩ : ∃ i ∈ s, i ∉ q := by
      by_contra hall
      push Not at hall
      exact hqs.2 hall
    obtain ⟨w, _, hsum, he⟩ := Finset.mem_convexHull'.mp hxq
    let u := (q : Set (Space n)).indicator w
    have hu_sum : ∑ j ∈ s, u j = 1 :=
      (Finset.sum_indicator_subset w hqs.1).trans hsum
    have hu_eq : ∑ j ∈ s, u j • j = x := by
      have h1 : ∑ j ∈ s, u j • j = ∑ j ∈ q, w j • j := by
        rw [← Finset.sum_subset hqs.1]
        · refine Finset.sum_congr rfl fun j hj => ?_
          simp [u, hj]
        · intro j _ hjnq
          simp [u, hjnq]
      exact h1.trans he
    have hgi : g i x = 0 := by
      rw [weightAt (hg i hi_s) Finset.Subset.rfl hi_s hu_sum hu_eq]
      simp [u, hi_nq]
    linarith [hpos i hi_s]

private theorem norm_le_of_mem_hull (hx : x ∈ hull s) :
    ‖x‖ ≤ ∑ v ∈ s, ‖v‖ := by
  obtain ⟨w, hw, hsum, he⟩ := Finset.mem_convexHull'.mp hx
  rw [← he]
  calc
    ‖∑ v ∈ s, w v • v‖ ≤ ∑ v ∈ s, ‖w v • v‖ := norm_sum_le s _
    _ = ∑ v ∈ s, w v * ‖v‖ := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw v hv)]
    _ ≤ ∑ v ∈ s, 1 * ‖v‖ := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hle1 : w v ≤ 1 := by
        rw [← hsum]
        exact Finset.single_le_sum (fun u hu => hw u hu) hv
      exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg v)
    _ = ∑ v ∈ s, ‖v‖ := by simp

private theorem prod_sq_le_single {w : Space n → ℝ} (hv0 : i ∈ s)
    (hw_nn : ∀ v ∈ s, 0 ≤ w v) (hw_le1 : ∀ v ∈ s, w v ≤ 1) :
    ∏ v ∈ s, (w v) ^ 2 ≤ w i := by
  rw [← Finset.mul_prod_erase s (fun v => (w v) ^ 2) hv0]
  have hprod_le : ∏ v ∈ s.erase i, (w v) ^ 2 ≤ 1 := by
    refine Finset.prod_le_one (fun v _ => sq_nonneg _) fun v hv => ?_
    have hv' := Finset.mem_of_mem_erase hv
    nlinarith [hw_nn v hv', hw_le1 v hv']
  have hsq_le : (w i) ^ 2 ≤ w i := by
    nlinarith [hw_nn i hv0, hw_le1 i hv0]
  calc
    (w i) ^ 2 * ∏ v ∈ s.erase i, (w v) ^ 2 ≤ (w i) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
    _ = (w i) ^ 2 := mul_one _
    _ ≤ w i := hsq_le

private theorem exists_pos_lt_finset {α : Type*} (S : Finset α) (c : α → ℝ)
    (hc : ∀ a ∈ S, 0 < c a) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ S, ε < c a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, by simp⟩
  | insert a S ha ih =>
    obtain ⟨ε, hε, hlt⟩ := ih fun b hb => hc b (Finset.mem_insert_of_mem hb)
    have hca : 0 < c a := hc a (Finset.mem_insert_self a S)
    refine ⟨min (c a / 2) ε, lt_min (half_pos hca) hε, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · exact (min_le_left _ _).trans_lt (half_lt_self hca)
    · exact (min_le_right _ _).trans_lt (hlt b hbS)

private theorem affine_pos_lower_bound {K : OMA.S_arxiv_2611_16672_c2.Complex n}
    (hs : s ∈ K.faces) {g : Space n → Space n →ᵃ[ℝ] ℝ}
    (hg : ∀ i ∈ s, vertexValues s i (g i))
    (a : Space n →ᵃ[ℝ] ℝ)
    (ha : ∀ z ∈ hull s \ {y | ∃ q ∈ K.faces, q ⊂ s ∧ y ∈ hull q}, 0 < a z) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ hull s \ {y | ∃ q ∈ K.faces, q ⊂ s ∧ y ∈ hull q},
        c * ∏ v ∈ s, (g v z) ^ 2 ≤ a z := by
  let D := {y | ∃ q ∈ K.faces, q ⊂ s ∧ y ∈ hull q}
  have hs_ne : s.Nonempty := K.nonempty_of_mem_faces hs
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  let w0 : Space n → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hw0_sum : ∑ v ∈ s, w0 v = 1 := by
    simp [w0, hcard_pos.ne']
  let z0 : Space n := ∑ v ∈ s, w0 v • v
  have hz0_hull : z0 ∈ hull s := by
    unfold hull
    rw [Finset.mem_convexHull']
    exact ⟨w0, fun _ _ => inv_nonneg.mpr hcard_pos.le, hw0_sum, rfl⟩
  have hz0_lam : ∀ v ∈ s, g v z0 = (s.card : ℝ)⁻¹ :=
    fun v hv => weightAt (hg v hv) Finset.Subset.rfl hv hw0_sum rfl
  have hz0_mem : z0 ∈ hull s \ D :=
    (mem_hull_diff_D_iff hs hg (inPlane hz0_hull)).mpr fun v hv => by
      rw [hz0_lam v hv]
      exact inv_pos.mpr hcard_pos
  have haz0 : 0 < a z0 := ha z0 hz0_mem
  have hav_nn : ∀ v ∈ s, 0 ≤ a v := by
    intro v hv
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < a z0 - a v := by linarith
    let t : ℝ := (-a v) / (2 * (a z0 - a v))
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have ht_lt1 : t < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    let p : Space n := AffineMap.lineMap v z0 t
    have hp_span : p ∈ affineSpan ℝ (s : Set (Space n)) :=
      AffineMap.lineMap_mem t (subset_affineSpan ℝ _ hv) (inPlane hz0_hull)
    have hp_mem : p ∈ hull s \ D := by
      refine (mem_hull_diff_D_iff hs hg hp_span).mpr fun u hu => ?_
      change 0 < g u (AffineMap.lineMap v z0 t)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hz0_lam u hu]
      have hguv : 0 ≤ g u v := by
        by_cases huv : v = u
        · subst huv; rw [(hg v hv).1]; exact zero_le_one
        · rw [(hg u hu).2 v hv huv]
      have h1 : 0 ≤ (1 - t) * g u v := mul_nonneg (by linarith) hguv
      have h2 : 0 < t * (s.card : ℝ)⁻¹ := mul_pos ht_pos (inv_pos.mpr hcard_pos)
      linarith
    have hap : 0 < a p := ha p hp_mem
    change 0 < a (AffineMap.lineMap v z0 t) at hap
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring] at hap
    have hcalc : t * a z0 + (1 - t) * a v = a v / 2 := by
      have hne : a z0 - a v ≠ 0 := hdiff.ne'
      dsimp only [t]
      field_simp [hne]
      ring
    linarith
  have haz0_eq : a z0 = ∑ v ∈ s, (s.card : ℝ)⁻¹ * a v := by
    have hz0' : s.affineCombination ℝ id w0 = z0 :=
      s.affineCombination_eq_linear_combination id w0 hw0_sum
    rw [← hz0', s.map_affineCombination id w0 hw0_sum,
      s.affineCombination_eq_linear_combination _ w0 hw0_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [w0]
  have hex_pos : ∃ v0 ∈ s, 0 < a v0 := by
    by_contra hno
    push Not at hno
    have hle : ∑ v ∈ s, (s.card : ℝ)⁻¹ * a v ≤ 0 :=
      Finset.sum_nonpos fun v hv =>
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hcard_pos.le) (hno v hv)
    linarith
  obtain ⟨v0, hv0_s, hav0_pos⟩ := hex_pos
  refine ⟨a v0, hav0_pos, fun z hz => ?_⟩
  have hz_span := inPlane hz.1
  obtain ⟨hsum, he⟩ := affine_eval_lam hg hz_span
  have hpos := (mem_hull_diff_D_iff hs hg hz_span).mp hz
  have hle1 : ∀ v ∈ s, g v z ≤ 1 := fun v hv => by
    rw [← hsum]
    exact Finset.single_le_sum (fun u hu => (hpos u hu).le) hv
  have haz_eq : a z = ∑ v ∈ s, g v z * a v := by
    have hz' : s.affineCombination ℝ id (fun v => g v z) = z :=
      (s.affineCombination_eq_linear_combination id (fun v => g v z) hsum).trans he
    calc
      a z = a (s.affineCombination ℝ id (fun v => g v z)) := congrArg a hz'.symm
      _ = s.affineCombination ℝ (a ∘ id) (fun v => g v z) :=
        s.map_affineCombination id (fun v => g v z) hsum a
      _ = ∑ v ∈ s, g v z * a v := by
        rw [s.affineCombination_eq_linear_combination _ (fun v => g v z) hsum]
        rfl
  have hterm : g v0 z * a v0 ≤ a z := by
    rw [haz_eq]
    exact Finset.single_le_sum
      (fun v hv => mul_nonneg (hpos v hv).le (hav_nn v hv)) hv0_s
  have hprod := prod_sq_le_single hv0_s (fun v hv => (hpos v hv).le) hle1
  calc
    a v0 * ∏ v ∈ s, (g v z) ^ 2 ≤ a v0 * g v0 z :=
      mul_le_mul_of_nonneg_left hprod hav0_pos.le
    _ = g v0 z * a v0 := mul_comm _ _
    _ ≤ a z := hterm

private theorem simplex_sep_lower_bound {K : OMA.S_arxiv_2611_16672_c2.Complex n}
    (hs : s ∈ K.faces) (hq : q ∈ K.faces) (hns : ¬s ⊆ q)
    {g : Space n → Space n →ᵃ[ℝ] ℝ} (hg : ∀ i ∈ s, vertexValues s i (g i)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ hull s \ {y | ∃ t ∈ K.faces, t ⊂ s ∧ y ∈ hull t},
        ∀ y ∈ hull q, c * ∏ v ∈ s, (g v z) ^ 2 ≤ dist y z := by
  let U : Finset (Space n) := s ∪ q
  let E := ↥U → ℝ
  let Sset : Set E :=
    {d | (∑ v : ↥U, |d v| = 1) ∧ (∑ v : ↥U, d v = 0) ∧
      (∀ v : ↥U, v.val ∈ s \ q → 0 ≤ d v) ∧
      (∀ v : ↥U, v.val ∈ q \ s → d v ≤ 0)}
  have hS_closed : IsClosed Sset := by
    have h1 : IsClosed {d : E | ∑ v : ↥U, |d v| = 1} :=
      isClosed_eq (continuous_finsetSum _ fun v _ => (continuous_apply v).abs) continuous_const
    have h2 : IsClosed {d : E | ∑ v : ↥U, d v = 0} :=
      isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const
    have h3 : IsClosed {d : E | ∀ v : ↥U, v.val ∈ s \ q → 0 ≤ d v} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply v)
    have h4 : IsClosed {d : E | ∀ v : ↥U, v.val ∈ q \ s → d v ≤ 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply v) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_sub : Sset ⊆ Metric.closedBall (0 : E) 1 := by
    intro d hd
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro v
    rw [Real.norm_eq_abs, ← hd.1]
    exact Finset.single_le_sum (fun u _ => abs_nonneg (d u)) (Finset.mem_univ v)
  have hS_compact : IsCompact Sset :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset hS_closed hS_sub
  let phi : E → ℝ := fun d => ‖∑ v : ↥U, d v • v.val‖
  have hphi_cont : Continuous phi :=
    (continuous_finsetSum _ fun v _ => (continuous_apply v).smul continuous_const).norm
  have hphi_pos : ∀ d ∈ Sset, 0 < phi d := by
    intro d hd
    obtain ⟨habs, hsum0, hs_nn, hq_np⟩ := hd
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
    intro hnorm0
    have hvec0 : ∑ v : ↥U, d v • v.val = 0 := norm_eq_zero.mp hnorm0
    let dp : Space n → ℝ := fun x => if hx : x ∈ U then max (d ⟨x, hx⟩) 0 else 0
    let dm : Space n → ℝ := fun x => if hx : x ∈ U then max (-d ⟨x, hx⟩) 0 else 0
    let dfn : Space n → ℝ := fun x => if hx : x ∈ U then d ⟨x, hx⟩ else 0
    have hdp_nn : ∀ x, 0 ≤ dp x := fun x => by
      dsimp only [dp]; split_ifs; exact le_max_right _ _; exact le_rfl
    have hdm_nn : ∀ x, 0 ≤ dm x := fun x => by
      dsimp only [dm]; split_ifs; exact le_max_right _ _; exact le_rfl
    have hsub_eq : ∀ v : ↥U, dp v.val - dm v.val = d v := fun v => by
      simp only [dp, dm, v.property, dite_true]
      rcases le_total (d v) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
    have hadd_eq : ∀ v : ↥U, dp v.val + dm v.val = |d v| := fun v => by
      simp only [dp, dm, v.property, dite_true]
      rcases le_total (d v) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), abs_of_nonpos hle]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), abs_of_nonneg hge]; ring
    have hsum_dp : ∑ v : ↥U, dp v.val = (1 : ℝ) / 2 := by
      have hs1 : ∑ v : ↥U, dp v.val - ∑ v : ↥U, dm v.val = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa [hsub_eq] using hsum0
      have hs2 : ∑ v : ↥U, dp v.val + ∑ v : ↥U, dm v.val = 1 := by
        rw [← Finset.sum_add_distrib]
        simpa [hadd_eq] using habs
      linarith
    have hsum_dm : ∑ v : ↥U, dm v.val = (1 : ℝ) / 2 := by
      have hs2 : ∑ v : ↥U, dp v.val + ∑ v : ↥U, dm v.val = 1 := by
        rw [← Finset.sum_add_distrib]
        simpa [hadd_eq] using habs
      linarith
    have hdp_zero_not_s : ∀ x, x ∉ s → dp x = 0 := by
      intro x hxns
      dsimp only [dp]
      split_ifs with hxU
      · have hxq : x ∈ q \ s := by
          rw [Finset.mem_sdiff]
          rcases Finset.mem_union.mp hxU with hxs | hxq
          · exact absurd hxs hxns
          · exact ⟨hxq, hxns⟩
        exact max_eq_right (hq_np ⟨x, hxU⟩ hxq)
      · rfl
    have hdm_zero_not_q : ∀ x, x ∉ q → dm x = 0 := by
      intro x hxnq
      dsimp only [dm]
      split_ifs with hxU
      · have hxs : x ∈ s \ q := by
          rw [Finset.mem_sdiff]
          rcases Finset.mem_union.mp hxU with hxs | hxq
          · exact ⟨hxs, hxnq⟩
          · exact absurd hxq hxnq
        exact max_eq_right (neg_nonpos.mpr (hs_nn ⟨x, hxU⟩ hxs))
      · rfl
    have hsum_dp_U : ∑ x ∈ U, dp x = (1 : ℝ) / 2 := by
      rw [← Finset.sum_coe_sort U dp]
      exact hsum_dp
    have hsum_dm_U : ∑ x ∈ U, dm x = (1 : ℝ) / 2 := by
      rw [← Finset.sum_coe_sort U dm]
      exact hsum_dm
    have hsum_dp_s : ∑ x ∈ s, (2 * dp x) = 1 := by
      rw [← Finset.mul_sum]
      have hsub : ∑ x ∈ s, dp x = ∑ x ∈ U, dp x :=
        Finset.sum_subset Finset.subset_union_left fun x _ hxns => hdp_zero_not_s x hxns
      rw [hsub, hsum_dp_U]
      norm_num
    have hsum_dm_q : ∑ x ∈ q, (2 * dm x) = 1 := by
      rw [← Finset.mul_sum]
      have hsub : ∑ x ∈ q, dm x = ∑ x ∈ U, dm x :=
        Finset.sum_subset Finset.subset_union_right fun x _ hxnq => hdm_zero_not_q x hxnq
      rw [hsub, hsum_dm_U]
      norm_num
    let p : Space n := ∑ x ∈ s, (2 * dp x) • x
    have hp_s : p ∈ hull s := by
      unfold hull
      rw [Finset.mem_convexHull']
      exact ⟨fun x => 2 * dp x, fun x _ => mul_nonneg zero_le_two (hdp_nn x), hsum_dp_s, rfl⟩
    have hp_eq_q : p = ∑ x ∈ q, (2 * dm x) • x := by
      have h1 : p = (2 : ℝ) • ∑ x ∈ U, dp x • x := by
        dsimp only [p]
        rw [Finset.smul_sum]
        have hsub : ∑ x ∈ s, (2 * dp x) • x = ∑ x ∈ U, (2 * dp x) • x :=
          Finset.sum_subset Finset.subset_union_left fun x _ hxns => by
            rw [hdp_zero_not_s x hxns, mul_zero, zero_smul]
        rw [hsub]
        refine Finset.sum_congr rfl fun x _ => mul_smul 2 (dp x) x
      have h2 : ∑ x ∈ q, (2 * dm x) • x = (2 : ℝ) • ∑ x ∈ U, dm x • x := by
        rw [Finset.smul_sum]
        have hsub : ∑ x ∈ q, (2 * dm x) • x = ∑ x ∈ U, (2 * dm x) • x :=
          Finset.sum_subset Finset.subset_union_right fun x _ hxnq => by
            rw [hdm_zero_not_q x hxnq, mul_zero, zero_smul]
        rw [hsub]
        refine Finset.sum_congr rfl fun x _ => mul_smul 2 (dm x) x
      have h3 : ∑ x ∈ U, dp x • x = ∑ x ∈ U, dm x • x := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        have hsub : ∑ x ∈ U, (dp x • x - dm x • x) = ∑ v : ↥U, d v • v.val := by
          rw [← Finset.sum_coe_sort U (fun x => dp x • x - dm x • x)]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← sub_smul, hsub_eq v]
        rw [hsub, hvec0]
      rw [h1, h2, h3]
    have hp_q : p ∈ hull q := by
      unfold hull
      rw [Finset.mem_convexHull']
      exact ⟨fun x => 2 * dm x, fun x _ => mul_nonneg zero_le_two (hdm_nn x),
        hsum_dm_q, hp_eq_q.symm⟩
    have hp_inter : p ∈ hull (s ∩ q) := by
      unfold hull at hp_s hp_q ⊢
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hs hq ⟨hp_s, hp_q⟩
    obtain ⟨r, _, hr_sum, hr_eq⟩ := Finset.mem_convexHull'.mp hp_inter
    let rext : Space n → ℝ := fun x => if x ∈ s ∩ q then r x else 0
    have hrext_sum_s : ∑ x ∈ s, rext x = 1 := by
      calc
        ∑ x ∈ s, rext x = ∑ x ∈ s ∩ q, rext x :=
          (Finset.sum_subset Finset.inter_subset_left fun x _ hxni => if_neg hxni).symm
        _ = ∑ x ∈ s ∩ q, r x := Finset.sum_congr rfl fun x hx => if_pos hx
        _ = 1 := hr_sum
    have hrext_eq_s : ∑ x ∈ s, rext x • x = p := by
      calc
        ∑ x ∈ s, rext x • x = ∑ x ∈ s ∩ q, rext x • x :=
          (Finset.sum_subset Finset.inter_subset_left fun x _ hxni => by
            dsimp only [rext]; rw [if_neg hxni, zero_smul]).symm
        _ = ∑ x ∈ s ∩ q, r x • x :=
          Finset.sum_congr rfl fun x hx => by dsimp only [rext]; rw [if_pos hx]
        _ = p := hr_eq
    have hdp_zero_sdiff : ∀ x ∈ s \ q, dp x = 0 := by
      intro x hx
      have hxs : x ∈ s := (Finset.mem_sdiff.mp hx).1
      have hxnq : x ∉ q := (Finset.mem_sdiff.mp hx).2
      have h1 : g x p = 2 * dp x :=
        weightAt (hg x hxs) Finset.Subset.rfl hxs hsum_dp_s rfl
      have h2 : g x p = rext x :=
        weightAt (hg x hxs) Finset.Subset.rfl hxs hrext_sum_s hrext_eq_s
      have h3 : rext x = 0 := by simp [rext, hxnq]
      linarith
    have hgq_ex : ∀ u ∈ q, ∃ l : Space n →ᵃ[ℝ] ℝ, vertexValues q u l :=
      fun u hu => faceCoordinate hq hu
    let gq : Space n → Space n →ᵃ[ℝ] ℝ :=
      fun u => if hu : u ∈ q then Classical.choose (hgq_ex u hu) else 0
    have hgq : ∀ u ∈ q, vertexValues q u (gq u) := fun u hu => by
      simp only [gq, hu, dite_true]
      exact Classical.choose_spec (hgq_ex u hu)
    have hrext_sum_q : ∑ x ∈ q, rext x = 1 := by
      calc
        ∑ x ∈ q, rext x = ∑ x ∈ s ∩ q, rext x :=
          (Finset.sum_subset Finset.inter_subset_right fun x _ hxni => if_neg hxni).symm
        _ = ∑ x ∈ s ∩ q, r x := Finset.sum_congr rfl fun x hx => if_pos hx
        _ = 1 := hr_sum
    have hrext_eq_q : ∑ x ∈ q, rext x • x = p := by
      calc
        ∑ x ∈ q, rext x • x = ∑ x ∈ s ∩ q, rext x • x :=
          (Finset.sum_subset Finset.inter_subset_right fun x _ hxni => by
            dsimp only [rext]; rw [if_neg hxni, zero_smul]).symm
        _ = ∑ x ∈ s ∩ q, r x • x :=
          Finset.sum_congr rfl fun x hx => by dsimp only [rext]; rw [if_pos hx]
        _ = p := hr_eq
    have hdm_zero_qdiff : ∀ x ∈ q \ s, dm x = 0 := by
      intro x hx
      have hxq : x ∈ q := (Finset.mem_sdiff.mp hx).1
      have hxns : x ∉ s := (Finset.mem_sdiff.mp hx).2
      have h1 : gq x p = 2 * dm x :=
        weightAt (hgq x hxq) Finset.Subset.rfl hxq hsum_dm_q hp_eq_q.symm
      have h2 : gq x p = rext x :=
        weightAt (hgq x hxq) Finset.Subset.rfl hxq hrext_sum_q hrext_eq_q
      have h3 : rext x = 0 := by simp [rext, hxns]
      linarith
    have hdf_zero_not_s : ∀ x, x ∉ s → dfn x = 0 := by
      intro x hxns
      dsimp only [dfn]
      split_ifs with hxU
      · have hxq : x ∈ q \ s := by
          rw [Finset.mem_sdiff]
          rcases Finset.mem_union.mp hxU with hxs | hxq
          · exact absurd hxs hxns
          · exact ⟨hxq, hxns⟩
        have h1 : dp x = 0 := hdp_zero_not_s x hxns
        have h2 : dm x = 0 := hdm_zero_qdiff x hxq
        have hsub := hsub_eq ⟨x, hxU⟩
        linarith
      · rfl
    have hdf_sum_s : ∑ x ∈ s, dfn x = 0 := by
      have h1 : ∑ x ∈ s, dfn x = ∑ x ∈ U, dfn x :=
        Finset.sum_subset Finset.subset_union_left fun x _ hxns => hdf_zero_not_s x hxns
      rw [h1, ← Finset.sum_coe_sort U dfn]
      simpa [dfn] using hsum0
    have hdf_vec_s : ∑ x ∈ s, dfn x • x = 0 := by
      have h1 : ∑ x ∈ s, dfn x • x = ∑ x ∈ U, dfn x • x :=
        Finset.sum_subset Finset.subset_union_left fun x _ hxns => by
          rw [hdf_zero_not_s x hxns, zero_smul]
      rw [h1, ← Finset.sum_coe_sort U (fun x => dfn x • x)]
      simpa [dfn] using hvec0
    obtain ⟨v0, hv0⟩ := K.nonempty_of_mem_faces hs
    let wt : Space n → ℝ := fun x => (if x = v0 then 1 else 0) + dfn x
    have hwt_sum : ∑ x ∈ s, wt x = 1 := by
      simp only [wt, Finset.sum_add_distrib, Finset.sum_ite_eq', hv0, ite_true, hdf_sum_s, add_zero]
    have hwt_vec : ∑ x ∈ s, wt x • x = v0 := by
      have h : ∑ x ∈ s, wt x • x =
          (∑ x ∈ s, (if x = v0 then (1 : ℝ) else 0) • x) + ∑ x ∈ s, dfn x • x := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => add_smul _ _ _
      rw [h, hdf_vec_s, add_zero, Finset.sum_eq_single_of_mem v0 hv0]
      · simp
      · intro x _ hxv0; simp [hxv0]
    have hdf_zero_s : ∀ x ∈ s, dfn x = 0 := by
      intro x hxs
      have h1 : g x v0 = wt x := weightAt (hg x hxs) Finset.Subset.rfl hxs hwt_sum hwt_vec
      have h2 : g x v0 = if x = v0 then 1 else 0 := by
        by_cases hxv0 : x = v0
        · subst hxv0; simp [(hg x hxs).1]
        · simp [hxv0, (hg x hxs).2 v0 hv0 (Ne.symm hxv0)]
      dsimp only [wt] at h1
      linarith
    have hd_all_zero : ∀ v : ↥U, d v = 0 := by
      intro v
      have hv : dfn v.val = d v := by simp [dfn, v.property]
      rw [← hv]
      by_cases hvs : v.val ∈ s
      · exact hdf_zero_s v.val hvs
      · exact hdf_zero_not_s v.val hvs
    have h01 : (0 : ℝ) = 1 := by
      calc
        (0 : ℝ) = ∑ v : ↥U, |d v| := by simp [hd_all_zero]
        _ = 1 := habs
    exact zero_ne_one h01
  obtain ⟨v1, hv1_s, hv1_nq⟩ : ∃ v1 ∈ s, v1 ∉ q := by
    by_contra hall
    push Not at hall
    exact hns hall
  obtain ⟨v2, hv2_q⟩ := K.nonempty_of_mem_faces hq
  have hv12 : v1 ≠ v2 := fun h => hv1_nq (h ▸ hv2_q)
  have hSne : Sset.Nonempty := by
    let d0 : E := fun v =>
      (if v.val = v1 then (1 : ℝ) / 2 else 0) - (if v.val = v2 then (1 : ℝ) / 2 else 0)
    have hv1U : v1 ∈ U := Finset.mem_union_left q hv1_s
    have hv2U : v2 ∈ U := Finset.mem_union_right s hv2_q
    refine ⟨d0, ?_, ?_, ?_, ?_⟩
    · have habs : ∀ v : ↥U, |d0 v| =
          (if v.val = v1 then (1 : ℝ) / 2 else 0) + (if v.val = v2 then (1 : ℝ) / 2 else 0) := by
        intro v
        dsimp only [d0]
        by_cases h1 : v.val = v1
        · simp [h1, hv12]
        · by_cases h2 : v.val = v2
          · simp [h2, hv12.symm]
          · simp [h1, h2]
      simp_rw [habs, Finset.sum_add_distrib]
      have s1 : ∑ v : ↥U, (if v.val = v1 then (1 : ℝ) / 2 else 0) = 1 / 2 := by
        rw [Finset.sum_coe_sort U (fun x => if x = v1 then (1 : ℝ) / 2 else 0)]
        simp [hv1U]
      have s2 : ∑ v : ↥U, (if v.val = v2 then (1 : ℝ) / 2 else 0) = 1 / 2 := by
        rw [Finset.sum_coe_sort U (fun x => if x = v2 then (1 : ℝ) / 2 else 0)]
        simp [hv2U]
      linarith
    · simp only [d0, Finset.sum_sub_distrib]
      have s1 : ∑ v : ↥U, (if v.val = v1 then (1 : ℝ) / 2 else 0) = 1 / 2 := by
        rw [Finset.sum_coe_sort U (fun x => if x = v1 then (1 : ℝ) / 2 else 0)]
        simp [hv1U]
      have s2 : ∑ v : ↥U, (if v.val = v2 then (1 : ℝ) / 2 else 0) = 1 / 2 := by
        rw [Finset.sum_coe_sort U (fun x => if x = v2 then (1 : ℝ) / 2 else 0)]
        simp [hv2U]
      linarith
    · intro v hv
      have hvnq : v.val ∉ q := (Finset.mem_sdiff.mp hv).2
      have hnv2 : v.val ≠ v2 := fun h => hvnq (h ▸ hv2_q)
      dsimp only [d0]
      simp only [hnv2, ite_false, sub_zero]
      split_ifs <;> norm_num
    · intro v hv
      have hvns : v.val ∉ s := (Finset.mem_sdiff.mp hv).2
      have hnv1 : v.val ≠ v1 := fun h => hvns (h ▸ hv1_s)
      dsimp only [d0]
      simp only [hnv1, ite_false, zero_sub]
      split_ifs <;> norm_num
  obtain ⟨d0, hd0_mem, hd0_min⟩ := hS_compact.exists_isMinOn hSne hphi_cont.continuousOn
  refine ⟨phi d0, hphi_pos d0 hd0_mem, fun z hz y hy => ?_⟩
  have hz_span := inPlane hz.1
  obtain ⟨hsum_z, he_z⟩ := affine_eval_lam hg hz_span
  have hz_pos := (mem_hull_diff_D_iff hs hg hz_span).mp hz
  have hz_le1 : ∀ v ∈ s, g v z ≤ 1 := fun v hv => by
    rw [← hsum_z]
    exact Finset.single_le_sum (fun u hu => (hz_pos u hu).le) hv
  obtain ⟨mu, hmu_nn, hmu_sum, hmu_eq⟩ := Finset.mem_convexHull'.mp hy
  let w : E := fun v => (if v.val ∈ s then g v.val z else 0) - (if v.val ∈ q then mu v.val else 0)
  let M : ℝ := ∑ v : ↥U, |w v|
  have hv1U : v1 ∈ U := Finset.mem_union_left q hv1_s
  have hwv1 : w ⟨v1, hv1U⟩ = g v1 z := by
    simp [w, hv1_s, hv1_nq]
  have hM_ge : g v1 z ≤ M := by
    have h1 : |w ⟨v1, hv1U⟩| ≤ M :=
      Finset.single_le_sum (fun u _ => abs_nonneg (w u)) (Finset.mem_univ (⟨v1, hv1U⟩ : ↥U))
    rw [hwv1, abs_of_pos (hz_pos v1 hv1_s)] at h1
    exact h1
  have hM_pos : 0 < M := lt_of_lt_of_le (hz_pos v1 hv1_s) hM_ge
  let d : E := fun v => M⁻¹ * w v
  have hd_mem : d ∈ Sset := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        ∑ v : ↥U, |M⁻¹ * w v| = ∑ v : ↥U, M⁻¹ * |w v| :=
          Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        _ = M⁻¹ * M := by rw [← Finset.mul_sum]
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    · rw [← Finset.mul_sum]
      have hws : ∑ v : ↥U, w v = 0 := by
        simp only [w, Finset.sum_sub_distrib]
        have h1 : ∑ v : ↥U, (if v.val ∈ s then g v.val z else 0) = 1 := by
          rw [Finset.sum_coe_sort U (fun x => if x ∈ s then g x z else 0),
            ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.union_inter_cancel_left]
          exact hsum_z
        have h2 : ∑ v : ↥U, (if v.val ∈ q then mu v.val else 0) = 1 := by
          rw [Finset.sum_coe_sort U (fun x => if x ∈ q then mu x else 0),
            ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.union_inter_cancel_right]
          exact hmu_sum
        linarith
      rw [hws, mul_zero]
    · intro v hv
      obtain ⟨hvs, hvnq⟩ := Finset.mem_sdiff.mp hv
      have hwv : w v = g v.val z := by simp [w, hvs, hvnq]
      exact mul_nonneg (inv_nonneg.mpr hM_pos.le) (by rw [hwv]; exact (hz_pos v.val hvs).le)
    · intro v hv
      obtain ⟨hvq, hvns⟩ := Finset.mem_sdiff.mp hv
      have hwv : w v = -mu v.val := by simp [w, hvns, hvq]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hM_pos.le)
        (by rw [hwv]; exact neg_nonpos.mpr (hmu_nn v.val hvq))
  have hvec_w : ∑ v : ↥U, w v • v.val = z - y := by
    have h1 : ∑ v : ↥U, w v • v.val =
        (∑ v : ↥U, (if v.val ∈ s then g v.val z else 0) • v.val) -
        (∑ v : ↥U, (if v.val ∈ q then mu v.val else 0) • v.val) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => sub_smul _ _ _
    have hs1 : ∑ v : ↥U, (if v.val ∈ s then g v.val z else 0) • v.val = z := by
      rw [Finset.sum_coe_sort U (fun x => (if x ∈ s then g x z else 0) • x)]
      have hsub : ∑ x ∈ s, g x z • x = ∑ x ∈ U, (if x ∈ s then g x z else 0) • x := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hxns; simp [hxns]
      rw [← hsub, he_z]
    have hq1 : ∑ v : ↥U, (if v.val ∈ q then mu v.val else 0) • v.val = y := by
      rw [Finset.sum_coe_sort U (fun x => (if x ∈ q then mu x else 0) • x)]
      have hsub : ∑ x ∈ q, mu x • x = ∑ x ∈ U, (if x ∈ q then mu x else 0) • x := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · refine Finset.sum_congr rfl fun x hx => by simp [hx]
        · intro x _ hxnq; simp [hxnq]
      rw [← hsub, hmu_eq]
    rw [h1, hs1, hq1]
  have hphid : phi d = M⁻¹ * dist y z := by
    dsimp only [phi, d]
    have hsm : ∑ v : ↥U, (M⁻¹ * w v) • v.val = M⁻¹ • ∑ v : ↥U, w v • v.val := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => mul_smul _ _ _
    rw [hsm, hvec_w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM_pos),
      dist_comm, dist_eq_norm]
  have hmin : phi d0 ≤ M⁻¹ * dist y z := by
    rw [← hphid]
    exact hd0_min hd_mem
  have hdist : phi d0 * M ≤ dist y z := by
    have h := mul_le_mul_of_nonneg_left hmin hM_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h
    linarith
  have hprod := prod_sq_le_single hv1_s (fun v hv => (hz_pos v hv).le) hz_le1
  calc
    phi d0 * ∏ v ∈ s, (g v z) ^ 2 ≤ phi d0 * g v1 z :=
      mul_le_mul_of_nonneg_left hprod (hphi_pos d0 hd0_mem).le
    _ ≤ phi d0 * M := mul_le_mul_of_nonneg_left hM_ge (hphi_pos d0 hd0_mem).le
    _ ≤ dist y z := hdist

end SimplexHelpers

private theorem solution_aux :
    OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n K hK s hs D f hf
  have hlam_ex : ∀ i ∈ s, ∃ g : Space n →ᵃ[ℝ] ℝ, vertexValues s i g :=
    fun i hi => faceCoordinate hs hi
  let lam : Space n → Space n →ᵃ[ℝ] ℝ :=
    fun i => if hi : i ∈ s then Classical.choose (hlam_ex i hi) else 0
  have hlam : ∀ i ∈ s, vertexValues s i (lam i) := fun i hi => by
    simp only [lam, hi, dite_true]
    exact Classical.choose_spec (hlam_ex i hi)
  let M : ℝ := 1 + ∑ v ∈ s, ‖v‖
  have hM_ge1 : 1 ≤ M :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => norm_nonneg v)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let R : ℝ := 1 + (n : ℝ) * M ^ 2
  have hR_ge1 : 1 ≤ R :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg M))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let b : Space n → ℝ := fun x => R - ∑ j : Fin n, (x j) ^ 2
  have hb_hull : ∀ z ∈ hull s, 1 ≤ b z ∧ b z ≤ R := by
    intro z hz
    have hnorm : ‖z‖ ≤ M := (norm_le_of_mem_hull hz).trans (by dsimp only [M]; linarith)
    have hsq_sum : ∑ j : Fin n, (z j) ^ 2 ≤ (n : ℝ) * M ^ 2 := by
      calc
        ∑ j : Fin n, (z j) ^ 2 ≤ ∑ _j : Fin n, M ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : |z j| ≤ M := (norm_le_pi_norm z j).trans hnorm
          nlinarith [abs_nonneg (z j), sq_abs (z j)]
        _ = (n : ℝ) * M ^ 2 := by simp
    refine ⟨?_, ?_⟩
    · dsimp only [b, R]; linarith
    · have hnn : 0 ≤ ∑ j : Fin n, (z j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      dsimp only [b]; linarith
  have hb_bounded : ∀ x : Space n, 0 < b x → x ∈ Metric.closedBall (0 : Space n) (Real.sqrt R) := by
    intro x hbx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
    intro j
    have hj_sq : (x j) ^ 2 ≤ R := by
      have h1 : (x j) ^ 2 ≤ ∑ k : Fin n, (x k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
      dsimp only [b] at hbx
      linarith
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hj_sq
  let Ffaces : Finset (Finset (Space n)) := hK.toFinset
  let Qsep : Finset (Finset (Space n)) := Ffaces.filter (fun q => ¬s ⊆ q)
  have hsep_ex : ∀ q ∈ Qsep, ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ hull s \ D, ∀ y ∈ hull q, c * ∏ v ∈ s, (lam v z) ^ 2 ≤ dist y z := by
    intro q hq
    obtain ⟨hqF, hns⟩ := Finset.mem_filter.mp hq
    exact simplex_sep_lower_bound hs (hK.mem_toFinset.mp hqF) hns hlam
  let csep : Finset (Space n) → ℝ :=
    fun q => if hq : q ∈ Qsep then Classical.choose (hsep_ex q hq) / R ^ 2 else 1
  have hcsep_pos : ∀ q ∈ Qsep, 0 < csep q := by
    intro q hq
    simp only [csep, hq, dite_true]
    exact div_pos (Classical.choose_spec (hsep_ex q hq)).1 (sq_pos_of_pos hR_pos)
  obtain ⟨ε1, hε1_pos, hε1_lt⟩ := exists_pos_lt_finset Qsep csep hcsep_pos
  let Qsup : Finset (Finset (Space n)) := Ffaces.filter (fun q => s ⊆ q)
  let Pairs : Finset (Finset (Space n) × Space n) := Qsup ×ˢ s
  have htest_ex : ∀ p ∈ Pairs, ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ hull s \ D, c * ∏ v ∈ s, (lam v z) ^ 2 ≤ f p.1 p.2 z := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hqF, hsub⟩ := Finset.mem_filter.mp hp1
    exact affine_pos_lower_bound hs hlam (f p.1 p.2)
      (hf p.1 (hK.mem_toFinset.mp hqF) hsub p.2 hp2)
  let ctest : Finset (Space n) × Space n → ℝ :=
    fun p => if hp : p ∈ Pairs then Classical.choose (htest_ex p hp) / R ^ 2 else 1
  have hctest_pos : ∀ p ∈ Pairs, 0 < ctest p := by
    intro p hp
    simp only [ctest, hp, dite_true]
    exact div_pos (Classical.choose_spec (htest_ex p hp)).1 (sq_pos_of_pos hR_pos)
  obtain ⟨ε2, hε2_pos, hε2_lt⟩ := exists_pos_lt_finset Pairs ctest hctest_pos
  let ε : ℝ := min ε1 ε2
  have hε_pos : 0 < ε := lt_min hε1_pos hε2_pos
  let ρ : Space n → ℝ := fun x => ε * (psi (b x) * ∏ i ∈ s, psi (lam i x))
  let qpoly : Space n → ℝ := fun x => ε * ((b x) ^ 2 * ∏ i ∈ s, (lam i x) ^ 2)
  have hb_cd : ContDiff ℝ ∞ b :=
    contDiff_const.sub (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  have hlam_cd : ∀ i ∈ s, ContDiff ℝ ∞ (lam i) := fun i _ => contDiff_affine_real (lam i)
  have hqpoly_cd : ContDiff ℝ ∞ qpoly :=
    contDiff_const.mul ((hb_cd.pow 2).mul
      (contDiff_finset_prod s (fun i x => (lam i x) ^ 2) fun i hi => (hlam_cd i hi).pow 2))
  have hρ_pos_iff : ∀ x, 0 < ρ x ↔ 0 < b x ∧ ∀ i ∈ s, 0 < lam i x := by
    intro x
    dsimp only [ρ]
    constructor
    · intro h
      have hmul : 0 < psi (b x) * ∏ i ∈ s, psi (lam i x) :=
        pos_of_mul_pos_right h hε_pos.le
      have hprod_nn : 0 ≤ ∏ i ∈ s, psi (lam i x) :=
        Finset.prod_nonneg fun i _ => psi_nonneg _
      have hb_pos : 0 < psi (b x) := pos_of_mul_pos_left hmul hprod_nn
      have hprod_pos : 0 < ∏ i ∈ s, psi (lam i x) :=
        pos_of_mul_pos_right hmul (psi_nonneg _)
      refine ⟨(psi_pos_iff _).mp hb_pos, fun i hi => (psi_pos_iff _).mp ?_⟩
      by_contra hle
      push Not at hle
      have h0 : psi (lam i x) = 0 := le_antisymm hle (psi_nonneg _)
      have hp0 : ∏ j ∈ s, psi (lam j x) = 0 := Finset.prod_eq_zero hi h0
      linarith
    · rintro ⟨hbx, hlamx⟩
      refine mul_pos hε_pos (mul_pos ((psi_pos_iff _).mpr hbx) ?_)
      exact Finset.prod_pos fun i hi => (psi_pos_iff _).mpr (hlamx i hi)
  have hρ_ev_eq : ∀ x, 0 < ρ x → ρ =ᶠ[𝓝 x] qpoly := by
    intro x hx
    obtain ⟨hbx, hlamx⟩ := (hρ_pos_iff x).mp hx
    have h1 : ∀ᶠ y in 𝓝 x, 0 < b y :=
      (hb_cd.continuous.tendsto x).eventually (eventually_gt_nhds hbx)
    have h2 : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, 0 < lam i y := by
      refine (eventually_all_finset s).mpr fun i hi => ?_
      exact ((hlam_cd i hi).continuous.tendsto x).eventually (eventually_gt_nhds (hlamx i hi))
    filter_upwards [h1, h2] with y hby hlamy
    dsimp only [ρ, qpoly]
    rw [psi_eq_sq hby.le]
    congr 2
    exact Finset.prod_congr rfl fun i hi => psi_eq_sq (hlamy i hi).le
  refine ⟨ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. DefinableGraph
  · refine definableGraph_of_df ?_
    have hb_df : DF b := by
      have hsum_df : DF (fun x : Space n => ∑ j : Fin n, (x j) ^ 2) :=
        df_sum Finset.univ (fun j x => (x j) ^ 2) fun j => by
          simpa only [sq] using df_mul (df_proj j) (df_proj j)
      exact df_sub (df_const R) hsum_df
    have hprod_df : DF (fun x : Space n => ∏ i ∈ s, psi (lam i x)) :=
      df_prod s (fun i x => psi (lam i x)) fun i _ => df_psi (df_affine_real (lam i))
    exact df_mul (df_const ε) (df_mul (df_psi hb_df) hprod_df)
  -- 2. ContDiff ℝ 1 ρ
  · have hb1 : ContDiff ℝ 1 b := hb_cd.of_le (by simp)
    have hlam1 : ∀ i ∈ s, ContDiff ℝ 1 (lam i) := fun i hi => (hlam_cd i hi).of_le (by simp)
    exact contDiff_const.mul ((contDiff_one_psi.comp hb1).mul
      (contDiff_finset_prod s (fun i x => psi (lam i x))
        fun i hi => contDiff_one_psi.comp (hlam1 i hi)))
  -- 3. ∀ x, 0 ≤ ρ x
  · intro x
    exact mul_nonneg hε_pos.le (mul_nonneg (psi_nonneg _)
      (Finset.prod_nonneg fun i _ => psi_nonneg _))
  -- 4. ∀ x, 0 < ρ x → ContDiffAt ℝ ∞ ρ x
  · intro x hx
    exact (hqpoly_cd.contDiffAt).congr_of_eventuallyEq (hρ_ev_eq x hx)
  -- 5. ∀ k, ∃ C, ∀ x, 0 < ρ x → ‖iteratedFDeriv ℝ k ρ x‖ ≤ C
  · intro k
    have hkle : (k : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hcont : Continuous (fun x : Space n => iteratedFDeriv ℝ k qpoly x) :=
      hqpoly_cd.continuous_iteratedFDeriv hkle
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : Space n) (Real.sqrt R)).exists_bound_of_continuousOn
        hcont.continuousOn
    refine ⟨C, fun x hx => ?_⟩
    have heq_k : iteratedFDeriv ℝ k ρ x = iteratedFDeriv ℝ k qpoly x :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ (hρ_ev_eq x hx) k).eq_of_nhds
    rw [heq_k]
    exact hC x (hb_bounded x ((hρ_pos_iff x).mp hx).1)
  -- 6. ∀ z ∈ affineSpan ℝ s, 0 < ρ z ↔ z ∈ hull s \ D
  · intro z hz_span
    rw [hρ_pos_iff z, mem_hull_diff_D_iff hs hlam hz_span]
    constructor
    · exact fun h => h.2
    · intro hpos
      have hz_hull : z ∈ hull s := (hullTest hlam hz_span).mpr fun i hi => (hpos i hi).le
      exact ⟨lt_of_lt_of_le zero_lt_one (hb_hull z hz_hull).1, hpos⟩
  -- 7. ∃ m C, ∀ z ∈ hull s \ D, Metric.infDist z D ^ (m + 1) ≤ C * ρ z
  · by_cases hcard : s.card ≤ 1
    · have hD_empty : D = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨q, hq_faces, hq_ssub, _⟩
        have h1 : 1 ≤ q.card := (K.nonempty_of_mem_faces hq_faces).card_pos
        have h2 : q.card < s.card := Finset.card_lt_card hq_ssub
        omega
      refine ⟨0, 0, fun z _ => ?_⟩
      rw [hD_empty, Metric.infDist_empty, zero_pow (Nat.succ_ne_zero 0), zero_mul]
    · push Not at hcard
      refine ⟨2 * s.card - 1, (2 * M) ^ (2 * s.card) / ε, fun z hz => ?_⟩
      have hz_span := inPlane hz.1
      obtain ⟨hsum_z, he_z⟩ := affine_eval_lam hlam hz_span
      have hz_pos := (mem_hull_diff_D_iff hs hlam hz_span).mp hz
      have hinf_le : ∀ i ∈ s, Metric.infDist z D ≤ (2 * M) * lam i z := by
        intro i hi
        let t := s.erase i
        have ht_card : 1 ≤ t.card := by
          rw [Finset.card_erase_of_mem hi]
          omega
        have ht_ne : t.Nonempty := Finset.card_pos.mp ht_card
        have ht_faces : t ∈ K.faces := K.down_closed hs (Finset.erase_subset i s) ht_ne
        have ht_ssub : t ⊂ s := Finset.erase_ssubset hi
        have h1sub : ∑ v ∈ t, lam v z = 1 - lam i z := by
          have h := Finset.add_sum_erase s (fun v => lam v z) hi
          linarith
        have h1sub_pos : 0 < 1 - lam i z := by
          obtain ⟨j, hj⟩ := ht_ne
          have hle : lam j z ≤ ∑ v ∈ t, lam v z :=
            Finset.single_le_sum (fun v hv => (hz_pos v (Finset.mem_of_mem_erase hv)).le) hj
          linarith [hz_pos j (Finset.mem_of_mem_erase hj)]
        let y : Space n := (1 - lam i z)⁻¹ • ∑ v ∈ t, lam v z • v
        have hy_hull : y ∈ hull t := by
          unfold hull
          rw [Finset.mem_convexHull']
          refine ⟨fun v => (1 - lam i z)⁻¹ * lam v z,
            fun v hv => mul_nonneg (inv_nonneg.mpr h1sub_pos.le)
              (hz_pos v (Finset.mem_of_mem_erase hv)).le, ?_, ?_⟩
          · rw [← Finset.mul_sum, h1sub, inv_mul_cancel₀ h1sub_pos.ne']
          · dsimp only [y]
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun v _ => mul_smul _ _ _
        have hy_D : y ∈ D := ⟨t, ht_faces, ht_ssub, hy_hull⟩
        have hy_hull_s : y ∈ hull s :=
          convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset i s)) hy_hull
        have hzy : z - y = lam i z • (i - y) := by
          have hsum_vec : ∑ v ∈ t, lam v z • v = (1 - lam i z) • y := by
            dsimp only [y]
            rw [smul_smul, mul_inv_cancel₀ h1sub_pos.ne', one_smul]
          have hz_eq : z = lam i z • i + (1 - lam i z) • y := by
            calc
              z = ∑ v ∈ s, lam v z • v := he_z.symm
              _ = lam i z • i + ∑ v ∈ t, lam v z • v :=
                (Finset.add_sum_erase s (fun v => lam v z • v) hi).symm
              _ = lam i z • i + (1 - lam i z) • y := by rw [hsum_vec]
          conv_lhs => rw [hz_eq]
          rw [sub_smul, one_smul, smul_sub]
          abel
        have hi_norm : ‖i‖ ≤ M := by
          have h1 : ‖i‖ ≤ ∑ v ∈ s, ‖v‖ :=
            Finset.single_le_sum (fun v _ => norm_nonneg v) hi
          dsimp only [M]; linarith
        have hy_norm : ‖y‖ ≤ M :=
          (norm_le_of_mem_hull hy_hull_s).trans (by dsimp only [M]; linarith)
        have hiy_norm : ‖i - y‖ ≤ 2 * M := by
          calc
            ‖i - y‖ ≤ ‖i‖ + ‖y‖ := norm_sub_le i y
            _ ≤ M + M := add_le_add hi_norm hy_norm
            _ = 2 * M := by ring
        calc
          Metric.infDist z D ≤ dist z y := Metric.infDist_le_dist_of_mem hy_D
          _ = ‖z - y‖ := dist_eq_norm z y
          _ = lam i z * ‖i - y‖ := by
            rw [hzy, norm_smul, Real.norm_eq_abs, abs_of_pos (hz_pos i hi)]
          _ ≤ lam i z * (2 * M) :=
            mul_le_mul_of_nonneg_left hiy_norm (hz_pos i hi).le
          _ = (2 * M) * lam i z := mul_comm _ _
      have hexp : 2 * s.card - 1 + 1 = 2 * s.card := by omega
      rw [hexp]
      have hpow_prod : Metric.infDist z D ^ (2 * s.card) =
          ∏ _i ∈ s, Metric.infDist z D ^ 2 := by
        rw [Finset.prod_const, ← pow_mul, mul_comm]
      have hprod_le : ∏ _i ∈ s, Metric.infDist z D ^ 2 ≤
          (2 * M) ^ (2 * s.card) * ∏ i ∈ s, (lam i z) ^ 2 := by
        calc
          ∏ _i ∈ s, Metric.infDist z D ^ 2 ≤ ∏ i ∈ s, ((2 * M) ^ 2 * (lam i z) ^ 2) := by
            refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun i hi => ?_
            have h1 := hinf_le i hi
            have hsq := pow_le_pow_left₀ Metric.infDist_nonneg h1 2
            simpa [mul_pow] using hsq
          _ = (∏ _i ∈ s, (2 * M) ^ 2) * ∏ i ∈ s, (lam i z) ^ 2 := Finset.prod_mul_distrib
          _ = (2 * M) ^ (2 * s.card) * ∏ i ∈ s, (lam i z) ^ 2 := by
            rw [Finset.prod_const, ← pow_mul, mul_comm]
      have hρ_ge : ε * ∏ i ∈ s, (lam i z) ^ 2 ≤ ρ z := by
        dsimp only [ρ]
        have hb1 : 1 ≤ psi (b z) := by
          rw [psi_eq_sq (le_trans zero_le_one (hb_hull z hz.1).1)]
          nlinarith [(hb_hull z hz.1).1]
        have hlam_eq : ∏ i ∈ s, psi (lam i z) = ∏ i ∈ s, (lam i z) ^ 2 :=
          Finset.prod_congr rfl fun i hi => psi_eq_sq (hz_pos i hi).le
        rw [hlam_eq]
        have hprod_nn : 0 ≤ ∏ i ∈ s, (lam i z) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
        have hmul : 1 * ∏ i ∈ s, (lam i z) ^ 2 ≤ psi (b z) * ∏ i ∈ s, (lam i z) ^ 2 :=
          mul_le_mul_of_nonneg_right hb1 hprod_nn
        rw [one_mul] at hmul
        exact mul_le_mul_of_nonneg_left hmul hε_pos.le
      rw [hpow_prod]
      calc
        ∏ _i ∈ s, Metric.infDist z D ^ 2
            ≤ (2 * M) ^ (2 * s.card) * ∏ i ∈ s, (lam i z) ^ 2 := hprod_le
        _ = ((2 * M) ^ (2 * s.card) / ε) * (ε * ∏ i ∈ s, (lam i z) ^ 2) := by
          field_simp [hε_pos.ne']
        _ ≤ ((2 * M) ^ (2 * s.card) / ε) * ρ z :=
          mul_le_mul_of_nonneg_left hρ_ge (div_nonneg (pow_nonneg (by linarith) _) hε_pos.le)
  -- 8. ∀ z ∈ hull s \ D, ∀ q ∈ K.faces, ¬s ⊆ q → ∀ y ∈ hull q, ρ z < dist y z
  · intro z hz q hq hns y hy
    have hz_pos := (mem_hull_diff_D_iff hs hlam (inPlane hz.1)).mp hz
    have hqQ : q ∈ Qsep := Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hq, hns⟩
    have hε_lt_q : ε < Classical.choose (hsep_ex q hqQ) / R ^ 2 := by
      have h1 : ε < csep q := (min_le_left ε1 ε2).trans_lt (hε1_lt q hqQ)
      dsimp only [csep] at h1
      rwa [dif_pos hqQ] at h1
    have hεR : ε * R ^ 2 < Classical.choose (hsep_ex q hqQ) :=
      (lt_div_iff₀ (sq_pos_of_pos hR_pos)).mp hε_lt_q
    have hprod_pos : 0 < ∏ v ∈ s, (lam v z) ^ 2 :=
      Finset.prod_pos fun v hv => sq_pos_of_pos (hz_pos v hv)
    have hρ_le : ρ z ≤ ε * R ^ 2 * ∏ v ∈ s, (lam v z) ^ 2 := by
      dsimp only [ρ]
      rw [psi_eq_sq (le_trans zero_le_one (hb_hull z hz.1).1)]
      have hlam_eq : ∏ i ∈ s, psi (lam i z) = ∏ i ∈ s, (lam i z) ^ 2 :=
        Finset.prod_congr rfl fun i hi => psi_eq_sq (hz_pos i hi).le
      rw [hlam_eq, mul_assoc]
      have hbR : (b z) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (le_trans zero_le_one (hb_hull z hz.1).1) (hb_hull z hz.1).2 2
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbR hprod_pos.le) hε_pos.le
    calc
      ρ z ≤ ε * R ^ 2 * ∏ v ∈ s, (lam v z) ^ 2 := hρ_le
      _ < Classical.choose (hsep_ex q hqQ) * ∏ v ∈ s, (lam v z) ^ 2 :=
        mul_lt_mul_of_pos_right hεR hprod_pos
      _ ≤ dist y z := (Classical.choose_spec (hsep_ex q hqQ)).2 z hz y hy
  -- 9. ∀ z ∈ hull s \ D, ∀ q ∈ K.faces, s ⊆ q → ∀ i ∈ s, ρ z < f q i z
  · intro z hz q hq hsub i hi
    have hz_pos := (mem_hull_diff_D_iff hs hlam (inPlane hz.1)).mp hz
    have hpP : (q, i) ∈ Pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr hq, hsub⟩, hi⟩
    have hε_lt_p : ε < Classical.choose (htest_ex (q, i) hpP) / R ^ 2 := by
      have h1 : ε < ctest (q, i) := (min_le_right ε1 ε2).trans_lt (hε2_lt (q, i) hpP)
      dsimp only [ctest] at h1
      rwa [dif_pos hpP] at h1
    have hεR : ε * R ^ 2 < Classical.choose (htest_ex (q, i) hpP) :=
      (lt_div_iff₀ (sq_pos_of_pos hR_pos)).mp hε_lt_p
    have hprod_pos : 0 < ∏ v ∈ s, (lam v z) ^ 2 :=
      Finset.prod_pos fun v hv => sq_pos_of_pos (hz_pos v hv)
    have hρ_le : ρ z ≤ ε * R ^ 2 * ∏ v ∈ s, (lam v z) ^ 2 := by
      dsimp only [ρ]
      rw [psi_eq_sq (le_trans zero_le_one (hb_hull z hz.1).1)]
      have hlam_eq : ∏ v ∈ s, psi (lam v z) = ∏ v ∈ s, (lam v z) ^ 2 :=
        Finset.prod_congr rfl fun v hv => psi_eq_sq (hz_pos v hv).le
      rw [hlam_eq, mul_assoc]
      have hbR : (b z) ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (le_trans zero_le_one (hb_hull z hz.1).1) (hb_hull z hz.1).2 2
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbR hprod_pos.le) hε_pos.le
    calc
      ρ z ≤ ε * R ^ 2 * ∏ v ∈ s, (lam v z) ^ 2 := hρ_le
      _ < Classical.choose (htest_ex (q, i) hpP) * ∏ v ∈ s, (lam v z) ^ 2 :=
        mul_lt_mul_of_pos_right hεR hprod_pos
      _ ≤ f q i z := (Classical.choose_spec (htest_ex (q, i) hpP)).2 z hz

end OMA

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := OMA.solution_aux
