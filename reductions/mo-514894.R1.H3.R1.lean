import OMAReductions.R_mo_514894_R1

-- Credit: @djinyus
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/429826 (cone and interval proofs)
-- Source: https://mathoverflow.net/questions/514894
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-514894.R1.lean (@MonMothma1ABY)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-514894.lean (@qadmium)

/-
The geometric inputs are smooth embedding existence for positive-dimensional
sources with a locally flat embedding, reflection of paths
and reflection of nullhomotopies on connected simplex boundaries. The last
input imposes no pointwise boundary condition on a disk map.

The cone over the boundary surjects onto the simplex. Its parameter is
recovered from the minimum coordinate, and the only identifications occur
at the cone tip. Descending a nullhomotopy along this quotient gives an
extension with the prescribed values, even for non-Hausdorff targets.
-/

namespace OMA.R_mo_514894_R1_H3_R1

open OMA.S_mo_514894 Set Topology
open scoped Manifold ContDiff unitInterval

def H1 : Prop :=
    ∀ (m n : ℕ), 0 < m → m ≤ n → 0 < n → n ≤ 3 →
    ∀ (M N : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (V m) M] [IsManifold 𝓘(ℝ, V m) ∞ M]
      [ChartedSpace (V n) N] [IsManifold 𝓘(ℝ, V n) ∞ N]
      (b : M → Bary) (c : N → Bary),
      Triangulates m b → Triangulates n c →
    ∀ f : M → N, IsEmbedding f →
      (∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∃ e : U × V (n-m) → N, IsEmbedding e ∧ ∀ a : U, e (a,0) = f a) →
      ∃ g : M → N, IsEmbedding g ∧ ContMDiff 𝓘(ℝ, V m) 𝓘(ℝ, V n) ∞ g ∧
        ∀ x, Function.Injective (mfderiv 𝓘(ℝ, V m) 𝓘(ℝ, V n) g x)

def H2 : Prop :=
    ∀ (m n : ℕ), m ≤ n → 0 < n → n ≤ 3 →
    ∀ (M N : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (V m) M] [IsManifold 𝓘(ℝ, V m) ∞ M]
      [ChartedSpace (V n) N] [IsManifold 𝓘(ℝ, V n) ∞ N]
      (b : M → Bary) (c : N → Bary),
      Triangulates m b → Triangulates n c →
    let P : Rule M N := Smooth m n
    let T := Flat (n-m) b c false
    letI := RealizationTopology P
    letI := RealizationTopology T
    ∀ j : C(SpaceOf P, SpaceOf T),
    (∀ k f (h : P k f), ∃ h' : T k f, ∀ t, j (Cell P k f h t) = Cell T k f h' t) →
    ∀ x y, Joined (j x) (j y) → Joined x y

def H3 : Prop :=
    ∀ (m n : ℕ), m ≤ n → 0 < n → n ≤ 3 →
    ∀ (M N : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [ChartedSpace (V m) M] [IsManifold 𝓘(ℝ, V m) ∞ M]
      [ChartedSpace (V n) N] [IsManifold 𝓘(ℝ, V n) ∞ N]
      (b : M → Bary) (c : N → Bary),
      Triangulates m b → Triangulates n c →
    let P : Rule M N := Smooth m n
    let T := Flat (n-m) b c false
    letI := RealizationTopology P
    letI := RealizationTopology T
    ∀ j : C(SpaceOf P, SpaceOf T),
    (∀ k f (h : P k f), ∃ h' : T k f, ∀ t, j (Cell P k f h t) = Cell T k f h' t) →
    ∀ k : ℕ, 2 ≤ k →
    let Y : Set (D k) := fun t => ∃ i, t.val i = 0
    ∀ g : C(Y, SpaceOf P),
      (∃ z, ContinuousMap.Homotopic (j.comp g) (ContinuousMap.const Y z)) →
      ∃ x, ContinuousMap.Homotopic g (ContinuousMap.const Y x)

/-- A fixed parameter may be removed from an embedding into a product. -/
lemma remove_parameter {A B C : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : A → B) (t : C) (h : IsEmbedding fun a => (f a,t)) : IsEmbedding f :=
  IsEmbedding.of_comp (g := fun y => (y,t)) h.continuous.fst
    (continuous_id.prodMk continuous_const) h

/-- Restrict both the global graph and each local normal extension at t. -/
lemma slice {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {d k : ℕ} {b : M → Bary} {c : N → Bary} {f : D k → M → N}
    (h : Flat d b c false k f) (t : D k) :
    IsEmbedding (f t) ∧ ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ e : U × V d → N, IsEmbedding e ∧ ∀ a : U, e (a,0) = f t a := by
  constructor
  · exact remove_parameter _ t (h.1.comp (isEmbedding_prodMkLeft t))
  intro x
  obtain ⟨U,W,g,ho,hx,_,ht,hg,he,_⟩ := h.2 x t
  let s : W := ⟨t,ht⟩
  let e : U × V d → N := fun y => g y.1 y.2 t
  have ha : IsEmbedding (fun y : U × V d => (y.1,y.2,s)) :=
    IsEmbedding.id.prodMap (isEmbedding_prodMkLeft s)
  exact ⟨U,ho,hx,e,remove_parameter e s (he.comp ha),fun a => hg a a.property t ht⟩

/-- On a zero-dimensional source each point is open, so a constant
local extension works for every embedding. Compare the small-chart
argument in the parent reduction by @MonMothma1ABY. -/
lemma zero_vertex {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {n : ℕ} [ChartedSpace (V 0) M] [ChartedSpace (V n) N]
    {f : M → N} (h : IsEmbedding f) : Smooth 0 n 0 (fun _ => f) := by
  refine ⟨h.prodMap IsEmbedding.id, fun _ _ _ _ _ => ?_, fun x t => ?_⟩
  · exact Subsingleton.elim (α := V 0) _ _
  · let e := chartAt (V 0) x
    have hx : x ∈ e.source := mem_chart_source _ _
    refine ⟨e.source ×ˢ univ, fun _ => f x, e.open_source.prod isOpen_univ,
      ⟨hx, trivial⟩, contMDiff_const.contMDiffOn, ?_⟩
    intro y s hy
    exact congrArg f (e.injOn hx hy.1 (Subsingleton.elim _ _))

lemma smooth_vertex {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {m n : ℕ} [ChartedSpace (V m) M] [ChartedSpace (V n) N]
    {f : M → N} (h : IsEmbedding f) (hs : ContMDiff 𝓘(ℝ, V m) 𝓘(ℝ, V n) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, V m) 𝓘(ℝ, V n) f x)) :
    Smooth m n 0 (fun _ => f) := by
  refine ⟨h.prodMap IsEmbedding.id, fun _ => hi, fun _ _ => ?_⟩
  exact ⟨univ, fun z => f z.1, isOpen_univ, trivial, (hs.comp contMDiff_fst).contMDiffOn,
    fun _ _ _ => rfl⟩

lemma cone (k : ℕ) (hk : 0 < k) :
    let Y : Set (D k) := fun t => ∃ i, t.val i = 0
    ∃ (q : C(I × Y, D k)) (c : D k), IsQuotientMap q ∧
      (∀ y : Y, q (0,y) = y.val) ∧ (∀ y : Y, q (1,y) = c) ∧
      ∀ a b, q a = q b → a = b ∨ (a.1 = 1 ∧ b.1 = 1) := by
  intro Y
  let d := (k : ℝ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hc : IsClosed Y := by
    have e : Y = ⋃ i, {x : D k | x.val i = 0} := by ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; rfl
    rw [e]
    exact isClosed_iUnion_of_finite (fun i =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hc.isCompact
  let y₀ : Y := ⟨stdSimplex.vertex 0, ⟨⟨1,by omega⟩, by
    simp [Fin.ext_iff]⟩⟩
  let q : C(I × Y, D k) := {
    toFun := fun a => ⟨fun i => (1-a.1.val)*a.2.val.val i + a.1.val/d, by
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr a.1.property.2)
          (a.2.val.property.1 i)) (div_nonneg a.1.property.1 hd.le)
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, a.2.val.property.2,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
          Nat.cast_add, Nat.cast_one]
        change (1-a.1.val)*1 + d*(a.1.val/d) = 1
        rw [mul_div_cancel₀ _ hd.ne']
        ring⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      have ht : Continuous (fun a : I × Y => a.1.val) :=
        continuous_subtype_val.comp continuous_fst
      have hy : Continuous (fun a : I × Y => a.2.val.val i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub ht).mul hy).add (ht.div_const d) }
  have eq (a : I × Y) (i : Fin (k+1)) :
      (q a).val i = (1-a.1.val)*a.2.val.val i + a.1.val/d := rfl
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x.val
    let m := x.val i
    have hmin (j) : m ≤ x.val j := by
      unfold m
      rw [← hi]
      exact Finset.inf'_le _ (Finset.mem_univ _)
    have hsum : ∑ j : Fin (k+1), (x.val j - m) = 1 - d*m := by
      rw [Finset.sum_sub_distrib, x.property.2]
      simp [d]
    have hn (j) (_ : j ∈ Finset.univ) : 0 ≤ x.val j - m := sub_nonneg.mpr (hmin j)
    have hle : d*m ≤ 1 := sub_nonneg.mp (hsum ▸ Finset.sum_nonneg hn)
    let t : I := ⟨d*m, mul_nonneg hd.le (x.property.1 i), hle⟩
    have he : t.val/d = m := mul_div_cancel_left₀ m hd.ne'
    rcases hle.eq_or_lt with h | h
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (hsum.trans (by rw [h, sub_self]))
      refine ⟨(t,y₀), Subtype.ext (funext fun j => ?_)⟩
      rw [eq]
      change (1-t.val)*y₀.val.val j + t.val/d = x.val j
      rw [he, show t.val = 1 from h, sub_self, zero_mul, zero_add]
      exact (sub_eq_zero.mp (hzero j (Finset.mem_univ _))).symm
    · have hpos : 0 < 1-t.val := sub_pos.mpr h
      let y : D k := ⟨fun j => (x.val j - m)/(1-t.val), by
        refine ⟨fun j => div_nonneg (sub_nonneg.mpr (hmin j)) hpos.le, ?_⟩
        rw [← Finset.sum_div, hsum]
        exact div_self hpos.ne'⟩
      have hy : y ∈ Y := ⟨i, by change (m-m)/(1-t.val) = 0; simp⟩
      refine ⟨(t,⟨y,hy⟩), Subtype.ext (funext fun j => ?_)⟩
      rw [eq]
      change (1-t.val)*((x.val j - m)/(1-t.val)) + t.val/d = x.val j
      rw [mul_div_cancel₀ _ hpos.ne', he, sub_add_cancel]
  have recover (a b : I × Y) (h : q a = q b) : a.1.val ≤ b.1.val := by
    obtain ⟨i,hi⟩ := b.2.property
    have hh := congrArg (fun x : D k => x.val i) h
    rw [eq, eq, hi, mul_zero, zero_add] at hh
    apply (div_le_div_iff_of_pos_right hd).mp
    rw [← hh]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr a.1.property.2)
      (a.2.val.property.1 _))
  refine ⟨q, q (1,y₀), IsQuotientMap.of_surjective_continuous onto q.continuous, ?_, ?_, ?_⟩
  · intro y
    apply Subtype.ext
    funext j
    rw [eq]
    simp
  · intro y
    apply Subtype.ext
    funext j
    rw [eq, eq]
    simp
  · intro a b h
    have he := le_antisymm (recover a b h) (recover b a h.symm)
    have hab : a.1 = b.1 := Subtype.ext he
    by_cases htip : b.1.val = 1
    · exact Or.inr ⟨hab.trans (Subtype.ext htip), Subtype.ext htip⟩
    refine Or.inl (Prod.ext hab (Subtype.ext (Subtype.ext (funext fun i => ?_))))
    have hh := congrArg (fun x : D k => x.val i) h
    rw [eq, eq, he] at hh
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm htip)) (add_right_cancel hh)

lemma fill {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {k : ℕ} (hk : 0 < k) (j : C(X,Z)) :
    let Y : Set (D k) := fun t => ∃ i, t.val i = 0
    ∀ (g : C(Y, X)) (F : C(D k,Z)),
    (∀ x : Y, j (g x) = F x.val) →
    ((∃ z, ContinuousMap.Homotopic (j.comp g) (ContinuousMap.const Y z)) →
      ∃ x, ContinuousMap.Homotopic g (ContinuousMap.const Y x)) →
    ∃ G : C(D k, X), ∀ x : Y, G x.val = g x := by
  intro Y g F he reflect
  obtain ⟨q,c,hq,h₀,h₁,hf⟩ := cone k hk
  have ht : ContinuousMap.Homotopic (j.comp g) (ContinuousMap.const Y (F c)) := by
    refine ⟨{ toFun := fun a => F (q a)
              continuous_toFun := F.continuous.comp q.continuous
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro y
      rw [h₀]
      exact (he y).symm
    · intro y
      rw [h₁]
      rfl
  obtain ⟨x, ⟨H⟩⟩ := reflect ⟨F c, ht⟩
  let h : C(I × Y,X) := H.toContinuousMap
  have compat : Function.FactorsThrough h q := by
    rintro ⟨s,a⟩ ⟨t,b⟩ hab
    rcases hf _ _ hab with heq | ⟨hs,ht'⟩
    · rw [heq]
    · change s = 1 at hs
      change t = 1 at ht'
      subst s t
      exact (H.apply_one a).trans (H.apply_one b).symm
  refine ⟨hq.lift h compat, fun y => ?_⟩
  have hh := DFunLike.congr_fun (hq.lift_comp h compat) (0,y)
  rw [ContinuousMap.comp_apply, h₀] at hh
  exact hh.trans (H.apply_zero y)

lemma interval_fill {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (j : C(X,Z)) (h : ∀ x y, Joined (j x) (j y) → Joined x y) :
    let Y : Set (D 1) := fun t => ∃ i, t.val i = 0
    ∀ (g : C(Y, X)) (F : C(D 1,Z)), (∀ x : Y, j (g x) = F x.val) →
    ∃ G : C(D 1, X), ∀ x : Y, G x.val = g x := by
  intro Y g F he
  let e : D 1 ≃ₜ I := stdSimplexHomeomorphUnitInterval
  let a : Y := ⟨stdSimplex.vertex 0, ⟨1,by simp⟩⟩
  let b : Y := ⟨stdSimplex.vertex 1, ⟨0,by simp⟩⟩
  have ha : e a.val = 0 := rfl
  have hb : e b.val = 1 := rfl
  obtain ⟨p⟩ := h (g a) (g b) (by
    rw [he, he]
    exact (PathConnectedSpace.joined a.val b.val).map F.continuous)
  refine ⟨⟨fun x => p (e x), p.continuous.comp e.continuous⟩, ?_⟩
  intro x
  change p (e x.val) = g x
  obtain ⟨i,hi⟩ := x.property
  have hsum : x.val.val 0 + x.val.val 1 = 1 := by
    exact (Fin.sum_univ_two x.val).symm.trans x.val.property.2
  fin_cases i
  · have hx : x = b := by
      apply Subtype.ext
      apply e.injective
      rw [hb]
      apply Subtype.ext
      change x.val.val 1 = 1
      change x.val.val 0 = 0 at hi
      linarith
    rw [hx, hb, p.target]
  · have hx : x = a := by
      apply Subtype.ext
      apply e.injective
      rw [ha]
      exact Subtype.ext hi
    rw [hx, ha, p.source]

theorem main : H1 → H2 → H3 → OMA.R_mo_514894_R1.H3 := by
  intro h₁ h₂ h₃
  unfold OMA.R_mo_514894_R1.H3
  intro m n hmn hn hn3 M N _ _ _ _ _ _ _ _ _ _ b c hb hc P T j hj k
  let _ := RealizationTopology P
  let _ := RealizationTopology T
  match k with
  | 0 =>
    intro Y g F _
    have hex : ∃ k f, T k f := by
      obtain ⟨⟨l, ⟨f,hf⟩, _⟩, _⟩ := Quot.exists_rep (F (stdSimplex.vertex 0))
      exact ⟨l,f,hf⟩
    have hvertex : ∃ f, P 0 f := by
      obtain ⟨l,u,hu⟩ := hex
      let t : D l := stdSimplex.vertex 0
      obtain ⟨hgraph, hlocal⟩ := slice hu t
      by_cases hm : m = 0
      · subst m
        exact ⟨_, zero_vertex (n := n) hgraph⟩
      obtain ⟨g,hg,hgs,hgi⟩ := h₁ m n (by omega) hmn hn hn3 M N b c hb hc (u t) hgraph hlocal
      exact ⟨_, smooth_vertex hg hgs hgi⟩
    obtain ⟨f,hf⟩ := hvertex
    refine ⟨ContinuousMap.const _ (Cell P 0 f hf (stdSimplex.vertex 0)), ?_⟩
    intro x
    obtain ⟨i, hi⟩ := x.property
    have hsum : x.val.val i = 1 := by
      rw [show i = 0 by omega]
      exact (Fin.sum_univ_one x.val).symm.trans x.val.property.2
    exact False.elim (zero_ne_one (hi.symm.trans hsum))
  | 1 => exact interval_fill j (h₂ m n hmn hn hn3 M N b c hb hc j hj)
  | k+2 =>
    intro Y g F he
    exact fill (by omega : 0 < k+2) j g F he
      (h₃ m n hmn hn hn3 M N b c hb hc j hj (k+2) (by omega) g)

end OMA.R_mo_514894_R1_H3_R1
