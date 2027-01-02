import OMAStatements.S_mo_307165_c2

/- 沿用并修改 open-math-agents 的 proofs/mo-307165.lean（Apache-2.0）
中的欧氏实现、超单纯形与正多边形乘积证明。新增一般标记图的证明、
对称双标记、有符号坐标族和半立方体的构造，以及排除旧族后的逐维计数。
原证明见 https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-307165.lean -/
open Set
open scoped BigOperators

namespace Poly307165

open OMA.S_mo_307165_c2

noncomputable section

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]

private def Preserves (S : Set E) (g : E ≃ₗᵢ[ℝ] E) : Prop :=
  g '' S = S

private theorem preserves_trans {S : Set E} {g k : E ≃ₗᵢ[ℝ] E}
    (hg : Preserves S g) (hk : Preserves S k) : Preserves S (g.trans k) := by
  change (fun x => k (g x)) '' S = S
  calc
    _ = k '' (g '' S) := (image_image k g S).symm
    _ = S := by rw [show g '' S = S from hg, show k '' S = S from hk]

private theorem preserves_symm {S : Set E} {g : E ≃ₗᵢ[ℝ] E}
    (hg : Preserves S g) : Preserves S g.symm := by
  change g.symm '' S = S
  calc
    g.symm '' S = g.symm '' (g '' S) := congrArg (g.symm '' ·) hg.symm
    _ = S := by rw [image_image]; simp

private structure MaxPair (S : Set E) (x y : E) : Prop where
  ne : x ≠ y
  left_mem : x ∈ S
  right_mem : y ∈ S
  max : ∃ (l : E →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ z ∈ S, l z ≤ c) ∧ l x = c ∧ l y = c ∧
    (∀ z ∈ S, l z = c → z = x ∨ z = y)

private theorem MaxPair.pull {S : Set E} {T : Set D} {x y : E}
    (e : E →ₗ[ℝ] D) (he : Function.Injective e) (hm : MapsTo e S T)
    (hx : x ∈ S) (hy : y ∈ S) (h : MaxPair T (e x) (e y)) :
    MaxPair S x y := by
  refine ⟨fun hxy => h.ne (congrArg e hxy), hx, hy, ?_⟩
  obtain ⟨l, c, hb, h₁, h₂, huniq⟩ := h.max
  exact ⟨l.comp e, c, fun z hz => hb _ (hm hz), h₁, h₂,
    fun z hz hzc => (huniq _ (hm hz) hzc).imp (fun h => he h) (fun h => he h)⟩

private theorem vertices_eq_of_norm {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (hr : ∀ x ∈ V, ‖x‖ = r) : vertices V = (V : Set _) := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  have hball : polytope V ⊆ Metric.closedBall 0 r :=
    convexHull_min (fun z hz => by simp [hr z hz]) (convex_closedBall _ _)
  have hxball : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    simp [hr x hx]
  by_cases h : r = 0
  · change x ∈ (polytope V).extremePoints ℝ
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ hx, fun u hu _ _ _ => ?_⟩
    have hu' := hball hu
    rw [h, Metric.closedBall_zero, Set.mem_singleton_iff] at hu'
    have hx' := hxball
    rw [h, Metric.closedBall_zero, Set.mem_singleton_iff] at hx'
    exact hu'.trans hx'.symm
  have hxint : x ∉ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [interior_closedBall _ h]
    simp [hr x hx]
  have hex : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r).extremePoints ℝ :=
    (strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin d)) r).sdiff_interior_subset_extremePoints
      ⟨hxball, hxint⟩
  change x ∈ (polytope V).extremePoints ℝ
  rw [mem_extremePoints_iff_left] at hex ⊢
  exact ⟨subset_convexHull ℝ _ hx, fun u hu v hv hs =>
    hex.2 u (hball hu) v (hball hv) hs⟩

private theorem edge_max {d : ℕ} {V : Finset (EuclideanSpace ℝ (Fin d))}
    {x y : EuclideanSpace ℝ (Fin d)} (hv : vertices V = (V : Set _))
    (h : IsEdge V x y) : MaxPair (V : Set _) x y := by
  obtain ⟨hne, hx, hy, l, c, hb, he⟩ := h
  have left : x ∈ {z ∈ polytope V | l z = c} := by
    rw [he]
    exact left_mem_segment ℝ x y
  have right : y ∈ {z ∈ polytope V | l z = c} := by
    rw [he]
    exact right_mem_segment ℝ x y
  refine ⟨hne, hv ▸ hx, hv ▸ hy, l, c, ?_, left.2, right.2, ?_⟩
  · exact fun z hz => hb z (subset_convexHull ℝ _ hz)
  · intro z hz hzc
    have hs : z ∈ segment ℝ x y :=
      he ▸ (show z ∈ {w ∈ polytope V | l w = c} from
        ⟨subset_convexHull ℝ _ hz, hzc⟩)
    have hz' : z ∈ vertices V := hv.symm ▸ hz
    exact (mem_extremePoints_iff_forall_segment.mp hz').2 x left.1 y right.1 hs |>.imp Eq.symm Eq.symm

private theorem affine_top_of_direction {S : Set E} (hne : S.Nonempty)
    (h : (affineSpan ℝ S).direction = ⊤) : affineSpan ℝ S = ⊤ := by
  obtain ⟨p, hp⟩ := hne
  refine top_unique fun x _ => ?_
  have hp' := (subset_affineSpan ℝ S) hp
  have hx : x -ᵥ p ∈ (affineSpan ℝ S).direction := by rw [h]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hx hp'

private theorem difference_mem {S : Set E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ (affineSpan ℝ S).direction :=
  AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hy)

private def realize {d : ℕ} {A : Type*} [Fintype A]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (f : A → E)
    (hf : Function.Injective f) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Finset.univ.map (⟨e ∘ f, e.injective.comp hf⟩ : A ↪ _)

private theorem realize_spec {d : ℕ} {A : Type*} [Fintype A]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (f : A → E) (hf : Function.Injective f)
    (hr : ∃ r : ℝ, ∀ a, ‖f a‖ = r)
    (hs : affineSpan ℝ (range f) = ⊤)
    (ht : ∀ x ∈ range f, ∀ y ∈ range f, ∃ g, Preserves (range f) g ∧ g x = y)
    (he : ∀ x y u v, MaxPair (range f) x y → MaxPair (range f) u v →
      ∃ g, Preserves (range f) g ∧ g x = u ∧ g y = v) :
    let V := realize e f hf
    IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
      (vertices V).ncard = Fintype.card A := by
  classical
  let V := realize e f hf
  have hV : (V : Set _) = range (e ∘ f) := by simp [V, realize, Function.comp_def]
  have hV' : (V : Set _) = e '' range f := hV.trans (range_comp e f)
  obtain ⟨r, hr⟩ := hr
  have hv : vertices V = (V : Set _) := by
    apply vertices_eq_of_norm V r
    intro x hx
    change x ∈ (V : Set _) at hx
    rw [hV] at hx
    obtain ⟨a, rfl⟩ := hx
    simpa using hr a
  have pull_mem (x) (hx : x ∈ vertices V) : e.symm x ∈ range f := by
    rw [hv, hV'] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz
  have lift_g (g : E ≃ₗᵢ[ℝ] E) (hg : Preserves (range f) g) :
      ((e.symm.trans g).trans e).toIsometryEquiv '' polytope V = polytope V := by
    let k := (e.symm.trans g).trans e
    change k '' convexHull ℝ (V : Set _) = convexHull ℝ (V : Set _)
    rw [show k '' convexHull ℝ (V : Set _) = convexHull ℝ (k '' (V : Set _))
      from k.toLinearEquiv.toLinearMap.image_convexHull _]
    congr 1
    rw [hV', image_image]
    have eq : (k ∘ e) = e ∘ g := by funext x; simp [k]
    change (k ∘ e) '' range f = e '' range f
    rw [eq]
    have him : (e ∘ g) '' range f = e '' (g '' range f) := (image_image e g _).symm
    rw [him, show g '' range f = range f from hg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsFullDim
    rw [hV']
    rw [← show AffineSubspace.map e.toLinearEquiv.toLinearMap.toAffineMap
        (affineSpan ℝ (range f)) = affineSpan ℝ (e '' range f)
        from AffineSubspace.map_span _ _]
    rw [hs]
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm x, trivial, e.apply_symm_apply x⟩⟩
  · intro x hx y hy
    obtain ⟨g, hg, hxy⟩ := ht _ (pull_mem x hx) _ (pull_mem y hy)
    refine ⟨_, lift_g g hg, ?_⟩
    change e (g (e.symm x)) = y
    simp [hxy]
  · intro x y u v hxy huv
    have pull (a b) (h : IsEdge V a b) : MaxPair (range f) (e.symm a) (e.symm b) := by
      apply MaxPair.pull (T := (V : Set _)) e.toLinearEquiv.toLinearMap e.injective
        (fun z hz => by rw [hV']; exact mem_image_of_mem e hz)
        (pull_mem a h.2.1) (pull_mem b h.2.2.1)
      simpa using edge_max hv h
    obtain ⟨g, hg, hxu, hyv⟩ := he _ _ _ _ (pull x y hxy) (pull u v huv)
    refine ⟨_, lift_g g hg, ?_⟩
    change ({e (g (e.symm x)), e (g (e.symm y))} : Set _) = {u, v}
    simp [hxu, hyv]
  · rw [hv, hV, ncard_range_of_injective (e.injective.comp hf), Nat.card_eq_fintype_card]

section Hypersimplex

private abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def sumCoord (n : ℕ) : EE n →ₗ[ℝ] ℝ :=
  ∑ i, PiLp.projₗ 2 (fun _ : Fin n => ℝ) i

@[simp] private theorem sumCoord_apply {n : ℕ} (x : EE n) :
    sumCoord n x = ∑ i, x i := by simp [sumCoord]

private abbrev HS (n : ℕ) := (sumCoord n).ker

private abbrev HSIndex (n k : ℕ) :=
  ↥((Finset.univ : Finset (Fin n)).powersetCard k)

private theorem idx_card {n k : ℕ} (s : HSIndex n k) : s.val.card = k :=
  (Finset.mem_powersetCard.mp s.property).2

private def hsIndex {n k : ℕ} (s : Finset (Fin n)) (h : s.card = k) : HSIndex n k :=
  ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩

private def hsPoint {n k : ℕ} (s : HSIndex n k) : HS n := by
  refine ⟨WithLp.toLp 2 (fun i => (if i ∈ s.val then 1 else 0) - (k : ℝ) / n), ?_⟩
  rw [LinearMap.mem_ker, sumCoord_apply]
  change (∑ i : Fin n, ((if i ∈ s.val then (1 : ℝ) else 0) - (k : ℝ) / n)) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem]
  simp [idx_card]
  by_cases hn : n = 0
  · subst n
    have h := (Finset.card_le_univ s.val).trans (by simp : Fintype.card (Fin 0) ≤ 0)
    rw [idx_card] at h
    have hk : k = 0 := by omega
    simp [hk]
  · field_simp
    ring

@[simp] private theorem hsPoint_apply {n k : ℕ} (s : HSIndex n k) (i : Fin n) :
    (hsPoint s).val i = (if i ∈ s.val then 1 else 0) - (k : ℝ) / n := rfl

private theorem hsPoint_injective {n k : ℕ} : Function.Injective (hsPoint : HSIndex n k → HS n) := by
  intro s t h
  apply Subtype.ext
  ext i
  have he := congrArg (fun z : HS n => z.val i) h
  simp only [hsPoint_apply] at he
  by_cases p : i ∈ s.val <;> by_cases q : i ∈ t.val <;> simp_all
  linarith

private def hsPermAmbient {n : ℕ} (e : Equiv.Perm (Fin n)) : EE n ≃ₗᵢ[ℝ] EE n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

@[simp] private theorem hsPermAmbient_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : EE n) (i : Fin n) :
    hsPermAmbient e x i = x (e.symm i) := rfl

private theorem hsSum_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (x : EE n) :
    sumCoord n (hsPermAmbient e x) = sumCoord n x := by
  simp only [sumCoord_apply, hsPermAmbient_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

private def hsPerm {n : ℕ} (e : Equiv.Perm (Fin n)) : HS n ≃ₗᵢ[ℝ] HS n where
  toLinearEquiv :=
    { toFun := fun x => ⟨hsPermAmbient e x.val, by
        rw [LinearMap.mem_ker, hsSum_perm]
        exact x.property⟩
      invFun := fun x => ⟨hsPermAmbient e.symm x.val, by
        rw [LinearMap.mem_ker, hsSum_perm]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (PiLp.ext (fun i => by simp))
      right_inv := fun x => Subtype.ext (PiLp.ext (fun i => by simp))
      map_add' := fun x y => Subtype.ext (map_add (hsPermAmbient e) _ _)
      map_smul' := fun c x => Subtype.ext (map_smul (hsPermAmbient e) _ _) }
  norm_map' := fun x => (hsPermAmbient e).norm_map x.val

@[simp] private theorem hsPerm_apply {n : ℕ} (e : Equiv.Perm (Fin n)) (x : HS n) (i : Fin n) :
    (hsPerm e x).val i = x.val (e.symm i) := rfl

private def hsIndexPerm {n k : ℕ} (e : Equiv.Perm (Fin n)) (s : HSIndex n k) : HSIndex n k :=
  hsIndex (s.val.map e.toEmbedding) (by rw [Finset.card_map, idx_card])

private theorem hsPerm_point {n k : ℕ} (e : Equiv.Perm (Fin n)) (s : HSIndex n k) :
    hsPerm e (hsPoint s) = hsPoint (hsIndexPerm e s) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp [hsIndexPerm, hsIndex]

private theorem hsPreserves {n k : ℕ} (e : Equiv.Perm (Fin n)) :
    Preserves (range (hsPoint : HSIndex n k → HS n)) (hsPerm e) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨hsIndexPerm e s, (hsPerm_point e s).symm⟩
  · rintro _ ⟨s, rfl⟩
    refine ⟨hsPoint (hsIndexPerm e.symm s), mem_range_self _, ?_⟩
    rw [hsPerm_point]
    congr 1
    apply Subtype.ext
    exact by simp [hsIndexPerm, hsIndex, Finset.map_map]

private def membershipPair {n : ℕ} (s t : Finset (Fin n)) (i : Fin n) : Bool × Bool :=
  (decide (i ∈ s), decide (i ∈ t))

private theorem perm_of_fibers {A B : Type*} [Fintype A] [DecidableEq B]
    (f g : A → B) (h : ∀ b, Fintype.card {a // f a = b} = Fintype.card {a // g a = b}) :
    ∃ e : Equiv.Perm A, ∀ a, f a = g (e a) := by
  classical
  let q (b : B) := Fintype.equivOfCardEq (h b)
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv g))
  refine ⟨e, fun a => ?_⟩
  exact (q (f a) ⟨a, rfl⟩).property.symm

private theorem matching_perm {n : ℕ} (s t u v : Finset (Fin n))
    (hsu : s.card = u.card) (htv : t.card = v.card)
    (hiv : (s ∩ t).card = (u ∩ v).card) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, i ∈ s ↔ e i ∈ u) ∧ (∀ i, i ∈ t ↔ e i ∈ v) := by
  have hfib : ∀ b, Fintype.card {i // membershipPair s t i = b} =
      Fintype.card {i // membershipPair u v i = b} := by
    intro b
    rw [Fintype.card_subtype, Fintype.card_subtype]
    obtain ⟨a, b⟩ := b
    have f₁ : (s \ t).card = (u \ v).card := by
      have hs := Finset.card_inter_add_card_sdiff s t
      have hu := Finset.card_inter_add_card_sdiff u v
      omega
    have f₂ : (t \ s).card = (v \ u).card := by
      have hs := Finset.card_inter_add_card_sdiff t s
      have hu := Finset.card_inter_add_card_sdiff v u
      rw [Finset.inter_comm t s] at hs
      rw [Finset.inter_comm v u] at hu
      omega
    have f₃ : (s ∪ t).card = (u ∪ v).card := by
      have hs := Finset.card_union_add_card_inter s t
      have hu := Finset.card_union_add_card_inter u v
      omega
    cases a <;> cases b
    · have hcomp (a b : Finset (Fin n)) :
          Finset.univ.filter (fun i => membershipPair a b i = (false, false)) = (a ∪ b)ᶜ := by
        ext i
        simp [membershipPair]
      rw [hcomp, hcomp, Finset.card_compl, Finset.card_compl, f₃]
    · convert f₂ using 1 <;> congr 1 <;> ext i <;> simp [membershipPair, and_comm]
    · convert f₁ using 1 <;> congr 1 <;> ext i <;> simp [membershipPair]
    · convert hiv using 1 <;> congr 1 <;> ext i <;> simp [membershipPair]
  obtain ⟨e, he⟩ := perm_of_fibers (membershipPair s t) (membershipPair u v) hfib
  use e
  constructor
  · intro i
    exact decide_eq_decide.mp (congrArg Prod.fst (he i))
  · intro i
    exact decide_eq_decide.mp (congrArg Prod.snd (he i))

private theorem hs_pair_move {n k : ℕ} (s t u v : HSIndex n k)
    (h : (s.val ∩ t.val).card = (u.val ∩ v.val).card) :
    ∃ g, Preserves (range (hsPoint : HSIndex n k → HS n)) g ∧
      g (hsPoint s) = hsPoint u ∧ g (hsPoint t) = hsPoint v := by
  obtain ⟨e, h₁, h₂⟩ := matching_perm s.val t.val u.val v.val
    ((idx_card s).trans (idx_card u).symm) ((idx_card t).trans (idx_card v).symm) h
  have go (a b : HSIndex n k) (he : ∀ i, i ∈ a.val ↔ e i ∈ b.val) :
      hsPerm e (hsPoint a) = hsPoint b := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simp [he (e.symm i)]
  exact ⟨hsPerm e, hsPreserves e, go s u h₁, go t v h₂⟩

private theorem hs_vertex_move {n k : ℕ} (s t : HSIndex n k) :
    ∃ g, Preserves (range (hsPoint : HSIndex n k → HS n)) g ∧ g (hsPoint s) = hsPoint t := by
  obtain ⟨g, hg, h, _⟩ := hs_pair_move s s t t (by simp [idx_card])
  exact ⟨g, hg, h⟩

private theorem hs_edge_inter {n k : ℕ} (s t : HSIndex n k)
    (h : MaxPair (range (hsPoint : HSIndex n k → HS n)) (hsPoint s) (hsPoint t)) :
    (s.val ∩ t.val).card = k - 1 := by
  classical
  have hdiff (a b : HSIndex n k) (hn : a ≠ b) : (a.val \ b.val).Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro hsub
    exact hn (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by simp [idx_card])))
  have hst : s ≠ t := fun e => h.ne (congrArg hsPoint e)
  obtain ⟨i, hi⟩ := hdiff s t hst
  obtain ⟨j, hj⟩ := hdiff t s hst.symm
  obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hjt, hjs⟩ := Finset.mem_sdiff.mp hj
  have hij : i ≠ j := fun he => hjs (he ▸ his)
  let s' := hsIndex (k := k) (insert j (s.val.erase i))
    (by rw [Finset.card_insert_of_notMem (by simp [hjs]), Finset.card_erase_of_mem his, idx_card]
        have hh := Finset.card_pos.mpr ⟨i, his⟩
        rw [idx_card] at hh
        omega)
  let t' := hsIndex (k := k) (insert i (t.val.erase j))
    (by rw [Finset.card_insert_of_notMem (by simp [hit]), Finset.card_erase_of_mem hjt, idx_card]
        have hh := Finset.card_pos.mpr ⟨j, hjt⟩
        rw [idx_card] at hh
        omega)
  have eq : hsPoint s' + hsPoint t' = hsPoint s + hsPoint t := by
    apply Subtype.ext
    apply PiLp.ext
    intro z
    change (hsPoint s').val z + (hsPoint t').val z = (hsPoint s).val z + (hsPoint t).val z
    by_cases hi' : z = i
    · subst z
      simp [s', t', hsIndex, his, hit, hij]
      ring
    by_cases hj' : z = j
    · subst z
      simp [s', t', hsIndex, hjs, hjt, hi']
      ring
    · simp [s', t', hsIndex, hi', hj']
  obtain ⟨l, c, hle, hs, ht, hu⟩ := h.max
  have hs' := hle _ (mem_range_self s')
  have ht' := hle _ (mem_range_self t')
  have hsum := congrArg l eq
  simp only [map_add, hs, ht] at hsum
  have hst' := hu _ (mem_range_self s') (by linarith)
  have hh : s' = t := by
    rcases hst' with hleft | hright
    · have hval := congrArg (fun a : HSIndex n k => j ∈ a.val) (hsPoint_injective hleft)
      simp [s', hsIndex, hjs] at hval
    · exact hsPoint_injective hright
  have eqInter : s.val ∩ t.val = s.val.erase i := by
    rw [← hh]
    ext x
    simp only [s', hsIndex, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    aesop
  rw [eqInter, Finset.card_erase_of_mem his, idx_card]

private def hsAxis {n : ℕ} (i j : Fin n) : HS n :=
  ⟨EuclideanSpace.single i 1 - EuclideanSpace.single j 1, by
    simp [PiLp.single_apply, Finset.sum_sub_distrib]⟩

private theorem hsAxis_apply {n : ℕ} (i j a : Fin n) :
    (hsAxis i j).val a = (if a = i then 1 else 0) - (if a = j then 1 else 0) := by
  simp [hsAxis]

private theorem hs_span {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkn : k < n) :
    affineSpan ℝ (range (hsPoint : HSIndex n k → HS n)) = ⊤ := by
  classical
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show k ≤ Finset.univ.card by simpa using hkn.le)
  let W := (affineSpan ℝ (range (hsPoint : HSIndex n k → HS n))).direction
  apply affine_top_of_direction ⟨hsPoint (hsIndex s hs), mem_range_self _⟩
  have haxis (i j : Fin n) : hsAxis i j ∈ W := by
    by_cases hij : i = j
    · subst j
      have hzero : hsAxis i i = 0 := Subtype.ext (sub_self _)
      rw [hzero]
      exact W.zero_mem
    let p : Finset (Fin n) := {i, j}
    have hp : p.card = 2 := by simp [p, hij]
    obtain ⟨s₀, hsub, hcard⟩ := Finset.exists_subset_card_eq (s := pᶜ)
      (show k - 1 ≤ pᶜ.card by rw [Finset.card_compl, hp, Fintype.card_fin]; omega)
    have hi : i ∉ s₀ := fun h => by simpa [p] using hsub h
    have hj : j ∉ s₀ := fun h => by simpa [p] using hsub h
    let a := hsIndex (k := k) (insert i s₀) (by rw [Finset.card_insert_of_notMem hi, hcard]; omega)
    let b := hsIndex (k := k) (insert j s₀) (by rw [Finset.card_insert_of_notMem hj, hcard]; omega)
    have hd : hsPoint a - hsPoint b ∈ W := difference_mem (mem_range_self a) (mem_range_self b)
    convert hd using 1
    apply Subtype.ext
    apply PiLp.ext
    intro z
    change (hsAxis i j).val z = (hsPoint a).val z - (hsPoint b).val z
    rw [hsAxis_apply, hsPoint_apply, hsPoint_apply]
    by_cases h₁ : z = i
    · subst z
      simp [a, b, hsIndex, hi, hij]
    by_cases h₂ : z = j
    · subst z
      simp [a, b, hsIndex, hj, h₁]
      ring
    · simp [a, b, hsIndex, h₁, h₂]
  let j : Fin n := ⟨0, hn⟩
  refine top_unique (fun x _ => ?_)
  have hx : ∑ i, x.val i = 0 := by
    have hz : sumCoord n x.val = 0 := x.property
    simpa only [sumCoord_apply] using hz
  have eq : (∑ i, x.val i • hsAxis i j) = x := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    let l := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a).comp (sumCoord n).ker.subtype
    change l (∑ i, x.val i • hsAxis i j) = x.val a
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ i, x.val i * (hsAxis i j).val a) = x.val a
    simp only [hsAxis_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
    simp [mul_ite]
  rw [← eq]
  exact Submodule.sum_mem W (fun i _ => W.smul_mem _ (haxis i j))

private theorem hs_finrank (d : ℕ) : Module.finrank ℝ (HS (d + 1)) = d := by
  have hsurj : Function.Surjective (sumCoord (d + 1)) := by
    intro r
    refine ⟨EuclideanSpace.single (0 : Fin (d + 1)) r, ?_⟩
    simp
  have hr := (sumCoord (d + 1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  have hdim : Module.finrank ℝ (EE (d + 1)) = d + 1 := by simp
  rw [Module.finrank_self, hdim] at hr
  exact Nat.add_left_cancel (hr.trans (Nat.add_comm d 1))

private def hsIso (d : ℕ) : HS (d + 1) ≃ₗᵢ[ℝ] EE d :=
  ((stdOrthonormalBasis ℝ (HS (d + 1))).reindex
    (finCongr (hs_finrank d))).repr

private theorem choose_step (n k : ℕ) (h : 2 * k + 1 < n) :
    n.choose k < n.choose (k + 1) := by
  have hp := Nat.choose_pos (n := n) (k := k) (by omega)
  have hl : k + 1 < n - k := by omega
  have eq := Nat.choose_succ_right_eq n k
  by_contra! hn
  have hmul := Nat.mul_le_mul_right (k + 1) hn
  rw [eq] at hmul
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hl hp)

private theorem singleReal (d k : ℕ) (hpos : 0 < k) (hle : 2*k ≤ d+1) :
    Realized d ((d + 1).choose k) := by
    have hk : k < d + 1 := by omega
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (d + 1))))
      (show k ≤ Finset.univ.card by simpa using hk.le)
    let a₀ := hsIndex (k := k) s hs
    have hr : ∃ r : ℝ, ∀ a : HSIndex (d+1) (k), ‖hsPoint a‖ = r := by
      refine ⟨‖hsPoint a₀‖, fun a => ?_⟩
      obtain ⟨g, _, hg⟩ := hs_vertex_move a a₀
      rw [← hg, g.norm_map]
    have h := realize_spec (hsIso d) (hsPoint (k := k)) hsPoint_injective hr
      (hs_span (by omega) (by omega) hk)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact hs_vertex_move a b)
      (by rintro x y u v hxy huv
          obtain ⟨a, rfl⟩ := hxy.left_mem
          obtain ⟨b, rfl⟩ := hxy.right_mem
          obtain ⟨c, rfl⟩ := huv.left_mem
          obtain ⟨d, rfl⟩ := huv.right_mem
          exact hs_pair_move a b c d ((hs_edge_inter a b hxy).trans (hs_edge_inter c d huv).symm))
    refine ⟨realize (hsIso d) (hsPoint (k := k)) hsPoint_injective, ?_⟩
    simpa [ HSIndex, Finset.card_powersetCard] using h

end Hypersimplex

section Polygon

open Complex

private def arc (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem arc_add (s t : ℝ) : arc (s + t) = arc s * arc t := by
  simp [arc, add_mul, Complex.exp_add]

private theorem linear_arc (l : ℂ →ₗ[ℝ] ℝ) (h t : ℝ) :
    l (arc t) = Real.cos (t - h) * l (arc h) + Real.sin (t - h) * l (arc h * I) := by
  have ht : arc t = arc h * arc (t - h) := by rw [← arc_add]; congr 1; ring
  have ha : arc (t - h) = (Real.cos (t - h) : ℂ) + (Real.sin (t - h) : ℂ) * I := by
    apply Complex.ext
    · rw [arc, Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · rw [arc, Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hp : arc t = Real.cos (t - h) • arc h + Real.sin (t - h) • (arc h * I) := by
    rw [ht, ha]
    change _ = (Real.cos (t - h) : ℂ) * arc h + (Real.sin (t - h) : ℂ) * (arc h * I)
    ring
  rw [hp, map_add, map_smul, map_smul]
  rfl

variable {n : ℕ} [NeZero n]

private def root (a : ZMod n) : ℂ := (ZMod.toCircle a : ℂ)

private theorem root_injective : Function.Injective (root : ZMod n → ℂ) :=
  Subtype.coe_injective.comp ZMod.injective_toCircle

@[simp] private theorem root_zero : root (0 : ZMod n) = 1 := by simp [root]

private theorem root_add (a b : ZMod n) : root (a + b) = root a * root b := by
  simp [root, AddChar.map_add_eq_mul]

private theorem root_norm (a : ZMod n) : ‖root a‖ = 1 := Circle.norm_coe _

private theorem root_arc (a : ZMod n) :
    root a = arc (2 * Real.pi * (a.val / (n : ℝ))) := by
  rw [root, ZMod.toCircle_apply, arc]
  congr 1
  push_cast
  ring

private def rot (a : ZMod n) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun z => root a * z
      invFun := fun z => root (-a) * z
      left_inv := fun z => by dsimp; rw [← mul_assoc, ← root_add, neg_add_cancel, root_zero, one_mul]
      right_inv := fun z => by dsimp; rw [← mul_assoc, ← root_add, add_neg_cancel, root_zero, one_mul]
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c x => by change root a * ((c : ℂ) * x) = (c : ℂ) * (root a * x); ring }
  norm_map' := fun z => by change ‖root a * z‖ = ‖z‖; rw [norm_mul, root_norm, one_mul]

private theorem rot_root (a b : ZMod n) : rot a (root b) = root (a + b) :=
  (root_add a b).symm

private theorem rot_preserves (a : ZMod n) : Preserves (range (root : ZMod n → ℂ)) (rot a) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨a + b, (rot_root a b).symm⟩
  · rintro _ ⟨b, rfl⟩
    refine ⟨root (b - a), mem_range_self _, ?_⟩
    rw [rot_root, add_comm, sub_add_cancel]

private theorem polygon_quarters (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) :
    root ((q : ℕ) : ZMod (4 * q)) = I ∧
    root ((2 * q : ℕ) : ZMod (4 * q)) = -1 ∧
    root ((3 * q : ℕ) : ZMod (4 * q)) = -I := by
  have hn : (4 * (q : ℝ)) ≠ 0 := by positivity
  have angle (j : ℕ) (hj : j < 4) :
      root ((j * q : ℕ) : ZMod (4 * q)) = arc (j * (Real.pi / 2)) := by
    rw [root_arc, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hj hq)]
    push_cast
    field_simp
    ring
  have a₁ := angle 1 (by decide)
  have a₂ := angle 2 (by decide)
  have a₃ := angle 3 (by decide)
  have h₁ : arc (Real.pi / 2) = I := by
    rw [arc, Complex.exp_mul_I]
    simp
  have h₂ : arc Real.pi = -1 := by simp [arc, Complex.exp_pi_mul_I]
  have h₃ : arc (3 * (Real.pi / 2)) = -I := by
    rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, arc_add, h₂, h₁]
    simp
  refine ⟨?_, ?_, a₃.trans h₃⟩
  · simpa [h₁] using a₁
  · exact a₂.trans ((congrArg arc (by ring : (2 : ℝ) * (Real.pi / 2) = Real.pi)).trans h₂)

private theorem polygon_forward (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) (b : ZMod (4 * q))
    (hb : 2 * b.val ≤ 4 * q)
    (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root b)) :
    b = 1 := by
  obtain ⟨l, c, hle, hleft, hright, huniq⟩ := h.max
  have hposval : 0 < b.val := by
    by_contra! hh
    have hz : b.val = 0 := by omega
    have heq : b = 0 := by simpa [hz] using (ZMod.natCast_zmod_val b).symm
    exact h.ne (congrArg (root (n := 4 * q)) heq.symm)
  obtain ⟨hq₁, hq₂, hq₃⟩ := polygon_quarters q hq
  have hpos : 0 < c := by
    by_contra! hc
    have hp := hle _ (show I ∈ range (root : ZMod (4 * q) → ℂ) from ⟨_, hq₁⟩)
    have hm := hle _ (show -I ∈ range (root : ZMod (4 * q) → ℂ) from ⟨_, hq₃⟩)
    rw [map_neg] at hm
    have hz : l I = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha := huniq I ⟨_, hq₁⟩ (hz.trans hc0.symm)
    have hb' := huniq (-I) ⟨_, hq₃⟩ (by simp [hz, hc0])
    have impossible (z : ℂ) (hz : z.im ≠ 0) : z ≠ root (0 : ZMod (4 * q)) := by
      rw [root_zero]
      intro he
      exact hz (by simp [he])
    have ha' := ha.resolve_left (impossible I (by simp))
    have hb'' := hb'.resolve_left (impossible (-I) (by simp))
    have := congrArg Complex.im (ha'.trans hb''.symm)
    norm_num at this
  let t : ℝ := 2 * Real.pi * (b.val / ((4 * q : ℕ) : ℝ))
  let s : ℝ := 2 * Real.pi * (1 / ((4 * q : ℕ) : ℝ))
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htπ : t ≤ Real.pi := by
    have hbr : (2 : ℝ) * b.val ≤ ((4 * q : ℕ) : ℝ) := by exact_mod_cast hb
    have hd : (0 : ℝ) < ((4 * q : ℕ) : ℝ) := by positivity
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hbr)]
  have hsin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith) (by linarith [Real.pi_pos])
  let hl (u : ℝ) := linear_arc l (t / 2) u
  have h0 : arc 0 = 1 := by simp [arc]
  have h₀ := hl 0
  have hₜ := hl t
  rw [h0, ← root_zero (n := 4 * q), hleft, zero_sub, Real.cos_neg, Real.sin_neg] at h₀
  rw [show t - t / 2 = t / 2 by ring, ← show root b = arc t from root_arc b, hright] at hₜ
  have him : l (arc (t / 2) * I) = 0 := by nlinarith
  have hbase : c = Real.cos (t / 2) * l (arc (t / 2)) := by simpa [him] using hₜ
  have hcos : 0 ≤ Real.cos (t / 2) := Real.cos_nonneg_of_mem_Icc (by constructor <;> linarith)
  have hlpos : 0 < l (arc (t / 2)) := by nlinarith
  by_contra hne
  have hv1 : b.val ≠ 1 := by
    intro hv
    apply hne
    simpa [hv] using (ZMod.natCast_zmod_val b).symm
  have hst : s < t := by
    have h : (1 : ℝ) < b.val := by exact_mod_cast (show 1 < b.val by omega)
    dsimp [s, t]
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right h (by positivity)) (by positivity)
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hdist : |s - t / 2| < t / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcomp : Real.cos (t / 2) < Real.cos (s - t / 2) := by
    rw [← Real.cos_abs (s - t / 2)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hdist
  have hroot : root (1 : ZMod (4 * q)) = arc s := by
    rw [root_arc]
    have hval : (1 : ZMod (4 * q)).val = 1 := by
      simpa only [Nat.cast_one] using
        (ZMod.val_natCast (n := 4 * q) 1).trans (Nat.mod_eq_of_lt (by omega))
    rw [hval, Nat.cast_one]
  have hbound := hle _ (mem_range_self (1 : ZMod (4 * q)))
  rw [hroot, hl s, him, mul_zero, add_zero] at hbound
  nlinarith [mul_lt_mul_of_pos_right hcomp hlpos]

private def reflect : ℂ ≃ₗᵢ[ℝ] ℂ := RCLike.conjLIE

private theorem reflect_root (a : ZMod n) : reflect (root a) = root (-a) := by
  change (starRingEnd ℂ) (ZMod.toCircle a : ℂ) = _
  rw [← Circle.coe_inv_eq_conj]
  simp [root, AddChar.map_neg_eq_inv]

private theorem reflect_preserves : Preserves (range (root : ZMod n → ℂ)) reflect := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨-a, (reflect_root a).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨root (-a), mem_range_self _, by rw [reflect_root, neg_neg]⟩

private theorem rot_maps (a : ZMod n) : MapsTo (rot a) (range (root : ZMod n → ℂ)) (range (root : ZMod n → ℂ)) := by
  intro x hx
  exact rot_preserves a ▸ mem_image_of_mem (rot a) hx

private theorem polygon_adjacent (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b : ZMod (4 * q)) (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root a) (root b)) :
    b - a = 1 ∨ b - a = -1 := by
  let j := b - a
  have normedge : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root j) := by
    apply MaxPair.pull (rot a).toLinearEquiv.toLinearMap (rot a).injective
      (rot_maps a) (mem_range_self _) (mem_range_self _)
    change MaxPair _ (rot a (root (0 : ZMod (4 * q)))) (rot a (root j))
    rw [rot_root, rot_root, add_zero, show a + j = b by dsimp [j]; abel]
    exact h
  by_cases hj : 2 * j.val ≤ 4 * q
  · exact Or.inl (polygon_forward q hq j hj normedge)
  · have hj0 : j ≠ 0 := by
      intro he
      rw [he, ZMod.val_zero] at hj
      omega
    let : NeZero j := ⟨hj0⟩
    have hnegval : (-j).val = 4 * q - j.val := ZMod.val_neg_of_ne_zero j
    have href : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root (0 : ZMod (4 * q))) (root (-j)) := by
      apply MaxPair.pull (T := range (root : ZMod (4 * q) → ℂ))
        reflect.toLinearEquiv.toLinearMap reflect.injective
        (fun z hz => reflect_preserves (n := 4 * q) ▸ mem_image_of_mem reflect hz)
        (mem_range_self _) (mem_range_self _)
      change MaxPair _ (reflect (root (0 : ZMod (4 * q)))) (reflect (root (-j)))
      simpa only [reflect_root, neg_zero, neg_neg] using normedge
    have h1 := polygon_forward q hq (-j) (by rw [hnegval]; omega) href
    exact Or.inr (neg_eq_iff_eq_neg.mp h1)

private theorem poly_vertex_move (a b : ZMod n) :
    ∃ g, Preserves (range (root : ZMod n → ℂ)) g ∧ g (root a) = root b := by
  exact ⟨rot (b - a), rot_preserves _, by rw [rot_root, sub_add_cancel]⟩

private theorem poly_edge_move (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b c d : ZMod (4 * q)) (h₁ : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root a) (root b))
    (h₂ : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root c) (root d)) :
    ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧
      g (root a) = root c ∧ g (root b) = root d := by
  have canonical (x y : ZMod (4 * q)) (h : MaxPair (range (root : ZMod (4 * q) → ℂ)) (root x) (root y)) :
      ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧ g (root (0 : ZMod (4 * q))) = root x ∧ g (root (1 : ZMod (4 * q))) = root y := by
    obtain hxy | hxy := polygon_adjacent q hq x y h
    · refine ⟨rot x, rot_preserves x, by rw [rot_root, add_zero], ?_⟩
      rw [rot_root, ← hxy, add_comm, sub_add_cancel]
    · refine ⟨reflect.trans (rot x), ?_, ?_, ?_⟩
      · exact preserves_trans reflect_preserves (rot_preserves x)
      · change rot x (reflect (root (0 : ZMod (4 * q)))) = root x
        rw [reflect_root, neg_zero, rot_root, add_zero]
      · change rot x (reflect (root (1 : ZMod (4 * q)))) = root y
        rw [reflect_root, rot_root, ← hxy, add_comm, sub_add_cancel]
  obtain ⟨g, hg, hga, hgb⟩ := canonical a b h₁
  obtain ⟨k, hk, hkc, hkd⟩ := canonical c d h₂
  refine ⟨g.symm.trans k, preserves_trans (preserves_symm hg) hk, ?_, ?_⟩
  · change k (g.symm (root a)) = root c
    rwa [← hga, LinearIsometryEquiv.symm_apply_apply]
  · change k (g.symm (root b)) = root d
    rwa [← hgb, LinearIsometryEquiv.symm_apply_apply]

end Polygon

section Product

private abbrev CP (m : ℕ) := PiLp 2 (fun _ : Fin m => ℂ)

private def prodRoot {m n : ℕ} [NeZero n] (a : Fin m → ZMod n) : CP m :=
  WithLp.toLp 2 fun i => root (a i)

@[simp] private theorem prodRoot_apply {m n : ℕ} [NeZero n]
    (a : Fin m → ZMod n) (i : Fin m) : prodRoot a i = root (a i) := rfl

private theorem prodRoot_injective {m n : ℕ} [NeZero n] :
    Function.Injective (prodRoot : (Fin m → ZMod n) → CP m) := by
  intro a b h
  funext i
  exact root_injective (congrArg (fun v : CP m => v i) h)

private def block {m : ℕ} (i : Fin m) : ℂ →ₗ[ℝ] CP m where
  toFun := PiLp.single (β := fun _ : Fin m => ℂ) 2 i
  map_add' := by
    intro x y
    apply PiLp.ext
    intro j
    change PiLp.single (β := fun _ : Fin m => ℂ) 2 i (x + y) j = PiLp.single (β := fun _ : Fin m => ℂ) 2 i x j + PiLp.single (β := fun _ : Fin m => ℂ) 2 i y j
    by_cases h : j = i <;> simp [PiLp.single_apply, h]
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro j
    change PiLp.single (β := fun _ : Fin m => ℂ) 2 i (c • x) j = c • (PiLp.single (β := fun _ : Fin m => ℂ) 2 i x j)
    by_cases h : j = i <;> simp [PiLp.single_apply, h]

@[simp] private theorem block_apply {m : ℕ} (i j : Fin m) (z : ℂ) :
    block i z j = if j = i then z else 0 := PiLp.single_apply 2 ℂ i z j

private theorem prod_update {m n : ℕ} [NeZero n]
    (a : Fin m → ZMod n) (i : Fin m) (z : ZMod n) :
    prodRoot (Function.update a i z) = prodRoot a - block i (root (a i)) + block i (root z) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i <;> simp [h, Function.update_of_ne]

private theorem prod_pair {m n : ℕ} [NeZero n] (a b : Fin m → ZMod n)
    (h : MaxPair (range (prodRoot : (Fin m → ZMod n) → CP m)) (prodRoot a) (prodRoot b)) :
    ∃ i, MaxPair (range (root : ZMod n → ℂ)) (root (a i)) (root (b i)) ∧ ∀ j ≠ i, a j = b j := by
  obtain ⟨l, c, hle, h₁, h₂, huniq⟩ := h.max
  have hab : a ≠ b := fun eq => h.ne (congrArg prodRoot eq)
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! he
    exact hab (funext he)
  let a' := Function.update a i (b i)
  let b' := Function.update b i (a i)
  have eq : l (prodRoot a') + l (prodRoot b') = 2 * c := by
    dsimp [a', b']
    simp only [prod_update, map_add, map_sub, h₁, h₂]
    ring
  have ha' := hle _ (mem_range_self a')
  have hb' := hle _ (mem_range_self b')
  have hab' := huniq _ (mem_range_self a') (by linarith)
  have he : a' = b := by
    rcases hab' with hl | hr
    · have hval := congrFun (prodRoot_injective hl) i
      simp [a'] at hval
      exact (hi hval.symm).elim
    · exact prodRoot_injective hr
  have hother (j : Fin m) (hj : j ≠ i) : a j = b j := by
    simpa [a', Function.update_of_ne hj] using congrFun he j
  let l' := l.comp (block i)
  let c' := l (block i (root (a i)))
  have how (z : ZMod n) : l (prodRoot (Function.update a i z)) = c - c' + l' (root z) := by
    simp [prod_update, h₁, l', c']
  refine ⟨i, ⟨fun e => hi (root_injective e), mem_range_self _, mem_range_self _, ?_⟩, hother⟩
  refine ⟨l', c', ?_, rfl, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hb := hle _ (mem_range_self (Function.update a i z))
    rw [how] at hb
    linarith
  · have hb := how (b i)
    change l (prodRoot a') = _ at hb
    rw [he, h₂] at hb
    linarith
  · rintro _ ⟨z, rfl⟩ hz
    have hu := huniq _ (mem_range_self (Function.update a i z)) (by rw [how, hz]; ring)
    rcases hu with ha | hb
    · left
      have hh := congrFun (prodRoot_injective ha) i
      simpa using congrArg root hh
    · right
      have hh := congrFun (prodRoot_injective hb) i
      simpa using congrArg root hh

private def coordMove {m : ℕ} (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ) : CP m ≃ₗᵢ[ℝ] CP m :=
  LinearIsometryEquiv.piLpCongrRight 2 g

private theorem coordMove_apply {m : ℕ} (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ) (z : CP m) (i : Fin m) :
    coordMove g z i = g i (z i) := rfl

private theorem coordMove_preserves {m n : ℕ} [NeZero n] (g : Fin m → ℂ ≃ₗᵢ[ℝ] ℂ)
    (hg : ∀ i, Preserves (range (root : ZMod n → ℂ)) (g i)) :
    Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) (coordMove g) := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have hx (i : Fin m) : g i (root (a i)) ∈ range (root : ZMod n → ℂ) :=
      hg i ▸ mem_image_of_mem (g i) (mem_range_self (a i))
    choose b hb using hx
    exact ⟨b, PiLp.ext (fun i => hb i)⟩
  · rintro _ ⟨a, rfl⟩
    have hx (i : Fin m) : (g i).symm (root (a i)) ∈ range (root : ZMod n → ℂ) :=
      preserves_symm (hg i) ▸ mem_image_of_mem (g i).symm (mem_range_self (a i))
    choose b hb using hx
    refine ⟨prodRoot b, mem_range_self _, PiLp.ext (fun i => ?_)⟩
    rw [coordMove_apply, prodRoot_apply, hb, LinearIsometryEquiv.apply_symm_apply, prodRoot_apply]

private def reindexCP {m : ℕ} (e : Equiv.Perm (Fin m)) : CP m ≃ₗᵢ[ℝ] CP m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ e

private theorem reindexCP_root {m n : ℕ} [NeZero n] (e : Equiv.Perm (Fin m))
    (a : Fin m → ZMod n) : reindexCP e (prodRoot a) = prodRoot (a ∘ e.symm) := rfl

private theorem reindexCP_preserves {m n : ℕ} [NeZero n] (e : Equiv.Perm (Fin m)) :
    Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) (reindexCP e) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a ∘ e.symm, (reindexCP_root e a).symm⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨prodRoot (a ∘ e), mem_range_self _, ?_⟩
    rw [reindexCP_root]
    congr 1
    funext j
    simp

private theorem prod_vertex_move {m n : ℕ} [NeZero n] (a b : Fin m → ZMod n) :
    ∃ g, Preserves (range (prodRoot : (Fin m → ZMod n) → CP m)) g ∧ g (prodRoot a) = prodRoot b := by
  let g := fun i => rot (b i - a i)
  exact ⟨coordMove g, coordMove_preserves g (fun _ => rot_preserves _),
    PiLp.ext (fun i => by simp [g, coordMove_apply, rot_root])⟩

private theorem prod_edge_move {m : ℕ} (q : ℕ) [NeZero (4 * q)] (hq : 0 < q)
    (a b c d : Fin m → ZMod (4 * q)) (h₁ : MaxPair (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) (prodRoot a) (prodRoot b))
    (h₂ : MaxPair (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) (prodRoot c) (prodRoot d)) :
    ∃ g, Preserves (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) g ∧ g (prodRoot a) = prodRoot c ∧ g (prodRoot b) = prodRoot d := by
  classical
  obtain ⟨i, hi, hrest⟩ := prod_pair a b h₁
  obtain ⟨j, hj, hrest'⟩ := prod_pair c d h₂
  let e := Equiv.swap i j
  have he : e i = j := Equiv.swap_apply_left i j
  have he' : e.symm j = i := e.symm_apply_eq.mpr he.symm
  have choices (k : Fin m) : ∃ g, Preserves (range (root : ZMod (4 * q) → ℂ)) g ∧
      g (root (a (e.symm k))) = root (c k) ∧ g (root (b (e.symm k))) = root (d k) := by
    by_cases hk : k = j
    · subst k
      rw [he']
      exact poly_edge_move q hq _ _ _ _ hi hj
    · have hk' : e.symm k ≠ i := by
        intro h
        exact hk ((e.symm_apply_eq.mp h).trans he)
      rw [← hrest _ hk', ← hrest' _ hk]
      obtain ⟨g, hg, hmove⟩ := poly_vertex_move (a (e.symm k)) (c k)
      exact ⟨g, hg, hmove, hmove⟩
  choose g hg hx hy using choices
  refine ⟨(reindexCP e).trans (coordMove g),
    preserves_trans (reindexCP_preserves e) (coordMove_preserves g hg), ?_, ?_⟩
  · apply PiLp.ext
    intro k
    change coordMove g (reindexCP e (prodRoot a)) k = _
    simpa [reindexCP_root, coordMove_apply] using hx k
  · apply PiLp.ext
    intro k
    change coordMove g (reindexCP e (prodRoot b)) k = _
    simpa [reindexCP_root, coordMove_apply] using hy k

private theorem prod_span {m : ℕ} (q : ℕ) [NeZero (4 * q)] (hq : 0 < q) :
    affineSpan ℝ (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m)) = ⊤ := by
  let a : Fin m → ZMod (4 * q) := fun _ => 0
  let W := (affineSpan ℝ (range (prodRoot : (Fin m → ZMod (4 * q)) → CP m))).direction
  apply affine_top_of_direction ⟨prodRoot a, mem_range_self a⟩
  suffices hblock : ∀ (i : Fin m) (z : ℂ), block i z ∈ W by
    refine top_unique fun x _ => ?_
    have hx : (∑ i, block i (x i)) = x := by
      apply PiLp.ext
      intro j
      change (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin m => ℂ) j) (∑ i, block i (x i)) = x j
      rw [map_sum]
      simp [block_apply]
    rw [← hx]
    exact Submodule.sum_mem W (fun i _ => hblock i (x i))
  intro i z
  obtain ⟨h₁, h₂, h₃⟩ := polygon_quarters q hq
  have diff (u v : ZMod (4 * q)) : block i (root u - root v) ∈ W := by
    have hd := difference_mem (mem_range_self (f := prodRoot) (Function.update a i u))
      (mem_range_self (f := prodRoot) (Function.update a i v))
    simp only [prod_update] at hd
    convert hd using 1
    rw [map_sub]
    abel
  have hr := diff 0 (2 * q : ℕ)
  have hi := diff (q : ℕ) (3 * q : ℕ)
  rw [root_zero, h₂] at hr
  rw [h₁, h₃] at hi
  have hz : z = (z.re / 2) • ((1 : ℂ) - -1) +
      (z.im / 2) • (Complex.I - -Complex.I) := by
    apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul]
  exact Submodule.add_mem W (W.smul_mem _ hr) (W.smul_mem _ hi)

private def cpIso (m : ℕ) : CP m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * m)) :=
  (Pi.orthonormalBasis (fun _ : Fin m => Complex.orthonormalBasisOneI)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (Fintype.equivOfCardEq (by simp [Fintype.card_sigma, Nat.mul_comm])))

private theorem second_half :
    ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∃ V : Finset (EuclideanSpace ℝ (Fin (2 * m))),
        IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
        N ≤ (vertices V).ncard := by
  intro m hm N
  let q := N + 1
  have hq : 0 < q := by omega
  let : NeZero (4 * q) := ⟨by omega⟩
  let f : (Fin m → ZMod (4 * q)) → CP m := prodRoot
  have hr : ∃ r : ℝ, ∀ a, ‖f a‖ = r := by
    let a₀ : Fin m → ZMod (4 * q) := fun _ => 0
    refine ⟨‖f a₀‖, fun a => ?_⟩
    obtain ⟨g, _, hg⟩ := prod_vertex_move a a₀
    change g (f a) = f a₀ at hg
    rw [← hg, g.norm_map]
  let V := realize (cpIso m) f prodRoot_injective
  have ⟨hd, hv, he, hc⟩ := realize_spec (cpIso m) f prodRoot_injective hr (prod_span q hq)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact prod_vertex_move a b)
    (by rintro x y u v hxy huv
        obtain ⟨a, rfl⟩ := hxy.left_mem
        obtain ⟨b, rfl⟩ := hxy.right_mem
        obtain ⟨c, rfl⟩ := huv.left_mem
        obtain ⟨d, rfl⟩ := huv.right_mem
        exact prod_edge_move q hq a b c d hxy huv)
  refine ⟨V, hd, hv, he, ?_⟩

  change (vertices V).ncard = _ at hc
  rw [hc, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact (show N ≤ 4 * q by dsimp [q]; omega).trans (Nat.le_self_pow (by omega : m ≠ 0) (4 * q))

end Product

open scoped RealInnerProductSpace

/- 基本室的每个壁反射都将负配对的点向内推。取一个在各法向量上为 1
的线性泛函，它在这一步严格增加。轨道有限，所以只要证明对反射步骤封闭，
就能从唯一的室内代表推出整个轨道的性质。 -/
section Wythoff
variable {d : ℕ}
private abbrev Orth (d : ℕ) := Space d ≃ₗᵢ[ℝ] Space d
private abbrev Roots (d : ℕ) := Module.Basis (Fin d) ℝ (Space d)

private def orb (G : Subgroup (Orth d)) (p : Space d) : Set (Space d) :=
  {x | ∃ g ∈ G, g p = x}

variable {G : Subgroup (Orth d)} {a : Roots d} {s : Fin d → Orth d}
    {p : Space d} {J : Set (Fin d)}

private theorem selfOrb (G : Subgroup (Orth d)) (p : Space d) : p ∈ orb G p :=
  ⟨1, G.one_mem, rfl⟩

private theorem moveOrb {g : Orth d} (hg : g ∈ G) {x : Space d}
    (hx : x ∈ orb G p) : g x ∈ orb G p := by
  obtain ⟨k,hk,rfl⟩ := hx
  exact ⟨g * k, G.mul_mem hg hk, rfl⟩

private theorem groupPres {g : Orth d} (hg : g ∈ G) (p : Space d) :
    Preserves (orb G p) g := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact moveOrb hg hx
  · intro x hx
    exact ⟨g.symm x, moveOrb (G.inv_mem hg) hx, g.apply_symm_apply x⟩

private theorem orbFin (C : Chamber G a s) (p : Space d) : (orb G p).Finite :=
  C.1.image (fun g : Orth d => g p)

private theorem fullOrb (C : Chamber G a s) (cover : Covers a J)
    (hp : ∀ i ∈ J, ⟪a i, p⟫ = 1) : affineSpan ℝ (orb G p) = ⊤ := by
  let S : Set (Fin d) := {i | ∃ x ∈ orb G p, ⟪a i, x⟫ ≠ 0}
  have hS : ∀ i, i ∈ S := by
    apply cover S
    · exact fun i hi => ⟨p, selfOrb G p, by rw [hp i hi]; exact one_ne_zero⟩
    rintro i ⟨x,hx,hi⟩ j hij
    by_cases hj : ⟪a j, x⟫ = 0
    · refine ⟨s i x, moveOrb (C.2.1 i).2.1 hx, ?_⟩
      rw [(C.2.1 i).2.2, inner_sub_right, real_inner_smul_right, hj, real_inner_comm (a i) (a j)]
      exact sub_ne_zero.mpr (Ne.symm (mul_ne_zero (mul_ne_zero two_ne_zero hi) hij))
    · exact ⟨x,hx,hj⟩
  apply affine_top_of_direction ⟨p, selfOrb G p⟩
  apply top_unique
  rw [← a.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨x,hx,hi⟩ := hS i
  have h := difference_mem hx (moveOrb (C.2.1 i).2.1 hx)
  rw [(C.2.1 i).2.2, sub_sub_cancel] at h
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero hi)).mp h

private theorem specify (a : Roots d) (f : Fin d → ℝ) :
    ∃ x, ∀ i, ⟪a i, x⟫ = f i := by
  let L : Space d →ₗ[ℝ] ℝ := a.constr ℝ f
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective L.toContinuousLinearMap
  refine ⟨x, fun i => ?_⟩
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply, hx]
  exact a.constr_basis ℝ f i

private theorem rootTest (a : Roots d) (x y : Space d)
    (h : ∀ i, ⟪a i,x⟫ = ⟪a i,y⟫) : x = y := by
  have aux (v : Space d) : ⟪v,x⟫ = ⟪v,y⟫ := by
    rw [← a.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, h]
  have hh : ⟪x-y,x-y⟫ = 0 := by rw [inner_sub_right, aux, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

private theorem liftDiagram (a : Roots d) (e : Equiv.Perm (Fin d))
    (he : ∀ k l, ⟪a (e k),a (e l)⟫ = ⟪a k,a l⟫) :
    ∃ u : Orth d, ∀ i, u (a i) = a (e i) := by
  let b := a.equiv a e
  have hb (i) : b (a i) = a (e i) := a.equiv_apply i a e
  have hi (x y : Space d) : ⟪b x,b y⟫ = ⟪x,y⟫ := by
    rw [← a.sum_repr x, ← a.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, inner_sum,
      real_inner_smul_right, hb, he]
  exact ⟨b.isometryOfInner hi, hb⟩

private theorem negativeWall (C : Chamber G a s) (hp : ∀ i, 0 ≤ ⟪a i, p⟫)
    {x : Space d} (hx : x ∈ orb G p) (hne : x ≠ p) : ∃ i, ⟪a i, x⟫ < 0 := by
  obtain ⟨g,hg,rfl⟩ := hx
  by_contra! h
  exact hne (C.2.2 p hp g hg h)

private theorem invol (C : Chamber G a s) (i) (x : Space d) : s i (s i x) = x := by
  rw [(C.2.1 i).2.2, (C.2.1 i).2.2, inner_sub_right, real_inner_smul_right, (C.2.1 i).1]
  module

private theorem rise (C : Chamber G a s) (L : Space d →ₗ[ℝ] ℝ)
    {x : Space d} {i : Fin d} (hx : ⟪a i, x⟫ < 0) (hi : L (a i) = 1) :
    L x < L (s i x) := by
  rw [(C.2.1 i).2.2, map_sub, map_smul, smul_eq_mul, hi]
  linarith

private theorem raiseWall (C : Chamber G a s) (hp : ∀ i, 0 ≤ ⟪a i, p⟫)
    (P : Space d → Prop) (base : P p)
    (step : ∀ x ∈ orb G p, ∀ i, ⟪a i, x⟫ < 0 → P (s i x) → P x) :
    ∀ x ∈ orb G p, P x := by
  classical
  let B := {x ∈ orb G p | ¬ P x}
  intro x hx
  by_contra bad
  let L : Space d →ₗ[ℝ] ℝ := a.constr ℝ (fun _ => (1:ℝ))
  obtain ⟨z,⟨hz,hb⟩,hm⟩ := Set.Finite.exists_maximalFor L B
    ((orbFin C p).subset (fun _ h => h.1)) ⟨x,hx,bad⟩
  obtain ⟨i,hi⟩ := negativeWall C hp hz (fun h => hb (h.symm ▸ base))
  have hr := rise C L hi (a.constr_basis ℝ _ i)
  exact hr.not_ge (hm ⟨moveOrb (C.2.1 i).2.1 hz, fun h => hb (step z hz i hi h)⟩ hr.le)

private theorem diagramAction (C : Chamber G a s) (D : TransitiveDiagram a J)
    (hp : ∀ i, 0 ≤ ⟪a i,p⟫)
    (h₁ : ∀ i ∈ J, ⟪a i,p⟫ = 1) (h₀ : ∀ i ∉ J, ⟪a i,p⟫ = 0)
    {i j} (hi : i ∈ J) (hj : j ∈ J) :
    ∃ u : Orth d, Preserves (orb G p) u ∧ u p = p ∧ u (s i p) = s j p := by
  obtain ⟨e,he,hJ,hgram⟩ := D i hi j hj
  obtain ⟨u,hu⟩ := liftDiagram a e hgram
  have fixed : u p = p := by
    apply rootTest a
    intro l
    obtain ⟨k,rfl⟩ := e.surjective l
    rw [← hu, u.inner_map_map, hu]
    by_cases hk : k ∈ J
    · rw [h₁ k hk, h₁ _ ((hJ k).mpr hk)]
    · rw [h₀ k hk, h₀ _ (mt (hJ k).mp hk)]
  have commute (k) (x) : u (s k x) = s (e k) (u x) := by
    rw [(C.2.1 k).2.2, (C.2.1 (e k)).2.2, map_sub, map_smul, ← hu, u.inner_map_map]
  have incl : MapsTo u (orb G p) (orb G p) := by
    apply raiseWall C hp (fun x => u x ∈ orb G p) (by rw [fixed]; exact selfOrb G p)
    intro x _ k _ h
    rw [commute] at h
    simpa only [invol C] using moveOrb (C.2.1 (e k)).2.1 h
  refine ⟨u, ?_, fixed, by rw [commute, he, fixed]⟩
  exact Set.eq_of_subset_of_ncard_le (show u '' orb G p ⊆ orb G p from incl.image_subset)
    (by rw [Set.ncard_image_of_injective _ u.injective]) (orbFin C p)

private theorem pairEdge {V : Finset (Space d)} (hv : vertices V = (V : Set _))
    {x y : Space d} (h : MaxPair (V : Set _) x y) : IsEdge V x y := by
  obtain ⟨l,c,hle,hx,hy,uniq⟩ := h.max
  let T := {z | l z ≤ c ∧ (l z = c → z ∈ segment ℝ x y)}
  have hsub : (V : Set _) ⊆ T := by
    intro z hz
    refine ⟨hle z hz, fun he => ?_⟩
    rcases uniq z hz he with rfl|rfl
    · exact left_mem_segment _ _ _
    · exact right_mem_segment _ _ _
  have hconv : Convex ℝ T := by
    rintro u ⟨hu,eu⟩ v ⟨hv',ev⟩ a b ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0,hb1] using (show v ∈ T from ⟨hv',ev⟩)
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [hb0,ha1] using (show u ∈ T from ⟨hu,eu⟩)
    have h1 := mul_le_mul_of_nonneg_left hu ha
    have h2 := mul_le_mul_of_nonneg_left hv' hb
    have h3 : a*c + b*c = c := by rw [← add_mul, hab, one_mul]
    have eq : l (a • u + b • v) = a*l u + b*l v := by simp
    refine ⟨by linarith, fun he => ?_⟩
    have du : l u = c := mul_left_cancel₀ ha0 (by linarith : a * l u = a * c)
    have dv : l v = c := mul_left_cancel₀ hb0 (by linarith : b * l v = b * c)
    exact convex_segment x y (eu du) (ev dv) ha hb hab
  have sub : polytope V ⊆ T := convexHull_min hsub hconv
  refine ⟨h.ne, hv.symm ▸ h.left_mem, hv.symm ▸ h.right_mem, l, c,
    fun z hz => (sub hz).1, Subset.antisymm (fun z hz => (sub hz.1).2 hz.2) ?_⟩
  rintro z ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨convex_convexHull ℝ _ (subset_convexHull ℝ _ h.left_mem)
    (subset_convexHull ℝ _ h.right_mem) ha hb hab, ?_⟩
  simp only [map_add,map_smul,smul_eq_mul,hx,hy,← add_mul,hab,one_mul]

/- 在指定的壁法向量上取 0，在其他法向量上取 1，恰好暴露出一条种子边。 -/
private theorem basePair (C : Chamber G a s) (hp : ∀ i, 0 ≤ ⟪a i,p⟫)
    {i : Fin d} (hi : ⟪a i,p⟫ = 1) :
    MaxPair (orb G p) p (s i p) := by
  let l : Space d →ₗ[ℝ] ℝ := a.constr ℝ (fun j => if j=i then (0:ℝ) else 1)
  have hl (j) : l (a j) = if j=i then 0 else 1 := a.constr_basis ℝ _ j
  have same (x) : l (s i x) = l x := by
    rw [(C.2.1 i).2.2, map_sub, map_smul, hl, if_pos rfl, smul_zero, sub_zero]
  have main : ∀ x ∈ orb G p, l x ≤ l p ∧ (l x = l p → x = p ∨ x = s i p) := by
    refine raiseWall C hp (fun x => l x ≤ l p ∧ (l x = l p → x = p ∨ x = s i p))
      ⟨le_rfl, fun _ => Or.inl rfl⟩ ?_
    rintro x _ j hj ⟨hle,heq⟩
    by_cases h : j = i
    · subst j
      rw [same] at hle heq
      refine ⟨hle, fun he => ?_⟩
      rcases heq he with h|h
      · exact Or.inr ((invol C i x).symm.trans (congrArg (s i) h))
      · exact Or.inl ((s i).injective h)
    · have hlt := (rise C l hj ((hl j).trans (if_neg h))).trans_le hle
      exact ⟨hlt.le, fun e => False.elim (hlt.ne e)⟩
  refine ⟨?_, selfOrb G p, moveOrb (C.2.1 i).2.1 (selfOrb G p), l, l p,
    fun x hx => (main x hx).1, rfl, same p, fun x hx => (main x hx).2⟩
  intro h
  have hv := congrArg (fun z => ⟪a i, z⟫) h
  rw [(C.2.1 i).2.2, inner_sub_right, real_inner_smul_right, (C.2.1 i).1, hi] at hv
  norm_num at hv

private theorem pairMove {x y : Space d} (h : MaxPair (orb G p) x y)
    {g : Orth d} (hg : g ∈ G) : MaxPair (orb G p) (g x) (g y) := by
  apply MaxPair.pull (T := orb G p) g.symm.toLinearEquiv.toLinearMap g.symm.injective
    (fun z hz => moveOrb (G.inv_mem hg) hz) (moveOrb hg h.left_mem) (moveOrb hg h.right_mem)
  change MaxPair _ (g.symm (g x)) (g.symm (g y))
  simpa using h

/- 反过来，固定首端为种子并让次端的高度最大。次端的负配对只能来自
标记壁。暴露这条边的泛函在该壁的法向量上为零，所以反射交换两个端点。 -/
set_option maxHeartbeats 600000 in
private theorem allPairs (C : Chamber G a s) (hp : ∀ i, 0 ≤ ⟪a i,p⟫)
    (h₁ : ∀ i ∈ J, ⟪a i,p⟫ = 1) (h₀ : ∀ i ∉ J, ⟪a i,p⟫ = 0)
    {x y : Space d} (h : MaxPair (orb G p) x y) :
    ∃ i ∈ J, ∃ g ∈ G, g p = x ∧ g (s i p) = y := by
  let B := {g : Orth d | g ∈ G ∧ g x = p}
  have hB : B.Nonempty := by
    obtain ⟨g,hg,hx⟩ := h.left_mem
    exact ⟨g.symm, G.inv_mem hg, g.symm_apply_eq.mpr hx.symm⟩
  let L : Space d →ₗ[ℝ] ℝ := a.constr ℝ (fun _ => (1:ℝ))
  obtain ⟨g,⟨hg,hx⟩,hm⟩ := Set.Finite.exists_maximalFor (fun g : Orth d => L (g y)) B
    (C.1.subset (fun _ h => h.1)) hB
  have h' := pairMove h hg
  rw [hx] at h'
  obtain ⟨i,hi⟩ := negativeWall C hp h'.right_mem h'.ne.symm
  have marked : i ∈ J := by
    by_contra hn
    have hmem : s i * g ∈ B := by
      refine ⟨G.mul_mem (C.2.1 i).2.1 hg, ?_⟩
      change s i (g x) = p
      rw [hx,(C.2.1 i).2.2,h₀ i hn]
      simp
    have hr := rise C L hi (a.constr_basis ℝ _ i)
    have bound := hm hmem
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply] at bound
    exact hr.not_ge (bound hr.le)
  obtain ⟨l,c,hb,hl,hr,hu⟩ := h'.max
  have hsp := moveOrb (C.2.1 i).2.1 h'.left_mem
  have e : l (s i p) = c := by
    have hy := hb _ (moveOrb (C.2.1 i).2.1 h'.right_mem)
    have hq := hb _ hsp
    rw [(C.2.1 i).2.2, map_sub, map_smul, smul_eq_mul, hr] at hy
    rw [(C.2.1 i).2.2, map_sub, map_smul, smul_eq_mul, hl, h₁ i marked] at hq ⊢
    have hle : l (a i) ≤ 0 := by
      by_contra! hpos
      nlinarith [mul_neg_of_neg_of_pos hi hpos]
    linarith
  have he := (hu _ hsp e).resolve_left (basePair C hp (h₁ i marked)).ne.symm
  exact ⟨i, marked, g.symm, G.inv_mem hg, g.symm_apply_eq.mpr hx.symm, g.symm_apply_eq.mpr he⟩

private theorem hullPres {V : Finset (Space d)} (ho : (V : Set _) = orb G p)
    {g : Orth d} (hg : Preserves (orb G p) g) :
    g '' polytope V = polytope V := by
  unfold polytope
  rw [show g '' convexHull ℝ (V : Set _) = convexHull ℝ (g '' (V : Set _))
      from g.toLinearEquiv.toLinearMap.image_convexHull _, ho,
    show g '' orb G p = orb G p from hg]

private theorem construction : WythoffConstruction := by
  classical
  intro d _ G a s C J cover D
  obtain ⟨p, hp⟩ := specify a (fun i => if i ∈ J then 1 else 0)
  have hp' (i) : 0 ≤ ⟪a i,p⟫ := by rw [hp]; split <;> norm_num
  have h₁ (i) (hi : i ∈ J) : ⟪a i,p⟫ = 1 := by rw [hp, if_pos hi]
  have h₀ (i) (hi : i ∉ J) : ⟪a i,p⟫ = 0 := by rw [hp, if_neg hi]
  let V := (orbFin C p).toFinset
  have ho : (V : Set _) = orb G p := Set.Finite.coe_toFinset _
  have hv : vertices V = (V : Set _) := by
    apply vertices_eq_of_norm V ‖p‖
    intro x hx
    obtain ⟨g,_,rfl⟩ := (ho ▸ (show x ∈ (V : Set _) from hx) : x ∈ orb G p)
    exact g.norm_map p
  have edges (x y) :
      IsEdge V x y ↔ ∃ i ∈ J, ∃ g ∈ G, g p = x ∧ g (s i p) = y := by
    constructor
    · intro h
      exact allPairs C hp' h₁ h₀ (ho ▸ edge_max hv h)
    · rintro ⟨i,hi,g,hg,rfl,rfl⟩
      apply pairEdge hv
      rw [ho]
      exact pairMove (basePair C hp' (h₁ i hi)) hg
  have arcs (x y u v) (h : IsEdge V x y) (k : IsEdge V u v) :
      ∃ g : Orth d, g '' polytope V = polytope V ∧ g x = u ∧ g y = v := by
    obtain ⟨i,hi,g,hg,rfl,rfl⟩ := (edges x y).mp h
    obtain ⟨j,hj,b,hb,rfl,rfl⟩ := (edges u v).mp k
    obtain ⟨t,ht,htp,hts⟩ := diagramAction C D hp' h₁ h₀ hi hj
    refine ⟨(g.symm.trans t).trans b,
      hullPres ho (preserves_trans (preserves_trans (preserves_symm (groupPres hg p)) ht)
        (groupPres hb p)), ?_, ?_⟩ <;> simp [htp,hts]
  refine ⟨p,V,h₁,h₀,ho,hv,?_,?_,?_,edges,arcs⟩
  · unfold IsFullDim
    rw [ho]
    exact fullOrb C cover h₁
  · rw [IsVertexTransitive,hv,ho]
    rintro _ ⟨g,hg,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨(g.symm.trans b).toIsometryEquiv,
      hullPres ho (preserves_trans (preserves_symm (groupPres hg p)) (groupPres hb p)),
      by change b (g.symm (g p)) = b p; simp⟩
  · intro x y u v h k
    obtain ⟨g,hg,hu,hv'⟩ := arcs x y u v h k
    exact ⟨g.toIsometryEquiv,hg,by change ({g x,g y} : Set _) = {u,v}; rw [hu,hv']⟩

end Wythoff

/- 在坐标和为零的超平面上置 k 个 1、k 个 -1，其余坐标为零。
反序的两坐标必须互换才能构成边。若直接交换正负坐标，借助一个零坐标
会得到第三个取最大值的顶点。整体取负把两个允许的交换类型合并。 -/
section DoubleRing
variable {n k : ℕ}
private abbrev Twin (n k : ℕ) := Σ s : HSIndex n k, ↥(s.valᶜ.powersetCard k)
private def posSet (s : Twin n k) := s.1.val
private def negSet (s : Twin n k) := s.2.val
private theorem posSize (s : Twin n k) : (posSet s).card = k := idx_card _
private theorem negSize (s : Twin n k) : (negSet s).card = k :=
  (Finset.mem_powersetCard.mp s.2.property).2
private theorem separate (s : Twin n k) {i} (h : i ∈ negSet s) : i ∉ posSet s :=
  Finset.mem_compl.mp ((Finset.mem_powersetCard.mp s.2.property).1 h)
private theorem apart (s : Twin n k) : posSet s ∩ negSet s = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr (fun _ hi =>
    separate s (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hi).1)
private def makeTwin (a b : Finset (Fin n)) (ha : a.card = k) (hb : b.card = k)
    (h : ∀ i ∈ b, i ∉ a) : Twin n k :=
  ⟨hsIndex a ha, b, Finset.mem_powersetCard.mpr ⟨fun i hi => Finset.mem_compl.mpr (h i hi),hb⟩⟩
private def twin (s : Twin n k) : HS n :=
  hsPoint s.1 - hsPoint (hsIndex (negSet s) (negSize s))
private theorem twinApply (s : Twin n k) (i) :
    (twin s).val i = (if i ∈ posSet s then 1 else 0) - (if i ∈ negSet s then 1 else 0) := by
  change (hsPoint s.1).val i - (hsPoint (hsIndex (negSet s) (negSize s))).val i = _
  rw [hsPoint_apply, hsPoint_apply, sub_sub_sub_cancel_right]
  rfl

private theorem isPos (s : Twin n k) (i) : (twin s).val i = 1 ↔ i ∈ posSet s := by
  rw [twinApply]
  by_cases h : i ∈ negSet s
  · norm_num [h,separate s h]
  · simp [h]

private theorem isNeg (s : Twin n k) (i) : (twin s).val i = -1 ↔ i ∈ negSet s := by
  rw [twinApply]
  by_cases h : i ∈ negSet s
  · norm_num [h,separate s h]
  · by_cases h' : i ∈ posSet s <;> norm_num [h,h']

private theorem twinInj : Function.Injective (twin : Twin n k → HS n) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ h
  have eq : s = u := by
    apply Subtype.ext
    ext i
    exact (isPos ⟨s,t⟩ i).symm.trans (by rw [h]; exact isPos ⟨u,v⟩ i)
  subst u
  have eq' : t = v := by
    apply Subtype.ext
    ext i
    exact (isNeg ⟨s,t⟩ i).symm.trans (by rw [h]; exact isNeg ⟨s,v⟩ i)
  rw [eq']

private def twins (n k : ℕ) := range (twin : Twin n k → HS n)

private theorem twinCard (n k : ℕ) : Fintype.card (Twin n k) = twinCount n k := by
  rw [Fintype.card_sigma]
  have hc (s : HSIndex n k) : Fintype.card ↥(s.valᶜ.powersetCard k) = (n-k).choose k := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, idx_card]
  simp only [hc, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  simp [HSIndex, twinCount]

private theorem twinExists (h : 2*k ≤ n) : Nonempty (Twin n k) := by
  rw [← Fintype.card_pos_iff, twinCard, twinCount]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private theorem tPerm (e : Equiv.Perm (Fin n)) :
    Preserves (twins n k) (hsPerm e) := by
  have h (e : Equiv.Perm (Fin n)) : MapsTo (hsPerm e) (twins n k) (twins n k) := by
    rintro _ ⟨s,rfl⟩
    let t := makeTwin ((posSet s).map e.toEmbedding) ((negSet s).map e.toEmbedding)
      (by rw [Finset.card_map,posSize]) (by rw [Finset.card_map,negSize])
      (by
        intro i hi hj
        obtain ⟨j,hj',rfl⟩ := Finset.mem_map.mp hi
        exact separate s hj' (by simpa using hj))
    refine ⟨t, ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hsPerm_apply, e.symm_apply_apply,twinApply,twinApply]
    change (if e j ∈ (posSet s).map e.toEmbedding then (1:ℝ) else 0) -
      (if e j ∈ (negSet s).map e.toEmbedding then 1 else 0) = _
    simp
  apply Subset.antisymm (h e).image_subset
  intro x hx
  exact ⟨hsPerm e.symm x, h _ hx, (hsPerm e).apply_symm_apply x⟩

private theorem tNeg : Preserves (twins n k) (LinearIsometryEquiv.neg ℝ) := by
  have h : ∀ x ∈ twins n k, -x ∈ twins n k := by
    rintro _ ⟨s,rfl⟩
    let t := makeTwin (negSet s) (posSet s) (negSize s) (posSize s)
      (fun _ hi hj => separate s hj hi)
    exact ⟨t,(neg_sub (hsPoint s.1) (hsPoint (hsIndex (negSet s) (negSize s)))).symm⟩
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · intro x hx
    exact ⟨-x,h x hx,neg_neg x⟩

private theorem tMatch (x : HS n) (hx : x ∈ twins n k) (y : HS n) (hy : y ∈ twins n k) :
    ∃ e, hsPerm e x = y := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  obtain ⟨e,he,hf⟩ := matching_perm (posSet s) (negSet s) (posSet t) (negSet t)
    (by rw [posSize,posSize]) (by rw [negSize,negSize]) (by rw [apart,apart])
  refine ⟨e, ?_⟩
  apply Subtype.ext
  apply PiLp.ext
  intro i
  simp only [hsPerm_apply,twinApply,he,hf,e.apply_symm_apply]

private theorem zeroSite (s : Twin n k) (hlt : 2*k < n) : ∃ i, (twin s).val i = 0 := by
  have h := Finset.card_union_add_card_inter (posSet s) (negSet s)
  rw [apart,Finset.card_empty,posSize,negSize] at h
  obtain ⟨i,hi⟩ := Finset.card_pos.mp
    (show 0 < (posSet s ∪ negSet s)ᶜ.card by rw [Finset.card_compl,Fintype.card_fin]; omega)
  simp only [Finset.mem_compl, Finset.mem_union,not_or] at hi
  exact ⟨i,by rw [twinApply,if_neg hi.1,if_neg hi.2,sub_self]⟩

private theorem swDiff (x : HS n) (i j : Fin n) :
    x - hsPerm (Equiv.swap i j) x = (x.val i - x.val j) • hsAxis i j := by
  apply Subtype.ext
  apply PiLp.ext
  intro r
  change x.val r - (hsPerm (Equiv.swap i j) x).val r = (x.val i - x.val j) * (hsAxis i j).val r
  rw [hsPerm_apply, hsAxis_apply]
  by_cases h : i = j
  · subst j
    simp
  by_cases hi : r = i
  · subst r
    simp [h]
  by_cases hj : r = j
  · subst r
    simp [hi]
  simp [Equiv.swap_apply_def,hi,hj]

private theorem permAxis (e : Equiv.Perm (Fin n)) (i j) :
    hsPerm e (hsAxis i j) = hsAxis (e i) (e j) := by
  apply Subtype.ext
  apply PiLp.ext
  intro r
  simp only [hsPerm_apply, hsAxis_apply, Equiv.symm_apply_eq]

private theorem invSwap {x y : HS n} (h : MaxPair (twins n k) x y) {i j : Fin n}
    (h₁ : x.val j < x.val i) (h₂ : y.val i < y.val j) :
    y = hsPerm (Equiv.swap i j) x := by
  obtain ⟨l,c,b,hx,hy,un⟩ := h.max
  have nonneg (z : HS n) (hz : z ∈ twins n k) (he : l z = c) :
      0 ≤ (z.val i - z.val j) * l (hsAxis i j) := by
    have hz' : hsPerm (Equiv.swap i j) z ∈ twins n k := by
      rw [← show hsPerm (Equiv.swap i j) '' twins n k = _ from tPerm _]
      exact mem_image_of_mem _ hz
    have hd := congrArg l (swDiff z i j)
    rw [map_sub,map_smul,smul_eq_mul,he] at hd
    rw [← hd]
    exact sub_nonneg.mpr (b _ hz')
  have hzero : l (hsAxis i j) = 0 := by
    rcases lt_trichotomy (l (hsAxis i j)) 0 with hh|hh|hh
    · exact False.elim ((nonneg x h.left_mem hx).not_gt
        (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) hh))
    · exact hh
    · exact False.elim ((nonneg y h.right_mem hy).not_gt
        (mul_neg_of_neg_of_pos (sub_neg.mpr h₂) hh))
  have hz : hsPerm (Equiv.swap i j) x ∈ twins n k := by
    rw [← show hsPerm (Equiv.swap i j) '' twins n k = _ from tPerm _]
    exact mem_image_of_mem _ h.left_mem
  have he := congrArg l (swDiff x i j)
  rw [map_sub,map_smul,hzero,smul_zero,hx] at he
  refine ((un _ hz (sub_eq_zero.mp he).symm).resolve_left ?_).symm
  intro e
  have he' := congrArg (fun z : HS n => z.val i) e
  simp only [hsPerm_apply,Equiv.symm_swap,Equiv.swap_apply_left] at he'
  exact h₁.ne he'

private theorem twinRange (s : Twin n k) (i) :
    (twin s).val i = 1 ∨ (twin s).val i = 0 ∨ (twin s).val i = -1 := by
  rw [twinApply]
  split <;> split <;> norm_num

private theorem posMove (hlt : 2*k < n) (s t : Twin n k)
    (h : MaxPair (twins n k) (twin s) (twin t)) (hne : posSet s ≠ posSet t) :
    ∃ i j, (twin s).val i = 1 ∧ (twin s).val j = 0 ∧ twin s - twin t = hsAxis i j := by
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr
    (show ¬ posSet s ⊆ posSet t from fun hs => hne
      (Finset.eq_of_subset_of_card_le hs (by rw [posSize,posSize])))
  obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr
    (show ¬ posSet t ⊆ posSet s from fun hs => hne.symm
      (Finset.eq_of_subset_of_card_le hs (by rw [posSize,posSize])))
  obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hjt,hjs⟩ := Finset.mem_sdiff.mp hj
  have ei := (isPos s i).mpr his
  have ej := (isPos t j).mpr hjt
  have low {u : Twin n k} {r} (hh : r ∉ posSet u) :
      (twin u).val r = 0 ∨ (twin u).val r = -1 :=
    (twinRange u r).resolve_left (mt (isPos u r).mp hh)
  have hs : (twin s).val j < (twin s).val i := by rcases low hjs with hh|hh <;> linarith
  have ht : (twin t).val i < (twin t).val j := by rcases low hit with hh|hh <;> linarith
  have hy := invSwap h hs ht
  have ez : (twin s).val j = 0 := by
    rcases low hjs with hh|hh
    · exact hh
    obtain ⟨r,hr⟩ := zeroSite s hlt
    have ri : r ≠ i := by rintro rfl; linarith
    have rj : r ≠ j := by rintro rfl; linarith
    have hti : (twin t).val i = -1 := by rw [hy]; simp [hh]
    have htr : (twin t).val r = 0 := by rw [hy]; simp [Equiv.swap_apply_def,ri,rj,hr]
    have hy' := invSwap (i := i) (j := r) h (by linarith) (by linarith)
    rw [hy'] at hti
    simp [hr] at hti
  refine ⟨i,j,ei,ez,?_⟩
  rw [hy, swDiff, ei, ez,sub_zero,one_smul]

private theorem orientEdge (hlt : 2*k < n) {x y : HS n} (h : MaxPair (twins n k) x y) :
    ∃ g, Preserves (twins n k) g ∧
      ∃ i j, (g x).val i = 1 ∧ (g x).val j = 0 ∧ g x - g y = hsAxis i j := by
  obtain ⟨s,rfl⟩ := h.left_mem
  obtain ⟨t,rfl⟩ := h.right_mem
  by_cases hp : posSet s = posSet t
  · have hn : negSet s ≠ negSet t := by
      intro he
      apply h.ne
      apply Subtype.ext
      apply PiLp.ext
      intro i
      simp only [twinApply,hp,he]
    let a := makeTwin (negSet s) (posSet s) (negSize s) (posSize s)
      (fun _ hi hj => separate s hj hi)
    let b := makeTwin (negSet t) (posSet t) (negSize t) (posSize t)
      (fun _ hi hj => separate t hj hi)
    have ha : -twin s = twin a := neg_sub _ _
    have hb : -twin t = twin b := neg_sub _ _
    refine ⟨LinearIsometryEquiv.neg ℝ, tNeg, ?_⟩
    change ∃ i j, (-twin s).val i = 1 ∧ (-twin s).val j = 0 ∧ -twin s - -twin t = hsAxis i j
    rw [ha,hb]
    apply posMove hlt a b _ hn
    let g : HS n ≃ₗᵢ[ℝ] HS n := LinearIsometryEquiv.neg ℝ
    apply MaxPair.pull (T := twins n k) g.toLinearEquiv.toLinearMap g.injective
      (fun z hz => show g z ∈ twins n k from
        (show g '' twins n k = twins n k from tNeg) ▸ mem_image_of_mem g hz)
      (mem_range_self a) (mem_range_self b)
    change MaxPair _ (-twin a) (-twin b)
    simpa only [← ha, ← hb, neg_neg]
  · exact ⟨LinearIsometryEquiv.refl ℝ _, by unfold Preserves; simp, posMove hlt s t h hp⟩

private theorem permValue (e : Equiv.Perm (Fin n)) (x y : HS n) :
    hsPerm e x = y ↔ ∀ i, y.val (e i) = x.val i := by
  constructor
  · rintro rfl i
    simp
  · intro h
    apply Subtype.ext
    apply PiLp.ext
    intro i
    simpa using (h (e.symm i)).symm

private theorem permTwo (x y : HS n) (hx : x ∈ twins n k) (hy : y ∈ twins n k)
    (i j r t : Fin n) (hi : x.val i = 1) (hj : x.val j = 0)
    (hr : y.val r = 1) (ht : y.val t = 0) :
    ∃ e, hsPerm e x = y ∧ e i = r ∧ e j = t := by
  obtain ⟨e,he⟩ := tMatch x hx y hy
  have eq := (permValue _ _ _).mp he
  have fixVal (a b : Fin n) (hab : y.val a = y.val b) (m : Fin n) :
      y.val (Equiv.swap a b m) = y.val m := by
    rw [Equiv.swap_apply_def]
    by_cases h : m = a
    · rw [if_pos h, h, hab]
    rw [if_neg h]
    by_cases h' : m = b
    · rw [if_pos h',h',hab]
    · rw [if_neg h']
  have hij : e j ≠ e i := fun h => by rw [← eq j,h,eq i,hi] at hj; norm_num at hj
  have hjr : e j ≠ r := fun h => by rw [← eq j,h,hr] at hj; norm_num at hj
  have hrt : r ≠ t := fun h => by rw [h,ht] at hr; norm_num at hr
  refine ⟨(e.trans (Equiv.swap (e i) r)).trans (Equiv.swap (e j) t),?_,?_,?_⟩
  · apply (permValue _ _ _).mpr
    intro m
    simp only [Equiv.trans_apply,fixVal (e j) t (by rw [eq,hj,ht]),
      fixVal (e i) r (by rw [eq,hi,hr]),eq]
  · simp [Equiv.swap_apply_def,hjr.symm,hrt]
  · simp [Equiv.swap_apply_def,hij,hjr]

private theorem presMem {S : Set E} {g : E ≃ₗᵢ[ℝ] E} (h : Preserves S g) {x : E}
    (hx : x ∈ S) : g x ∈ S := by
  exact (show g '' S = S from h) ▸ mem_image_of_mem g hx

private theorem tEdge (hlt : 2*k < n) (x y u v : HS n)
    (h : MaxPair (twins n k) x y) (h' : MaxPair (twins n k) u v) :
    ∃ g, Preserves (twins n k) g ∧ g x = u ∧ g y = v := by
  obtain ⟨b,hb,i,j,hi,hj,hd⟩ := orientEdge hlt h
  obtain ⟨c,hc,r,t,hr,ht,hf⟩ := orientEdge hlt h'
  obtain ⟨e,he,ei,ej⟩ := permTwo _ _ (presMem hb h.left_mem) (presMem hc h'.left_mem)
    i j r t hi hj hr ht
  have hy : hsPerm e (b y) = c v := by
    have eq := congrArg (hsPerm e) hd
    rw [map_sub,he,permAxis,ei,ej,← hf] at eq
    exact sub_right_inj.mp eq
  refine ⟨(b.trans (hsPerm e)).trans c.symm,
    preserves_trans (preserves_trans hb (tPerm e)) (preserves_symm hc),?_,?_⟩ <;>
    simp [he,hy]

private theorem tSpan (hk : 0 < k) (hlt : 2*k < n) :
    affineSpan ℝ (twins n k) = ⊤ := by
  have hn : 0 < n := by omega
  obtain ⟨s⟩ := twinExists hlt.le
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (posSet s).card by rwa [posSize])
  obtain ⟨j,hj⟩ := zeroSite s hlt
  have hi' := (isPos s i).mpr hi
  have hij : j ≠ i := fun h => by rw [h,hi'] at hj; norm_num at hj
  let W := (affineSpan ℝ (twins n k)).direction
  have hx : twin s ∈ twins n k := mem_range_self s
  apply affine_top_of_direction ⟨_,hx⟩
  have haxis (r t : Fin n) : hsAxis r t ∈ W := by
    by_cases hrt : r = t
    · subst t
      rw [show hsAxis r r = 0 from Subtype.ext (sub_self _)]
      exact W.zero_mem
    let a := Equiv.swap i r
    have hir : a j ≠ r := by
      rw [← show a i = r from Equiv.swap_apply_left _ _]
      exact a.injective.ne hij
    let e := a.trans (Equiv.swap (a j) t)
    have ei : e i = r := by
      change Equiv.swap (a j) t (a i) = r
      rw [show a i = r from Equiv.swap_apply_left _ _,Equiv.swap_apply_def,if_neg hir.symm,if_neg hrt]
    have ej : e j = t := Equiv.swap_apply_left _ _
    have hd := difference_mem (presMem (tPerm e) hx)
      (presMem (tPerm e) (presMem (tPerm (Equiv.swap i j)) hx))
    rw [← map_sub, swDiff,hi',hj,sub_zero,one_smul,permAxis,ei,ej] at hd
    exact hd
  let j : Fin n := ⟨0, hn⟩
  refine top_unique (fun x _ => ?_)
  have hx : ∑ i, x.val i = 0 := by
    have hz : sumCoord n x.val = 0 := x.property
    simpa only [sumCoord_apply] using hz
  have eq : (∑ i, x.val i • hsAxis i j) = x := by
    apply Subtype.ext
    apply PiLp.ext
    intro a
    let l := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin n => ℝ) a).comp (sumCoord n).ker.subtype
    change l (∑ i, x.val i • hsAxis i j) = x.val a
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ i, x.val i * (hsAxis i j).val a) = x.val a
    simp only [hsAxis_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
    simp [mul_ite]
  rw [← eq]
  exact Submodule.sum_mem W (fun i _ => W.smul_mem _ (haxis i j))

private theorem twinReal (d k : ℕ) (hk : 0 < k) (hlt : 2*k < d+1) :
    Realized d (twinCount (d+1) k) := by
  obtain ⟨s⟩ := twinExists hlt.le
  have h := realize_spec (hsIso d) (twin (n := d+1) (k := k)) twinInj
    ⟨‖twin s‖, by
      intro t
      obtain ⟨e,he⟩ := tMatch _ (show twin t ∈ twins (d+1) k from mem_range_self t)
        _ (mem_range_self s)
      rw [← he, LinearIsometryEquiv.norm_map]⟩
    (tSpan hk hlt)
    (by
      intro x hx y hy
      obtain ⟨e,he⟩ := tMatch x hx y hy
      exact ⟨hsPerm e,tPerm e,he⟩)
    (tEdge hlt)
  exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2.trans (twinCard _ _)⟩
end DoubleRing

/- B 型顶点恰有 k 个非零坐标，每个非零坐标可独立取正负 1。
未占满坐标时，翻转一个符号形成的线段有另一对顶点共享中点。 -/
section Signed
variable {n k : ℕ}

private theorem rigid {S : Set E} {x y : E} (h : MaxPair S x y)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (he : a+b = x+y) (hne : a ≠ x) : a = y := by
  obtain ⟨l,c,hbnd,hx,hy,hu⟩ := h.max
  have e := congrArg l he
  rw [map_add,map_add,hx,hy] at e
  exact (hu _ ha (by linarith [hbnd b hb, hbnd a ha])).resolve_left hne

private theorem pairIso {S : Set E} {x y : E} (h : MaxPair S x y)
    {g : E ≃ₗᵢ[ℝ] E} (hg : Preserves S g) : MaxPair S (g x) (g y) := by
  apply MaxPair.pull (T := S) g.symm.toLinearEquiv.toLinearMap g.symm.injective
    (fun _ hz => presMem (preserves_symm hg) hz) (presMem hg h.left_mem) (presMem hg h.right_mem)
  change MaxPair S (g.symm (g x)) (g.symm (g y))
  simpa

private def flips (P : Fin n → Prop) : EE n ≃ₗᵢ[ℝ] EE n := by
  classical
  exact LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if P i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private theorem flipYes {P : Fin n → Prop} {i} (hi : P i) (x : EE n) :
    flips P x i = -x i := by
  classical
  change (if P i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x i) = _
  rw [if_pos hi]
  rfl

private theorem flipNo {P : Fin n → Prop} {i} (hi : ¬ P i) (x : EE n) :
    flips P x i = x i := by
  classical
  change (if P i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ) (x i) = _
  rw [if_neg hi]
  rfl

private abbrev SignedIdx (n k : ℕ) := Σ s : HSIndex n k, ↥s.val → Bool

private def signed (s : SignedIdx n k) : EE n :=
  WithLp.toLp 2 (fun i => if h : i ∈ s.1.val then if s.2 ⟨i,h⟩ then 1 else -1 else 0)

private def suppAt (s : HSIndex n k) (x : EE n) : Prop :=
  ∀ i, |x i| = if i ∈ s.val then 1 else 0

private def sSet (n k : ℕ) := range (signed : SignedIdx n k → EE n)

private theorem suppSigned (s : SignedIdx n k) : suppAt s.1 (signed s) := by
  intro i
  simp only [signed, WithLp.ofLp_toLp]
  by_cases hi : i ∈ s.1.val
  · rw [dif_pos hi, if_pos hi]
    split <;> simp
  · rw [dif_neg hi, if_neg hi, abs_zero]

private theorem suppNe {s : HSIndex n k} {x : EE n} (h : suppAt s x) (i) :
    i ∈ s.val ↔ x i ≠ 0 := by
  have hi := h i
  by_cases hm : i ∈ s.val <;> simp [hm] at hi ⊢
  exact fun eq => by simp [eq] at hi
  exact hi

private theorem signedInj : Function.Injective (signed : SignedIdx n k → EE n) := by
  rintro ⟨s,f⟩ ⟨t,g⟩ h
  have he : s = t := by
    apply Subtype.ext
    ext i
    rw [show i ∈ s.val ↔ _ from suppNe (suppSigned ⟨s,f⟩) i,h]
    exact (suppNe (suppSigned ⟨t,g⟩) i).symm
  subst t
  have he' : f = g := by
    funext i
    have e := congrArg (fun z : EE n => z i.val) h
    simp [signed,i.property] at e
    cases hf : f i <;> cases hg : g i <;> simp_all <;> norm_num at e
  rw [he']

private theorem signedMem {s : HSIndex n k} {x : EE n} (h : suppAt s x) :
    x ∈ sSet n k := by
  refine ⟨⟨s, fun i => decide (x i.val = 1)⟩, ?_⟩
  apply PiLp.ext
  intro i
  have hi := h i
  by_cases hm : i ∈ s.val
  · rw [if_pos hm, abs_eq (by norm_num : (0:ℝ) ≤ 1)] at hi
    rcases hi with hi|hi <;> norm_num [signed,hm,hi]
  · rw [if_neg hm,abs_eq_zero] at hi
    simp [signed,hm,hi]

private theorem getSupp {x : EE n} (hx : x ∈ sSet n k) : ∃ s : HSIndex n k, suppAt s x := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a.1,suppSigned a⟩

private theorem signedCard (n k : ℕ) : Fintype.card (SignedIdx n k) = n.choose k * 2^k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,idx_card, Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  simp

private theorem flipPres (P : Fin n → Prop) : Preserves (sSet n k) (flips P) := by
  have h : MapsTo (flips P) (sSet n k) (sSet n k) := by
    intro x hx
    obtain ⟨s,hs⟩ := getSupp hx
    apply signedMem (s := s)
    intro i
    by_cases hi : P i
    · rw [flipYes hi, abs_neg, hs]
    · rw [flipNo hi,hs]
  exact Set.eq_of_subset_of_ncard_le h.image_subset
    (by rw [Set.ncard_image_of_injective _ (flips P).injective]) (Set.finite_range _)

private theorem sPerm (e : Equiv.Perm (Fin n)) : Preserves (sSet n k) (hsPermAmbient e) := by
  have h : MapsTo (hsPermAmbient e) (sSet n k) (sSet n k) := by
    intro x hx
    obtain ⟨s,hs⟩ := getSupp hx
    apply signedMem (s := hsIndexPerm e s)
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simpa [hsIndexPerm,hsIndex] using hs j
  exact Set.eq_of_subset_of_ncard_le h.image_subset
    (by rw [Set.ncard_image_of_injective _ (hsPermAmbient e).injective]) (Set.finite_range _)

private def mark (s : HSIndex n k) : EE n :=
  WithLp.toLp 2 fun i => if i ∈ s.val then 1 else 0

private theorem valMark (s : HSIndex n k) (i : Fin n) :
    mark s i = if i ∈ s.val then 1 else 0 := rfl

private theorem posMark (s : HSIndex n k) (i) : mark s i = 1 ↔ i ∈ s.val := by
  simp [valMark]
private theorem markMem (s : HSIndex n k) : mark s ∈ sSet n k := by
  apply signedMem (s := s)
  intro i
  rw [valMark]
  split <;> simp

private theorem normSign {x : EE n} {s : HSIndex n k} (h : suppAt s x) :
    flips (fun i => x i < 0) x = mark s := by
  apply PiLp.ext
  intro i
  rw [valMark, ← h i]
  by_cases hi : x i < 0
  · exact (flipYes (P := fun j => x j < 0) hi x).trans (abs_of_neg hi).symm
  · exact (flipNo (P := fun j => x j < 0) hi x).trans (abs_of_nonneg (le_of_not_gt hi)).symm

private theorem markPerm {s t : HSIndex n k} {e : Equiv.Perm (Fin n)}
    (h : ∀ i, i ∈ s.val ↔ e i ∈ t.val) : hsPermAmbient e (mark s) = mark t := by
  apply PiLp.ext
  intro i
  simp only [hsPermAmbient_apply,valMark,h,e.apply_symm_apply]

private theorem sVertex (x : EE n) (hx : x ∈ sSet n k) (y : EE n) (hy : y ∈ sSet n k) :
    ∃ g, Preserves (sSet n k) g ∧ g x = y := by
  obtain ⟨s,hs⟩ := getSupp hx
  obtain ⟨t,ht⟩ := getSupp hy
  obtain ⟨e,he,_⟩ := matching_perm s.val ∅ t.val ∅ (by rw [idx_card,idx_card]) rfl (by simp)
  let b := flips (fun i => x i < 0)
  let c := flips (fun i => y i < 0)
  refine ⟨(b.trans (hsPermAmbient e)).trans c.symm,
    preserves_trans (preserves_trans (flipPres _) (sPerm _)) (preserves_symm (flipPres _)), ?_⟩
  change c.symm (hsPermAmbient e (b x)) = y
  apply c.symm_apply_eq.mpr
  rw [show b x = _ from normSign hs,show c y = _ from normSign ht,markPerm he]

private def tog (i : Fin n) := flips (fun j => j = i)
private theorem togAt (x : EE n) (i j) : tog i x j = if j=i then -x j else x j := by
  by_cases h : j=i
  · rw [if_pos h]
    exact flipYes (P := fun l => l = i) h x
  · rw [if_neg h]
    exact flipNo (P := fun l => l = i) h x

private theorem opposite {x y : EE n} (h : MaxPair (sSet n k) x y)
    {i : Fin n} (hi : x i = 1) (hj : y i = -1) : tog i x = y := by
  refine rigid h (presMem (flipPres (fun j => j=i)) h.left_mem)
    (presMem (flipPres (fun j => j=i)) h.right_mem) ?_ ?_
  · apply PiLp.ext
    intro j
    change tog i x j + tog i y j = x j + y j
    by_cases hh : j=i
    · subst j; norm_num [togAt,hi,hj]
    · simp [togAt,hh]
  · intro eq
    have he := congrArg (fun z : EE n => z i) (show tog i x = x from eq)
    norm_num [togAt,hi] at he

private theorem noTog (hsmall : k < n) {s : HSIndex n k} {i : Fin n} (hi : mark s i = 1)
    (h : MaxPair (sSet n k) (mark s) (tog i (mark s))) : False := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.valᶜ.card by
    rw [Finset.card_compl,Fintype.card_fin,idx_card]; omega)
  have hz : mark s j = 0 := by rw [valMark,if_neg (Finset.mem_compl.mp hj)]
  have hij : i ≠ j := by rintro rfl; linarith
  let a := hsPermAmbient (Equiv.swap i j) (mark s)
  have ha : a ∈ sSet n k := presMem (sPerm _) h.left_mem
  have hai : a i = 0 := by simp [a,hz]
  have nn : a ≠ mark s := fun e => by rw [e,hi] at hai; norm_num at hai
  have he : a + tog j a = mark s + tog i (mark s) := by
    apply PiLp.ext
    intro l
    change a l + tog j a l = mark s l + tog i (mark s) l
    by_cases hli : l = i
    · subst l; simp [togAt,hij,hai]
    by_cases hlj : l = j
    · subst l; simp [togAt,hli,hz]
    simp [a,togAt,Equiv.swap_apply_def,hli,hlj]
  have eq := rigid h ha (presMem (flipPres (fun l => l=j)) ha) he nn
  rw [eq,togAt,if_pos rfl,hi] at hai
  norm_num at hai

private theorem markInter {s t : HSIndex n k} (h : MaxPair (sSet n k) (mark s) (mark t)) :
    (s.val ∩ t.val).card = k-1 := by
  have ne : s.val ≠ t.val := fun e => h.ne (congrArg mark (Subtype.ext e))
  obtain ⟨i,hi⟩ := Finset.sdiff_nonempty.mpr (show ¬ s.val ⊆ t.val from
    fun hs => ne (Finset.eq_of_subset_of_card_le hs (by rw [idx_card,idx_card])))
  obtain ⟨j,hj⟩ := Finset.sdiff_nonempty.mpr (show ¬ t.val ⊆ s.val from
    fun hs => ne.symm (Finset.eq_of_subset_of_card_le hs (by rw [idx_card,idx_card])))
  obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨hjt,hjs⟩ := Finset.mem_sdiff.mp hj
  let g := hsPermAmbient (Equiv.swap i j)
  have eq : g (mark s) + g (mark t) = mark s + mark t := by
    apply PiLp.ext
    intro l
    change g (mark s) l + g (mark t) l = mark s l + mark t l
    by_cases hi' : l=i
    · subst l; simp [g,valMark,his,hit,hjt,hjs]
    by_cases hj' : l=j
    · subst l; simp [g,valMark,his,hit,hjt,hjs]
    simp [g,Equiv.swap_apply_def,hi',hj']
  have he : g (mark s) = mark t := by
    refine rigid h (presMem (sPerm _) h.left_mem) (presMem (sPerm _) h.right_mem) eq ?_
    intro hn
    have eh := congrArg (fun z : EE n => z i) (show g (mark s) = mark s from hn)
    simp [g,valMark,his,hjs] at eh
  have hinter : s.val ∩ t.val = s.val.erase i := by
    ext l
    by_cases hi' : l=i
    · subst l; simp [hit]
    by_cases hj' : l=j
    · subst l; simp [hjs]
    have hl : l ∈ t.val ↔ l ∈ s.val := by
      rw [← posMark, ← posMark, ← he]
      simp [g,Equiv.swap_apply_def,hi',hj']
    simp [hl,hi']
  rw [hinter,Finset.card_erase_of_mem his,idx_card]

private theorem normalizeSmall (hsmall : k < n) {x y : EE n} (h : MaxPair (sSet n k) x y) :
    ∃ g, Preserves (sSet n k) g ∧ ∃ s t : HSIndex n k, g x = mark s ∧ g y = mark t ∧
      (s.val ∩ t.val).card = k-1 := by
  obtain ⟨s,hs⟩ := getSupp h.left_mem
  let b := flips (fun i => x i < 0)
  have hb : Preserves (sSet n k) b := flipPres _
  have h' := pairIso h hb
  have hx : b x = mark s := normSign hs
  rw [hx] at h'
  obtain ⟨t,ht⟩ := getSupp h'.right_mem
  let c := flips (fun i => b y i < 0)
  have hc : Preserves (sSet n k) c := flipPres _
  have hfix : c (mark s) = mark s := by
    apply PiLp.ext
    intro i
    by_cases hi : b y i < 0
    · have hl := ht i
      rw [abs_of_neg hi] at hl
      have hj : b y i = -1 := by split at hl <;> linarith
      have hz : i ∉ s.val := by
        intro hm
        have hm' := (posMark s i).mpr hm
        have eq := opposite h' hm' hj
        exact noTog hsmall hm' (eq.symm ▸ h')
      change flips (fun l => b y l < 0) _ _ = _
      rw [flipYes (P := fun l => b y l < 0) hi, valMark,if_neg hz,neg_zero]
    · exact flipNo (P := fun l => b y l < 0) hi _
  have hy : c (b y) = mark t := normSign ht
  refine ⟨b.trans c,preserves_trans hb hc,s,t,(congrArg c hx).trans hfix,hy,?_⟩
  have hh := pairIso h' hc
  rw [hfix,hy] at hh
  exact markInter hh

private def ones (n : ℕ) : EE n := WithLp.toLp 2 (fun _ => 1)
private theorem onesAt (i : Fin n) : ones n i = 1 := rfl

private theorem normalizeCube {x y : EE n} (h : MaxPair (sSet n n) x y) :
    ∃ g, Preserves (sSet n n) g ∧ g x = ones n ∧ ∃ i, g y = tog i (ones n) := by
  have hfull (z) (hz : z ∈ sSet n n) : ∀ i, |z i| = (1:ℝ) := by
    obtain ⟨s,hs⟩ := getSupp hz
    have he : s.val = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [idx_card,Finset.card_univ,Fintype.card_fin])
    intro i
    simpa [he] using hs i
  let g := flips (fun i => x i < 0)
  have hg : Preserves (sSet n n) g := flipPres _
  have he : g x = ones n := by
    apply PiLp.ext
    intro i
    rw [onesAt,← hfull x h.left_mem i]
    by_cases hi : x i < 0
    · exact (flipYes (P := fun j => x j < 0) hi x).trans (abs_of_neg hi).symm
    · exact (flipNo (P := fun j => x j < 0) hi x).trans (abs_of_nonneg (le_of_not_gt hi)).symm
  have h' := pairIso h hg
  rw [he] at h'
  have hn : ∃ i, g y i ≠ 1 := by
    by_contra! hh
    exact h'.ne (PiLp.ext (fun i => (hh i).symm))
  obtain ⟨i,hi⟩ := hn
  have hy := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (hfull _ h'.right_mem i)
  exact ⟨g,hg,he,i,(opposite h' (onesAt i) (hy.resolve_left hi)).symm⟩

private theorem sEdge (hk : k ≤ n) (x y u v : EE n)
    (h : MaxPair (sSet n k) x y) (h' : MaxPair (sSet n k) u v) :
    ∃ g, Preserves (sSet n k) g ∧ g x = u ∧ g y = v := by
  rcases hk.eq_or_lt with rfl|hsmall
  · obtain ⟨b,hb,hx,i,hy⟩ := normalizeCube h
    obtain ⟨c,hc,hu,j,hv⟩ := normalizeCube h'
    let e := Equiv.swap i j
    refine ⟨(b.trans (hsPermAmbient e)).trans c.symm,
      preserves_trans (preserves_trans hb (sPerm _)) (preserves_symm hc),?_,?_⟩
    · apply c.symm_apply_eq.mpr
      change hsPermAmbient e (b x) = c u
      rw [hx,hu]
      exact PiLp.ext (fun _ => rfl)
    · apply c.symm_apply_eq.mpr
      change hsPermAmbient e (b y) = c v
      rw [hy,hv]
      apply PiLp.ext
      intro r
      simp only [hsPermAmbient_apply,togAt,onesAt,Equiv.symm_apply_eq,
        show e i = j from Equiv.swap_apply_left _ _]
  · obtain ⟨b,hb,s,t,hx,hy,hi⟩ := normalizeSmall hsmall h
    obtain ⟨c,hc,r,w,hu,hv,hj⟩ := normalizeSmall hsmall h'
    obtain ⟨e,h₁,h₂⟩ := matching_perm s.val t.val r.val w.val
      (by rw [idx_card,idx_card]) (by rw [idx_card,idx_card]) (hi.trans hj.symm)
    refine ⟨(b.trans (hsPermAmbient e)).trans c.symm,
      preserves_trans (preserves_trans hb (sPerm _)) (preserves_symm hc),?_,?_⟩
    · apply c.symm_apply_eq.mpr
      change hsPermAmbient e (b x) = c u
      rw [hx,hu,markPerm h₁]
    · apply c.symm_apply_eq.mpr
      change hsPermAmbient e (b y) = c v
      rw [hy,hv,markPerm h₂]

private theorem fullAt {S : Set (EE n)} (hne : S.Nonempty)
    (h : ∀ i : Fin n, EuclideanSpace.single i 1 ∈ (affineSpan ℝ S).direction) :
    affineSpan ℝ S = ⊤ := by
  apply affine_top_of_direction hne
  apply top_unique
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simpa using h i

private theorem signedReal (n k : ℕ) (hk : 0 < k) (hle : k ≤ n) :
    Realized n (n.choose k * 2^k) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show k ≤ Finset.univ.card by simpa using hle)
  let s := hsIndex a ha
  have hx := markMem s
  have hs : affineSpan ℝ (sSet n k) = ⊤ := by
    apply fullAt ⟨_,hx⟩
    intro i
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < s.val.card by rw [idx_card]; exact hk)
    let y := hsPermAmbient (Equiv.swap i j) (mark s)
    have hy : y ∈ sSet n k := presMem (sPerm _) hx
    have hyi : y i = 1 := by simpa [y] using (posMark s j).mpr hj
    have hd : y - tog i y = (2:ℝ) • EuclideanSpace.single i 1 := by
      apply PiLp.ext
      intro l
      change y l - tog i y l = 2 * EuclideanSpace.single i (1:ℝ) l
      by_cases hl : l = i
      · subst l; norm_num [togAt,hyi]
      · simp [togAt,hl]
    apply (Submodule.smul_mem_iff _ (by norm_num : (2:ℝ) ≠ 0)).mp
    rw [← hd]
    exact difference_mem hy (presMem (flipPres _) hy)
  have h := realize_spec (LinearIsometryEquiv.refl ℝ (EE n)) (signed (n := n) (k := k))
    signedInj ⟨‖mark s‖,by
      intro t
      obtain ⟨g,hg,he⟩ := sVertex _ (mem_range_self t) _ hx
      rw [← he,LinearIsometryEquiv.norm_map]⟩ hs sVertex (sEdge hle)
  exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2.trans (signedCard n k)⟩
end Signed

/- 半立方体取负号数为偶数的所有符号向量。先把一端翻到全正，
再用两点和相等的判据证明另一端恰有两个负号。 -/
section Demi
variable {n : ℕ}

private abbrev Half (n : ℕ) := {s : Finset (Fin n) // s.card % 2 = 0}
private theorem parity (s t : Finset (Fin n)) :
    (symmDiff s t).card % 2 = (s.card + t.card) % 2 := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have h₁ := Finset.card_sdiff_add_card_inter s t
  have h₂ := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h₂
  omega

private theorem halfCard (n : ℕ) (hn : 3 ≤ n) : Fintype.card (Half n) = 2^(n-1) := by
  let a : Finset (Fin n) := {⟨0,by omega⟩}
  have ha : a.card = 1 := Finset.card_singleton _
  let e : Half n ≃ {s : Finset (Fin n) // ¬s.card % 2 = 0} :=
    { toFun := fun s => ⟨symmDiff a s.val,by rw [parity,ha]; have := s.property; omega⟩
      invFun := fun s => ⟨symmDiff a s.val,by rw [parity,ha]; have := s.property; omega⟩
      left_inv := fun s => Subtype.ext (symmDiff_symmDiff_cancel_left _ _)
      right_inv := fun s => Subtype.ext (symmDiff_symmDiff_cancel_left _ _) }
  have hh := Fintype.card_congr e
  rw [Fintype.card_subtype_compl,Fintype.card_finset,Fintype.card_fin] at hh
  have hp : 2^n = 2^(n-1)*2 := by
    conv => lhs; rw [show n = n-1+1 by omega, pow_succ]
  change Fintype.card (Half n) = 2^n - Fintype.card (Half n) at hh
  omega

private def signs (s : Finset (Fin n)) : EE n :=
  WithLp.toLp 2 (fun i => if i ∈ s then -1 else 1)
private theorem signAt (s : Finset (Fin n)) (i) :
    signs s i = if i ∈ s then -1 else 1 := rfl

private theorem signsInj : Function.Injective (signs (n := n)) := by
  intro s t he
  ext i
  have hv := congrArg (fun x : EE n => x i) he
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] <;> norm_num [signAt,hs,ht] at hv

private def halfSet (n : ℕ) := range (fun s : Half n => signs s.val)
private theorem signMem {s : Finset (Fin n)} (h : s.card % 2 = 0) : signs s ∈ halfSet n :=
  ⟨⟨s,h⟩,rfl⟩

private theorem flipSigns (s t : Finset (Fin n)) :
    flips (· ∈ s) (signs t) = signs (symmDiff s t) := by
  apply PiLp.ext
  intro i
  by_cases hi : i ∈ s
  · rw [flipYes (P := (· ∈ s)) hi]
    by_cases ht : i ∈ t <;> simp [signAt,Finset.mem_symmDiff,hi,ht]
  · rw [flipNo (P := (· ∈ s)) hi]
    simp [signAt,Finset.mem_symmDiff,hi]

private theorem halfFlip {s : Finset (Fin n)} (hs : s.card % 2 = 0) :
    Preserves (halfSet n) (flips (· ∈ s)) := by
  apply Set.eq_of_subset_of_ncard_le _ (by rw [Set.ncard_image_of_injective _ (flips _).injective])
    (show (halfSet n).Finite from Set.finite_range _)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  rw [flipSigns]
  exact signMem (by rw [parity]; have := t.property; omega)

private theorem halfPerm (e : Equiv.Perm (Fin n)) :
    Preserves (halfSet n) (hsPermAmbient e) := by
  apply Set.eq_of_subset_of_ncard_le _ (by rw [Set.ncard_image_of_injective _ (hsPermAmbient _).injective])
    (show (halfSet n).Finite from Set.finite_range _)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  have he : hsPermAmbient e (signs t.val) = signs (t.val.map e.toEmbedding) := by
    apply PiLp.ext
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp [signAt]
  rw [he]
  exact signMem (by rw [Finset.card_map]; exact t.property)

private theorem halfToBase (x : EE n) (hx : x ∈ halfSet n) :
    ∃ g, Preserves (halfSet n) g ∧ g x = signs ∅ := by
  obtain ⟨s,rfl⟩ := hx
  exact ⟨_,halfFlip s.property,by rw [flipSigns, symmDiff_self]; rfl⟩

private theorem halfVertex (x : EE n) (hx : x ∈ halfSet n) (y : EE n) (hy : y ∈ halfSet n) :
    ∃ g, Preserves (halfSet n) g ∧ g x = y := by
  obtain ⟨b,hb,he⟩ := halfToBase x hx
  obtain ⟨c,hc,hf⟩ := halfToBase y hy
  exact ⟨b.trans c.symm,preserves_trans hb (preserves_symm hc),
    c.symm_apply_eq.mpr (he.trans hf.symm)⟩

private theorem halfArc {x y : EE n} (h : MaxPair (halfSet n) x y) :
    ∃ g, Preserves (halfSet n) g ∧ g x = signs ∅ ∧
      ∃ s : Finset (Fin n), s.card = 2 ∧ g y = signs s := by
  obtain ⟨g,hg,hx⟩ := halfToBase x h.left_mem
  have he := pairIso h hg
  rw [hx] at he
  obtain ⟨s,hs⟩ := he.right_mem
  change signs s.val = g y at hs
  rw [← hs] at he
  have hn : s.val ≠ ∅ := fun e => he.ne (congrArg signs e.symm)
  obtain ⟨t,hsub,ht⟩ := Finset.exists_subset_card_eq (s := s.val) (n := 2)
    (by have := s.property; have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn); omega)
  have eq : signs t + signs (s.val \ t) = signs ∅ + signs s.val := by
    apply PiLp.ext
    intro i
    change signs t i + signs (s.val \ t) i = signs ∅ i + signs s.val i
    by_cases hi : i ∈ t
    · norm_num [signAt,hi,hsub hi]
    · simp [signAt,hi]
  have hdiff : (s.val \ t).card % 2 = 0 := by
    rw [Finset.card_sdiff_of_subset hsub,ht]
    have := s.property
    omega
  have ht' : signs t ≠ signs ∅ := fun hh => by rw [signsInj hh,Finset.card_empty] at ht; omega
  have e := rigid he (signMem (by rw [ht])) (signMem hdiff) eq ht'
  exact ⟨g,hg,hx,t,ht,hs.symm.trans e.symm⟩

private theorem halfEdge (x y u v : EE n) (h : MaxPair (halfSet n) x y)
    (h' : MaxPair (halfSet n) u v) :
    ∃ g, Preserves (halfSet n) g ∧ g x = u ∧ g y = v := by
  obtain ⟨b,hb,hx,s,hs,hy⟩ := halfArc h
  obtain ⟨c,hc,hu,t,ht,hv⟩ := halfArc h'
  obtain ⟨e,he,_⟩ := matching_perm s ∅ t ∅ (hs.trans ht.symm) rfl (by simp)
  refine ⟨(b.trans (hsPermAmbient e)).trans c.symm,
    preserves_trans (preserves_trans hb (halfPerm e)) (preserves_symm hc),?_,?_⟩
  · apply c.symm_apply_eq.mpr
    change hsPermAmbient e (b x) = c u
    rw [hx,hu]
    apply PiLp.ext
    intro i
    simp [signAt]
  · apply c.symm_apply_eq.mpr
    change hsPermAmbient e (b y) = c v
    rw [hy,hv]
    apply PiLp.ext
    intro i
    simp only [hsPermAmbient_apply,signAt,he,e.apply_symm_apply]

private theorem halfSpan (hn : 3 ≤ n) : affineSpan ℝ (halfSet n) = ⊤ := by
  have h0 : signs ∅ ∈ halfSet n := signMem rfl
  apply fullAt ⟨_,h0⟩
  intro i
  obtain ⟨j,_,hji⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset (Fin n))) (by simp; omega) i
  obtain ⟨r,hr⟩ := Finset.card_pos.mp
    (show 0 < ({i,j} : Finset (Fin n))ᶜ.card by
      rw [Finset.card_compl,Fintype.card_fin]
      have hc : ({i,j} : Finset (Fin n)).card = 2 := by simp [hji.symm]
      omega)
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  have pair (a b : Fin n) (hh : a ≠ b) : signs {a,b} ∈ halfSet n :=
    signMem (by simp [hh])
  have h := Submodule.add_mem _
    (difference_mem h0 (pair i j hji.symm))
    (difference_mem (pair j r (Ne.symm hr.2)) (pair i r (Ne.symm hr.1)))
  have he : signs ∅ - signs {i,j} + (signs {j,r} - signs {i,r}) =
      (4:ℝ) • EuclideanSpace.single i 1 := by
    apply PiLp.ext
    intro l
    change signs ∅ l - signs {i,j} l + (signs {j,r} l - signs {i,r} l) =
      4 * EuclideanSpace.single i (1:ℝ) l
    by_cases hli : l=i
    · subst l; norm_num [signAt,hji.symm,(Ne.symm hr.1)]
    by_cases hlj : l=j
    · subst l; norm_num [signAt,hli,(Ne.symm hr.2)]
    by_cases hlr : l=r
    · subst l; norm_num [signAt,hli,hlj]
    norm_num [signAt,hli,hlj,hlr]
  rw [he] at h
  exact (Submodule.smul_mem_iff _ (by norm_num : (4:ℝ) ≠ 0)).mp h

private theorem halfReal (n : ℕ) (hn : 3 ≤ n) : Realized n (2^(n-1)) := by
  let f := fun s : Half n => signs s.val
  have hf : Function.Injective f := signsInj.comp Subtype.val_injective
  have h := realize_spec (LinearIsometryEquiv.refl ℝ (EE n)) f hf
    ⟨‖signs (∅ : Finset (Fin n))‖,by
      intro t
      obtain ⟨g,_,he⟩ := halfToBase (f t) (mem_range_self t)
      rw [← he,LinearIsometryEquiv.norm_map]⟩ (halfSpan hn) halfVertex halfEdge
  exact ⟨_,h.1,h.2.1,h.2.2.1,h.2.2.2.trans (halfCard n hn)⟩
end Demi

private theorem twinFact {n k : ℕ} (h : 2*k ≤ n) :
    twinCount n k * (k.factorial * k.factorial * (n-2*k).factorial) = n.factorial := by
  have e := Nat.choose_mul_factorial_mul_factorial (show k ≤ n-k by omega)
  rw [show n-k-k = n-2*k by omega] at e
  unfold twinCount
  calc
    _ = n.choose k * k.factorial *
        ((n-k).choose k * k.factorial * (n-2*k).factorial) := by ring
    _ = _ := by rw [e, Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)]

private theorem twinDown (n k : ℕ) (h : n ≤ 3*k) (hb : 2*(k+1) ≤ n) :
    twinCount n (k+1) < twinCount n k := by
  let r := n - 2*(k+1)
  have er : n-2*k = r+2 := by dsimp [r]; omega
  have h₁ := twinFact (by omega : 2*k ≤ n)
  have h₂ := twinFact hb
  let D := k.factorial * k.factorial * (n-2*k).factorial
  let E := (k+1).factorial * (k+1).factorial * r.factorial
  have lt : D < E := by
    unfold D E
    rw [er, Nat.factorial_succ (r+1), Nat.factorial_succ r,Nat.factorial_succ k]
    have le : (r+2)*(r+1) < (k+1)*(k+1) := by
      have hr : r+2 ≤ k := by dsimp [r]; omega
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    have hp : 0 < k.factorial * k.factorial * r.factorial := by positivity
    convert Nat.mul_lt_mul_of_pos_left le hp using 1 <;> ring
  have hp : 0 < twinCount n (k+1) := by
    unfold twinCount
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have hh : twinCount n (k+1) * E = twinCount n k * D := h₂.trans h₁.symm
  by_contra! hc
  exact (Nat.mul_lt_mul_of_pos_left lt hp).not_ge (hh.trans_le (Nat.mul_le_mul_right _ hc))

private theorem twinAnti (n : ℕ) :
    StrictAntiOn (twinCount n) (Set.Icc ((n+2)/3) (n/2)) := by
  apply strictAntiOn_of_succ_lt Set.ordConnected_Icc
  intro k _ hk hn
  have lo := hk.1
  have hi : k+1 ≤ n/2 := hn.2
  apply twinDown <;> omega

private theorem twinBig (n k : ℕ) (hl : n ≤ 3*k) (hu : 2*k < n) :
    n.choose (n/2) < twinCount n k := by
  have hpos : 0 < n.choose (n/2) := Nat.choose_pos (by omega)
  rcases (show k ≤ n/2 by omega).eq_or_lt with he|he
  · rw [he, twinCount, show n - n/2 = n/2+1 by omega]
    have hs : (n/2+1).choose (n/2) = n/2+1 := by
      simp
    rw [hs]
    exact lt_mul_of_one_lt_right hpos (by omega)
  · have le : n.choose (n/2) ≤ twinCount n (n/2) :=
      Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
    exact lt_of_le_of_lt le (twinAnti n ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ he)

/- 取双标记计数的递减区间和有符号计数的递增区间。前者的 2 进赋值
至多为 2⌊log₂(d+1)⌋，后者严格超过此值。若顶点数为 r^m 且 d=2m，
则所有奇素数的赋值小于 m，2 的赋值小于 2m，于是 r 整除 2。 -/
section Counts
private theorem logSmall (d : ℕ) (hd : 17 ≤ d) : 4 * Nat.log 2 (d+1) < d := by
  have hpow (l : ℕ) (hl : 5 ≤ l) : 4*l + 1 < 2^l := by
    induction l,hl using Nat.le_induction with
    | base => norm_num
    | succ n hn ih => rw [pow_succ]; omega
  by_cases h : 5 ≤ Nat.log 2 (d+1)
  · have := hpow _ h
    have := Nat.pow_log_le_self 2 (show d+1 ≠ 0 by omega)
    omega
  · omega

private theorem smallFactor {p n d : ℕ} (hp : Nat.Prime p) (hn : 0 < n)
    (hb : n ≤ d+1) (k : ℕ) : (n.choose k).factorization p ≤ Nat.log 2 (d+1) := by
  refine Nat.factorization_choose_le_log.trans ?_
  by_contra! hl
  have h₁ : 2 ^ (Nat.log 2 (d+1) + 1) ≤ 2 ^ Nat.log p n :=
    Nat.pow_le_pow_right (by decide) hl
  have h₂ : 2 ^ Nat.log p n ≤ p ^ Nat.log p n := Nat.pow_le_pow_left hp.two_le _
  have h₃ := Nat.pow_log_le_self p hn.ne'
  have h₄ : d+1 < 2 ^ (Nat.log 2 (d+1) + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : d+1 ≠ 0)).mp (Nat.lt_succ_self _)
  omega

private theorem notPolygonPower {d N : ℕ}
    (h₂ : N.factorization 2 < d)
    (hodd : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → 2 * N.factorization p < d)
    (m r : ℕ) (hd : 2*m = d) (hr : 3 ≤ r) : N ≠ r^m := by
  intro e
  have div : r ∣ 2 := by
    apply (Nat.factorization_prime_le_iff_dvd (by omega : r ≠ 0) (by decide : (2:ℕ) ≠ 0)).mp
    intro p hp
    by_cases h : p = 2
    · subst p
      rw [Nat.prime_two.factorization_self]
      rw [e,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at h₂
      by_contra! h
      have := Nat.mul_le_mul_left m (show 2 ≤ r.factorization 2 by omega)
      omega
    · have hlt := hodd p hp h
      rw [e,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hlt
      by_contra! h'
      have := Nat.mul_le_mul_left m (show 1 ≤ r.factorization p by omega)
      omega
  have := Nat.le_of_dvd (by decide : (0:ℕ) < 2) div
  omega

private def signedCount (d k : ℕ) := d.choose k * 2^k

private theorem signedUp (d : ℕ) :
    StrictMonoOn (signedCount d) (Set.Icc 0 ((2*d+1)/3)) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
  intro k _ _ hk
  have h : k+1 ≤ (2*d+1)/3 := hk.2
  change signedCount d k < signedCount d (k+1)
  have hp : 0 < signedCount d k := Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  have eq : signedCount d (k+1) * (k+1) = signedCount d k * (2*(d-k)) := by
    unfold signedCount
    rw [pow_succ]
    calc
      _ = d.choose (k+1) * (k+1) * (2^k*2) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  by_contra! hn
  have hm := Nat.mul_le_mul_right (k+1) hn
  rw [eq] at hm
  exact (Nat.mul_lt_mul_of_pos_left (show k+1 < 2*(d-k) by omega) hp).not_ge hm

private theorem twinFactor {d k p : ℕ} (hp : Nat.Prime p) (hk : 2*k < d+1) :
    (twinCount (d+1) k).factorization p ≤ 2 * Nat.log 2 (d+1) := by
  have h₁ := smallFactor hp (by omega : 0 < d+1) (le_refl _) k
  have h₂ := smallFactor (d := d) hp (by omega : 0 < d+1-k) (by omega) k
  rw [twinCount, Nat.factorization_mul (Nat.choose_pos (by omega)).ne'
    (Nat.choose_pos (by omega)).ne', Finsupp.add_apply]
  omega

private theorem signedFactor {d k : ℕ} (hk : k ≤ d) (p : ℕ) :
    (signedCount d k).factorization p =
      (d.choose k).factorization p + (if 2 = p then k else 0) := by
  rw [signedCount, Nat.factorization_mul (Nat.choose_pos hk).ne' (by positivity),
    Finsupp.add_apply,Nat.factorization_pow,Nat.prime_two.factorization,Finsupp.smul_apply,
    smul_eq_mul,Finsupp.single_apply]
  split <;> simp

private theorem additional (d : ℕ) (hd : 17 ≤ d) : ∃ counts : Finset ℕ,
    counts.card = (d / 2 - d / 3) + ((2*d + 1) / 3 - 2 * Nat.log 2 (d+1)) ∧
      ∀ N ∈ counts, Realized d N ∧ (∀ k : ℕ, N ≠ (d+1).choose k) ∧
        (∀ m r : ℕ, 2*m = d → 3 ≤ r → N ≠ r^m) := by
  let A := Finset.Icc ((d+3)/3) (d/2)
  let B := Finset.Icc (2 * Nat.log 2 (d+1) + 1) ((2*d+1)/3)
  have hL := logSmall d hd
  have hA {k} (h : k ∈ A) : d+1 ≤ 3*k ∧ 2*k < d+1 := by
    have h' := Finset.mem_Icc.mp h
    omega
  have hB {k} (h : k ∈ B) : 2 * Nat.log 2 (d+1) < k ∧ k ≤ (2*d+1)/3 :=
    Finset.mem_Icc.mp h
  have iA : Set.InjOn (twinCount (d+1)) (A : Set ℕ) := by
    intro k hk j hj h
    have hk' := hA hk
    have hj' := hA hj
    exact (twinAnti (d+1)).injOn ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ h
  have iB : Set.InjOn (signedCount d) (B : Set ℕ) := by
    intro k hk j hj h
    exact (signedUp d).injOn ⟨Nat.zero_le _,(hB hk).2⟩ ⟨Nat.zero_le _,(hB hj).2⟩ h
  have large {k} (h : k ∈ B) :
      2 * Nat.log 2 (d+1) < (signedCount d k).factorization 2 := by
    have hh := hB h
    rw [signedFactor (by omega) 2,if_pos rfl]
    omega
  have disj : Disjoint (A.image (twinCount (d+1))) (B.image (signedCount d)) := by
    rw [Finset.disjoint_left]
    intro N h₁ h₂
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h₂
    have ha := twinFactor Nat.prime_two (hA hi).2
    rw [← he] at ha
    exact (large hj).not_ge ha
  refine ⟨A.image (twinCount (d+1)) ∪ B.image (signedCount d), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint disj,Finset.card_image_of_injOn iA,
        Finset.card_image_of_injOn iB]
    unfold A B
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  intro N hN
  rcases Finset.mem_union.mp hN with ha|hb
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hl,hu⟩ := hA hk
    refine ⟨twinReal d k (by omega) hu,fun r =>
      ((Nat.choose_le_middle r (d+1)).trans_lt (twinBig (d+1) k hl hu)).ne.symm, ?_⟩
    apply notPolygonPower (d := d)
    · have := twinFactor Nat.prime_two hu
      omega
    · intro p hp _
      have := twinFactor hp hu
      omega
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hl,hu⟩ := hB hk
    have hkn : k ≤ d := by omega
    refine ⟨signedReal d k (by omega) hkn, ?_, ?_⟩
    · intro r he
      have hh := large hk
      rw [he] at hh
      have := smallFactor (d := d) Nat.prime_two (by omega : 0 < d+1) le_rfl r
      omega
    · apply notPolygonPower (d := d)
      · rw [signedFactor hkn,if_pos rfl]
        have := smallFactor (d := d) Nat.prime_two (by omega : 0 < d) (by omega) k
        omega
      · intro p hp hn
        rw [signedFactor hkn,if_neg hn.symm]
        have := smallFactor (d := d) hp (by omega : 0 < d) (by omega) k
        omega
end Counts

end
end Poly307165

open Poly307165 OMA.S_mo_307165_c2

theorem OMA.solution : type_of% @OMA.S_mo_307165_c2.main := by
  refine ⟨construction, ?_, additional, second_half⟩
  intro d hd
  refine ⟨singleReal d, twinReal d, signedReal d, halfReal d, ?_, ?_, twinBig (d+1)⟩
  · apply strictMonoOn_of_lt_succ Set.ordConnected_Icc
    intro k _ _ hk
    have hi : k+1 ≤ (d+1)/2 := hk.2
    exact choose_step _ _ (by omega)
  · intro k hk j hj hlt
    simp only [Set.mem_ofPred_eq] at hk hj
    exact twinAnti (d+1) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hlt
