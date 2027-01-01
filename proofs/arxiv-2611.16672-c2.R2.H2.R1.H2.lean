import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1

-- Credit: @Qwert-ly

/-!
# A separating affine map for two simplices

Take the differences from a common vertex with opposite signs on the two
faces. Their convex hull misses the direction space of the common face.
Indeed, a difference in that space could be cancelled by mixing in two
points of the common face. The resulting equal points would still carry
positive total barycentric weight on the unshared vertices.

Strong separation from the subspace gives a linear functional vanishing
on it. Translation and rescaling give the required distance bounds.
-/

open OMA.S_arxiv_2611_16672_c2

section

open Classical

variable {n : ℕ} {K : OMA.S_arxiv_2611_16672_c2.Complex n}
variable {s t : Finset (Space n)} {a : Space n}

private lemma affineMix (f : Space n →ᵃ[ℝ] ℝ) (x y : Space n)
    {p q : ℝ} (h : p + q = 1) :
    f (p • x + q • y) = p * f x + q * f y := by
  have e : 1 - q = p := by linarith
  simpa only [AffineMap.lineMap_apply_module, smul_eq_mul, e] using f.apply_lineMap x y q

-- Sum the coordinates of the vertices of s outside t.
private lemma faceHeight (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    ∃ f : Space n →ᵃ[ℝ] ℝ, (∀ x ∈ hull s ∩ hull t, f x = 0) ∧
      ∀ i ∈ s \ t, f i = 1 := by
  obtain ⟨T, sub, ind, span⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top (s := (s : Set (Space n))) (K.indep hs)
  let b : AffineBasis T ℝ (Space n) :=
    ⟨Subtype.val, ind, by rw [Subtype.range_coe]; exact span⟩
  let d (i : Space n) : Space n →ᵃ[ℝ] ℝ :=
    if h : i ∈ s then b.coord ⟨i, sub h⟩ else 0
  let f := ∑ i ∈ s \ t, d i
  have eval (x : Space n) : f x = ∑ i ∈ s \ t, d i x := by
    let ev : (Space n →ᵃ[ℝ] ℝ) →+ ℝ :=
      { toFun := fun g => g x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact map_sum ev d (s \ t)
  have off (x : Space n) (hx : x ∈ s) (i : Space n) (hi : i ∈ s \ t)
      (hne : i ≠ x) : d i x = 0 := by
    have h := (Finset.mem_sdiff.mp hi).1
    rw [show d i = b.coord ⟨i, sub h⟩ from dif_pos h]
    exact b.coord_apply_ne (i := ⟨i, sub h⟩) (j := ⟨x, sub hx⟩)
      (fun e => hne (congrArg Subtype.val e))
  refine ⟨f, ?_, ?_⟩
  · have zero : Convex ℝ {x | f x = 0} := by
      intro x hx y hy p q _ _ hpq
      change f x = 0 at hx
      change f y = 0 at hy
      change f (p • x + q • y) = 0
      rw [affineMix f x y hpq, hx, hy, mul_zero, mul_zero, add_zero]
    have subzero : (s : Set (Space n)) ∩ (t : Set (Space n)) ⊆ {x | f x = 0} := by
      intro x hx
      change f x = 0
      rw [eval]
      exact Finset.sum_eq_zero fun i hi =>
        off x hx.1 i hi (fun e => (Finset.mem_sdiff.mp hi).2 (e.symm ▸ hx.2))
    intro x hx
    exact convexHull_min subzero zero (K.inter_subset_convexHull hs ht hx)
  · intro i hi
    have h := (Finset.mem_sdiff.mp hi).1
    rw [eval, Finset.sum_eq_single_of_mem (f := fun j => d j i) i hi (off i h)]
    rw [show d i = b.coord ⟨i, sub h⟩ from dif_pos h]
    exact b.coord_apply_eq ⟨i, sub h⟩

-- Positive multiples of differences of points of a convex set form a subspace.
private lemma spanDifference {C : Set (Space n)} (hc : Convex ℝ C) (ha : a ∈ C)
    {z : Space n} (hz : z ∈ Submodule.span ℝ ((fun x => x - a) '' C)) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ C, ∃ v ∈ C, z = r • (u - v) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨1, one_pos, x, hx, a, ha, (one_smul ℝ _).symm⟩
  | zero => exact ⟨1, one_pos, a, ha, a, ha, by simp⟩
  | add z w _ _ iz iw =>
    obtain ⟨r, hr, x, hx, y, hy, ez⟩ := iz
    obtain ⟨q, hq, u, hu, v, hv, ew⟩ := iw
    have h := add_pos hr hq
    have e : r / (r + q) + q / (r + q) = 1 := by rw [← add_div, div_self h.ne']
    have hp := (div_pos hr h).le
    have ht := (div_pos hq h).le
    refine ⟨r + q, h, _, hc hx hu hp ht e, _, hc hy hv hp ht e, ?_⟩
    rw [ez, ew]
    simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h.ne']
    abel
  | smul c z _ iz =>
    obtain ⟨r, hr, u, hu, v, hv, ez⟩ := iz
    rcases lt_trichotomy c 0 with h | rfl | h
    · refine ⟨-(c * r), neg_pos.mpr (mul_neg_of_neg_of_pos h hr), v, hv, u, hu, ?_⟩
      rw [ez, smul_smul, neg_smul, ← smul_neg, neg_sub]
    · exact ⟨1, one_pos, a, ha, a, ha, by simp⟩
    · exact ⟨c * r, mul_pos h hr, u, hu, v, hv, by rw [ez, smul_smul]⟩

private def signedVertices (s t : Finset (Space n)) (a : Space n) : Set (Space n) :=
  ((fun i => i - a) '' (↑(s \ t) : Set (Space n))) ∪
    ((fun j => a - j) '' (↑(t \ s) : Set (Space n)))

-- Each signed generator has a representation with total height one.
-- This constraint is preserved by taking convex combinations.
private lemma signedRepresentation (ha : a ∈ hull s ∩ hull t)
    (f g : Space n →ᵃ[ℝ] ℝ) (fa : f a = 0) (ga : g a = 0)
    (fs : ∀ i ∈ s \ t, f i = 1) (gt : ∀ j ∈ t \ s, g j = 1)
    {z : Space n} (hz : z ∈ convexHull ℝ (signedVertices s t a)) :
    ∃ x ∈ hull s, ∃ y ∈ hull t, z = x - y ∧ f x + g y = 1 := by
  let D : Set (Space n) :=
    {w | ∃ x ∈ hull s, ∃ y ∈ hull t, w = x - y ∧ f x + g y = 1}
  have sub : signedVertices s t a ⊆ D := by
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · change i ∈ s \ t at hi
      exact ⟨i, subset_convexHull ℝ _ (Finset.mem_sdiff.mp hi).1, a, ha.2, rfl,
        by rw [fs i hi, ga, add_zero]⟩
    · change j ∈ t \ s at hj
      exact ⟨a, ha.1, j, subset_convexHull ℝ _ (Finset.mem_sdiff.mp hj).1, rfl,
        by rw [fa, gt j hj, zero_add]⟩
  have cv : Convex ℝ D := by
    intro z hz w hw p q hp hq hpq
    obtain ⟨x, hx, y, hy, ez, hxy⟩ := hz
    obtain ⟨u, hu, v, hv, ew, huv⟩ := hw
    have cs : Convex ℝ (hull s) := convex_convexHull ℝ _
    have ct : Convex ℝ (hull t) := convex_convexHull ℝ _
    refine ⟨_, cs hx hu hp hq hpq, _, ct hy hv hp hq hpq, ?_, ?_⟩
    · rw [ez, ew, smul_sub, smul_sub]
      abel
    · rw [affineMix f x u hpq, affineMix g y v hpq]
      linear_combination p * hxy + q * huv + hpq
  exact convexHull_min sub cv hz

private lemma signedDisjoint (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (ha : a ∈ hull s ∩ hull t) :
    Disjoint (↑(Submodule.span ℝ ((fun x => x - a) '' (hull s ∩ hull t))) : Set (Space n))
      (convexHull ℝ (signedVertices s t a)) := by
  obtain ⟨f, f0, fs⟩ := faceHeight hs ht
  obtain ⟨g, g0, gt⟩ := faceHeight ht hs
  have cs : Convex ℝ (hull s) := convex_convexHull ℝ _
  have ct : Convex ℝ (hull t) := convex_convexHull ℝ _
  refine Set.disjoint_left.mpr ?_
  intro z hz hD
  obtain ⟨x, hx, y, hy, ez, hxy⟩ :=
    signedRepresentation ha f g (f0 a ha) (g0 a ⟨ha.2, ha.1⟩) fs gt hD
  obtain ⟨r, hr, u, hu, v, hv, er⟩ := spanDifference (cs.inter ct) ha hz
  let p := 1 / (1 + r)
  let q := r / (1 + r)
  have h := add_pos one_pos hr
  have hp : 0 < p := div_pos one_pos h
  have hq : 0 < q := div_pos hr h
  have hpq : p + q = 1 := by unfold p q; rw [← add_div, div_self h.ne']
  have pr : p * r = q := by unfold p q; rw [div_mul_eq_mul_div, one_mul]
  have same : p • x + q • v = p • y + q • u := by
    calc
      _ = p • (x - y) + p • y + q • v := by rw [smul_sub, sub_add_cancel]
      _ = _ := by rw [← ez, er, smul_smul, pr, smul_sub]; abel
  have left := cs hx hv.1 hp.le hq.le hpq
  have right := ct hy hu.2 hp.le hq.le hpq
  have fx := f0 (p • x + q • v) ⟨left, same.symm ▸ right⟩
  have gy := g0 (p • y + q • u) ⟨right, same ▸ left⟩
  rw [affineMix f x v hpq, f0 v hv, mul_zero, add_zero] at fx
  rw [affineMix g y u hpq, g0 u ⟨hu.2, hu.1⟩, mul_zero, add_zero] at gy
  rw [(mul_eq_zero.mp fx).resolve_left hp.ne', (mul_eq_zero.mp gy).resolve_left hp.ne',
    add_zero] at hxy
  exact zero_ne_one hxy

private lemma separateSubspace (W : Submodule ℝ (Space n)) {G : Set (Space n)}
    (fin : G.Finite) (disj : Disjoint (W : Set (Space n)) (convexHull ℝ G)) :
    ∃ (f : Space n →ₗ[ℝ] ℝ) (c : ℝ), 0 < c ∧
      (∀ z ∈ W, f z = 0) ∧ ∀ z ∈ G, c < f z := by
  obtain ⟨f, u, v, low, gap, high⟩ :=
    geometric_hahn_banach_closed_compact W.convex W.closed_of_finiteDimensional
      (convex_convexHull ℝ G) (fin.isCompact_convexHull ℝ) disj
  have hu := low 0 W.zero_mem
  rw [map_zero] at hu
  refine ⟨f.toLinearMap, v, hu.trans gap, ?_, fun z hz => high z (subset_convexHull ℝ G hz)⟩
  intro z hz
  change f z = 0
  by_contra h
  have he := low _ (W.smul_mem (u / f z) hz)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at he
  exact lt_irrefl _ he

end

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1.H2 := by
  classical
  intro n K s hs t ht a ha
  by_cases sub : s ⊆ t
  · refine ⟨0, ?_, fun _ _ => le_rfl⟩
    intro i hi
    simp only [if_pos (sub hi), AffineMap.coe_zero, Pi.zero_apply]
  obtain ⟨has, hat⟩ := Finset.mem_inter.mp ha
  have base : a ∈ hull s ∩ hull t :=
    ⟨subset_convexHull ℝ _ has, subset_convexHull ℝ _ hat⟩
  let W := Submodule.span ℝ ((fun x => x - a) '' (hull s ∩ hull t))
  have fin : (signedVertices s t a).Finite :=
    ((s \ t).finite_toSet.image (fun i => i - a)).union
      ((t \ s).finite_toSet.image (fun j => a - j))
  obtain ⟨f, c, hc, zero, high⟩ := separateSubspace W fin (signedDisjoint hs ht base)
  obtain ⟨b, _, hb⟩ := s.exists_max_image (fun i => dist i a) ⟨a, has⟩
  let M := dist b a / c
  have hM : 0 ≤ M := div_nonneg dist_nonneg hc.le
  let l := M • (f.toAffineMap - AffineMap.const ℝ (Space n) (f a))
  have value (x : Space n) : l x = M * f (x - a) := by
    change M * (f x - f a) = M * f (x - a)
    rw [map_sub]
  have common (x : Space n) (hx : x ∈ s) (hy : x ∈ t) : l x = 0 := by
    have mem : x ∈ hull s ∩ hull t :=
      ⟨subset_convexHull ℝ _ hx, subset_convexHull ℝ _ hy⟩
    have hw : x - a ∈ W := Submodule.subset_span ⟨x, mem, rfl⟩
    rw [value, zero _ hw, mul_zero]
  refine ⟨l, ?_, ?_⟩
  · intro i hi
    by_cases hit : i ∈ t
    · rw [if_pos hit]
      exact common i hi hit
    rw [if_neg hit, value]
    have h := high (i - a) (Or.inl ⟨i, Finset.mem_sdiff.mpr ⟨hi, hit⟩, rfl⟩)
    calc
      dist i a ≤ dist b a := hb i hi
      _ = M * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ M * f (i - a) := mul_le_mul_of_nonneg_left h.le hM
  · intro j hj
    by_cases hjs : j ∈ s
    · exact (common j hjs hj).le
    have h := high (a - j) (Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjs⟩, rfl⟩)
    rw [value, ← neg_sub a j, map_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hM (neg_nonpos.mpr (hc.trans h).le)
