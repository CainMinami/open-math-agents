import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

/-!
# Scaled barycentric coordinates

At each vertex use the differences to all other vertices as a basis of the
direction space. Project onto this space before taking the sum of coordinates.
The resulting affine tests recover the weights of every affine combination.
A positive rescaling bounds their Lipschitz constants in the maximum norm.
-/

namespace OMA

open Set Filter Module Topology
open scoped Classical
open OMA.S_arxiv_2611_16672_c2
open Geometry.SimplicialComplex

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

-- A small negative parameter on the line towards i still lies in the hull.
private theorem interiorPositive {g : Space n →ᵃ[ℝ] ℝ} (hi : i ∈ q)
    (hone : g i = 1) (hn : ∀ y ∈ hull q, 0 ≤ g y)
    (hx : x ∈ intrinsicInterior ℝ (hull q)) : 0 < g x := by
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  have hi' : i ∈ affineSpan ℝ (hull q) :=
    subset_affineSpan ℝ _ (subset_convexHull ℝ (q : Set (Space n)) hi)
  let path : ℝ → affineSpan ℝ (hull q) :=
    fun t => ⟨AffineMap.lineMap y.val i t, AffineMap.lineMap_mem t y.property hi'⟩
  have hc : Continuous path :=
    (AffineMap.lineMap y.val i : ℝ →ᵃ[ℝ] Space n).continuous_of_finiteDimensional.subtype_mk
      (fun t => AffineMap.lineMap_mem t y.property hi')
  have h0 : path 0 = y := Subtype.ext (AffineMap.lineMap_apply_zero (k := ℝ) y.val i)
  have hlim : Tendsto path (𝓝[<] (0 : ℝ)) (𝓝 y) := by
    have h : Tendsto path (𝓝 (0 : ℝ)) (𝓝 (path 0)) := hc.continuousAt
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hy' : ∀ᶠ z in 𝓝 y, z.val ∈ hull q := mem_interior_iff_mem_nhds.mp hy
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), (path t).val ∈ hull q := hlim.eventually hy'
  have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, ht0⟩ := (hev.and hneg).exists
  have h := hn _ ht
  change 0 ≤ g (AffineMap.lineMap y.val i t) at h
  rw [AffineMap.apply_lineMap, hone, AffineMap.lineMap_apply_ring, mul_one] at h
  apply lt_of_not_ge
  intro hle
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (ht0.le.trans zero_le_one)
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ht1 hle) ht0).not_ge h

private theorem interiorTest {g : Space n → Space n →ᵃ[ℝ] ℝ}
    (hg : ∀ i ∈ q, vertexValues q i (g i)) (hx : x ∈ affineSpan ℝ (q : Set (Space n))) :
    x ∈ intrinsicInterior ℝ (hull q) ↔ ∀ i ∈ q, 0 < g i x := by
  have hspan : affineSpan ℝ (hull q) = affineSpan ℝ (q : Set (Space n)) :=
    affineSpan_convexHull _
  constructor
  · intro h i hi
    refine interiorPositive hi (hg i hi).1 ?_ h
    intro y hy
    have hy' : y ∈ affineSpan ℝ (q : Set (Space n)) := by
      rw [← hspan]
      exact subset_affineSpan ℝ _ hy
    exact (hullTest hg hy').mp hy i hi
  · intro h
    let y : affineSpan ℝ (hull q) := ⟨x, hspan.symm ▸ hx⟩
    refine mem_intrinsicInterior.mpr ⟨y, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    have he : ∀ᶠ z in 𝓝 y, ∀ i ∈ q, 0 < g i z.val := by
      refine (eventually_all_finset q).mpr ?_
      intro i hi
      have hc : Continuous (fun z : affineSpan ℝ (hull q) => g i z.val) :=
        (g i).continuous_of_finiteDimensional.comp continuous_subtype_val
      exact (hc.tendsto y).eventually (eventually_gt_nhds (h i hi : 0 < g i y.val))
    filter_upwards [he] with z hz
    have hz' : z.val ∈ affineSpan ℝ (q : Set (Space n)) := by
      rw [← hspan]
      exact z.property
    exact (hullTest hg hz').mpr fun i hi => (hz i hi).le

private theorem subfacePositive {K : OMA.S_arxiv_2611_16672_c2.Complex n}
    {g : Space n →ᵃ[ℝ] ℝ} (hg : vertexValues q i g) (hs : s ∈ K.faces)
    (hsq : s ⊆ q) (hi : i ∈ s)
    (hx : x ∈ hull s \ {z | ∃ t ∈ K.faces, t ⊂ s ∧ z ∈ hull t}) : 0 < g x := by
  have hx' : x ∈ convexHull ℝ (s : Set (Space n)) := hx.1
  obtain ⟨w, hw, hsum, he⟩ := Finset.mem_convexHull'.mp hx'
  rw [weightAt hg hsq hi hsum he]
  refine (hw i hi).lt_of_ne ?_
  intro h
  have hs' : ∑ j ∈ s.erase i, w j = 1 := (s.sum_erase (f := w) h.symm).trans hsum
  have he' : ∑ j ∈ s.erase i, w j • j = x :=
    (s.sum_erase (f := fun j => w j • j) (a := i) (by rw [← h, zero_smul])).trans he
  have hne : (s.erase i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hs'
    exact zero_ne_one hs'
  refine hx.2 ⟨s.erase i, down_closed hs (Finset.erase_subset i s) hne,
    Finset.erase_ssubset hi, ?_⟩
  change x ∈ convexHull ℝ (↑(s.erase i) : Set (Space n))
  exact Finset.mem_convexHull'.mpr
    ⟨w, fun j hj => hw j (Finset.mem_of_mem_erase hj), hs', he'⟩

private noncomputable def coordBound (g : Space n →ᵃ[ℝ] ℝ) : ℝ :=
  1 + ∑ k : Fin n, |g.linear (Pi.single k 1)|

private theorem coordBound_pos (g : Space n →ᵃ[ℝ] ℝ) : 0 < coordBound g :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem linearEstimate (g : Space n →ᵃ[ℝ] ℝ) (v : Space n) :
    |g.linear v| ≤ coordBound g * ‖v‖ := by
  have hv : (∑ k : Fin n, v k • (Pi.single k 1 : Space n)) = v := by
    funext j
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.sum_apply]
    exact Fintype.sum_pi_single j v
  calc
    |g.linear v| = |∑ k : Fin n, v k * g.linear (Pi.single k 1)| := by
      conv_lhs => rw [← hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ ≤ ∑ k : Fin n, |v k * g.linear (Pi.single k 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin n, |g.linear (Pi.single k 1)| * ‖v‖ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk : |v k| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mp le_rfl k
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ ≤ coordBound g * ‖v‖ := by
      rw [← Finset.sum_mul, coordBound, add_mul, one_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)

private noncomputable def scaledCoord (g : Space n →ᵃ[ℝ] ℝ) : Space n →ᵃ[ℝ] ℝ :=
  (coordBound g)⁻¹ • g

private theorem scaledCoord_apply (g : Space n →ᵃ[ℝ] ℝ) (y : Space n) :
    scaledCoord g y = (coordBound g)⁻¹ * g y := rfl

private theorem scaledCoord_nonneg (g : Space n →ᵃ[ℝ] ℝ) (y : Space n) :
    0 ≤ scaledCoord g y ↔ 0 ≤ g y :=
  mul_nonneg_iff_of_pos_left (inv_pos.mpr (coordBound_pos g))

private theorem scaledCoord_pos (g : Space n →ᵃ[ℝ] ℝ) (y : Space n) :
    0 < scaledCoord g y ↔ 0 < g y :=
  mul_pos_iff_of_pos_left (inv_pos.mpr (coordBound_pos g))

private theorem scaledCoord_dist (g : Space n →ᵃ[ℝ] ℝ) (x y : Space n) :
    dist (scaledCoord g x) (scaledCoord g y) ≤ dist x y := by
  have hxy : g.linear (x - y) = g x - g y := g.linearMap_vsub x y
  rw [Real.dist_eq, scaledCoord_apply, scaledCoord_apply, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (coordBound_pos g)), inv_mul_le_iff₀ (coordBound_pos g),
    ← hxy, dist_eq_norm]
  exact linearEstimate g (x - y)

private theorem solution_aux : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n K
  have hex : ∀ (q : Finset (Space n)) (i : Space n), ∃ g : Space n →ᵃ[ℝ] ℝ,
      q ∈ K.faces → i ∈ q → vertexValues q i g := by
    intro q i
    by_cases h : q ∈ K.faces ∧ i ∈ q
    · obtain ⟨g, hg⟩ := faceCoordinate h.1 h.2
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨0, fun hq hi => (h ⟨hq, hi⟩).elim⟩
  choose g hg using hex
  refine ⟨fun q i => scaledCoord (g q i), ?_⟩
  intro q hq
  have hv : ∀ i ∈ q, vertexValues q i (g q i) := fun i hi => hg q i hq hi
  refine ⟨fun i _ => scaledCoord_dist (g q i), ?_, ?_⟩
  · intro x hx
    simp only [scaledCoord_nonneg, scaledCoord_pos]
    exact ⟨hullTest hv hx, interiorTest hv hx⟩
  · intro s hs hsq
    constructor
    · intro i hi his z hz
      have he : Set.EqOn (g q i) (AffineMap.const ℝ (Space n) (0 : ℝ))
          (s : Set (Space n)) := by
        intro j hj
        exact (hv i hi).2 j (hsq hj) (fun h => his (h ▸ (show j ∈ s from hj)))
      have hz0 : g q i z = 0 := AffineMap.eqOn_affineSpan he hz
      rw [scaledCoord_apply, hz0, mul_zero]
    · intro i hi z hz
      exact (scaledCoord_pos _ _).mpr (subfacePositive (hv i (hsq hi)) hs hsq hi hz)

end OMA

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 := OMA.solution_aux
