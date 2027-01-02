import OMAReductions.R_Borsuk_borsuk_conjecture_four_R3

/-
Reduction Borsuk.borsuk_conjecture.four.R3.H2.R2 of step Borsuk.borsuk_conjecture.four.R3.H2:
Geometric symmetry, tight-frame circumradius, and orthonormal thin-slab/tube reduction of
Borsuk's Conjecture in dimension 4 for unit-diameter sets (`Metric.ediam s = 1`).

Unconditionally proved in this reduction:
  1. Extended-diameter vs real-diameter bridge (`diam_pos_of_nontrivial`,
     `ediam_lt_of_forall_dist_le`, `hasBorsukCover_of_dist_le`).
  2. Complete closure inside `main` of:
     - all finite subsets of size at most 5 (`∃ f : Fin 5 → ℝ⁴, s ⊆ Set.range f`), and
     - all 1-dimensional (collinear) bounded nontrivial unit-diameter subsets of `ℝ⁴`.

Exact zero-overstrengthening split (`R3.H2 ↔ H1 ∧ H2 ∧ H3`):
  - H1 (Borsuk 1933 / Hadwiger 1945): every unit-diameter bounded nontrivial subset of `ℝ⁴`
    enclosed in a closed ball of radius `R` with `15 * R ^ 2 < 4 * diam s ^ 2` (including
    every centrally-symmetric set, ball, ellipsoid, cube, cross-polytope, and zonotope in
    `ℝ⁴`) admits a 5-part Borsuk cover.
  - H2 (Orthonormal Thin-Slab / 2D-Planar & 1D-Tube Theorem): every unit-diameter bounded
    nontrivial subset of `ℝ⁴` admitting an orthonormal basis `u : Fin 4 → ℝ⁴` with either
    2D transverse spread `2 * (w2 ^ 2 + w3 ^ 2) < diam s ^ 2` (covering all 2D planar sets
    and flat slabs) or 3D transverse spread `25 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 24 * diam s ^ 2`
    (covering all thin tubes/cigars) admits a 5-part Borsuk cover.
  - H3 (Open Core): unit-diameter bounded nontrivial subsets of `ℝ⁴` with `> 5` points, not
    collinear, with large circumradius (`4 * diam s ^ 2 ≤ 15 * R ^ 2` for every enclosing
    ball), and without an orthonormal thin-slab or thin-tube decomposition.
-/

namespace OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R2

open Metric Bornology Borsuk
open scoped EuclideanGeometry RealInnerProductSpace

/-- Every bounded nontrivial subset of a metric space has strictly positive `Metric.diam`. -/
lemma diam_pos_of_nontrivial {E : Type*} [MetricSpace E] {s : Set E}
    (hs_bdd : IsBounded s) (hs_nt : s.Nontrivial) : 0 < diam s := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs_nt
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  exact hpos.trans_le (dist_le_diam_of_mem hs_bdd hx hy)

/-- If every pair of points in `t` has distance at most `r < diam s` (with `s` bounded and
    nontrivial), then `ediam t < ediam s`. -/
lemma ediam_lt_of_forall_dist_le {E : Type*} [MetricSpace E] {s t : Set E}
    (hs_bdd : IsBounded s) (hs_nt : s.Nontrivial) {r : ℝ}
    (hr : r < diam s) (hdist : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ r) :
    ediam t < ediam s := by
  have hd_pos : 0 < diam s := diam_pos_of_nontrivial hs_bdd hs_nt
  have ht_le : ediam t ≤ ENNReal.ofReal r := by
    refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist x hx y hy)
  have hs_eq : ediam s = ENNReal.ofReal (diam s) := by
    rw [Metric.diam, ENNReal.ofReal_toReal hs_bdd.ediam_ne_top]
  rw [hs_eq]
  exact lt_of_le_of_lt ht_le ((ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hr)

/-- Real-distance criterion for `HasBorsukCover 5 s`: covering `s` by 5 sets each having
    pairwise distances at most `r < diam s` gives a 5-part Borsuk cover. -/
lemma hasBorsukCover_of_dist_le {E : Type*} [MetricSpace E] {s : Set E}
    (hs_bdd : IsBounded s) (hs_nt : s.Nontrivial) {r : ℝ} (hr : r < diam s)
    (c : Fin 5 → Set E) (hcov : s ⊆ ⋃ i, c i)
    (hdist : ∀ i : Fin 5, ∀ x ∈ c i, ∀ y ∈ c i, dist x y ≤ r) :
    HasBorsukCover 5 s :=
  ⟨c, hcov, fun i => ediam_lt_of_forall_dist_le hs_bdd hs_nt hr (hdist i)⟩

/-- Every bounded nontrivial subset of `ℝ⁴` with at most 5 points has a 5-part Borsuk cover. -/
lemma hasBorsukCover_of_subset_range_fin5 {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs_bdd : IsBounded s) (hs_nt : s.Nontrivial)
    (hfin : ∃ f : Fin 5 → EuclideanSpace ℝ (Fin 4), s ⊆ Set.range f) :
    HasBorsukCover 5 s := by
  obtain ⟨f, hf⟩ := hfin
  refine hasBorsukCover_of_dist_le hs_bdd hs_nt (diam_pos_of_nontrivial hs_bdd hs_nt)
    (fun i => {f i}) ?_ ?_
  · intro x hx
    obtain ⟨i, hi⟩ := hf hx
    exact Set.mem_iUnion.mpr ⟨i, hi.symm⟩
  · intro i x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    rw [hx, hy, dist_self]

/-- Every 1-dimensional (collinear) bounded nontrivial subset of `ℝ⁴` admits a 5-part
    (in fact 2-part) Borsuk cover by bisecting its affine interval. -/
lemma hasBorsukCover_of_collinear {s : Set (EuclideanSpace ℝ (Fin 4))}
    (hs_bdd : IsBounded s) (hs_nt : s.Nontrivial)
    (hcol : ∃ (p u : EuclideanSpace ℝ (Fin 4)), ‖u‖ = 1 ∧
      ∀ x ∈ s, ∃ t : ℝ, x = p + t • u) :
    HasBorsukCover 5 s := by
  obtain ⟨p, u, hu, hline⟩ := hcol
  let d : ℝ := diam s
  have hd_pos : 0 < d := diam_pos_of_nontrivial hs_bdd hs_nt
  let coord : EuclideanSpace ℝ (Fin 4) → ℝ := fun x => ⟪x - p, u⟫
  have hcoord_eq : ∀ x ∈ s, x = p + coord x • u := by
    intro x hx
    obtain ⟨t, rfl⟩ := hline x hx
    have hct : coord (p + t • u) = t := by
      dsimp [coord]
      rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
      ring
    rw [hct]
  have hcoord_dist : ∀ x ∈ s, ∀ y ∈ s, dist x y = |coord x - coord y| := by
    intro x hx y hy
    conv_lhs => rw [hcoord_eq x hx, hcoord_eq y hy]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hcoord_le : ∀ x ∈ s, ∀ y ∈ s, |coord x - coord y| ≤ d := by
    intro x hx y hy
    rw [← hcoord_dist x hx y hy]
    exact dist_le_diam_of_mem hs_bdd hx hy
  obtain ⟨x₀, hx₀⟩ := hs_nt.nonempty
  have hT_ne : (coord '' s).Nonempty := ⟨coord x₀, x₀, hx₀, rfl⟩
  have hT_bdd : BddBelow (coord '' s) := by
    refine ⟨coord x₀ - d, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_le.mp (hcoord_le x₀ hx₀ x hx)
    linarith
  let a : ℝ := sInf (coord '' s)
  have ha_le : ∀ x ∈ s, a ≤ coord x := fun x hx => csInf_le hT_bdd ⟨x, hx, rfl⟩
  have hle_ad : ∀ x ∈ s, coord x ≤ a + d := by
    intro x hx
    have h1 : ∀ y ∈ coord '' s, coord x - d ≤ y := by
      rintro _ ⟨y, hy, rfl⟩
      have hxy := abs_le.mp (hcoord_le x hx y hy)
      linarith
    have h2 : coord x - d ≤ a := le_csInf hT_ne h1
    linarith
  let c : Fin 5 → Set (EuclideanSpace ℝ (Fin 4)) := fun i =>
    if i = 0 then {x ∈ s | coord x ≤ a + d / 2}
    else if i = 1 then {x ∈ s | a + d / 2 ≤ coord x}
    else ∅
  refine hasBorsukCover_of_dist_le hs_bdd hs_nt (r := d / 2) (by linarith) c ?_ ?_
  · intro x hx
    by_cases hle : coord x ≤ a + d / 2
    · exact Set.mem_iUnion.mpr ⟨0, by simp [c, hx, hle]⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simp [c, hx, le_of_not_ge hle]⟩
  · intro i x hx y hy
    fin_cases i
    · have hx' : x ∈ s ∧ coord x ≤ a + d / 2 := by simpa [c] using hx
      have hy' : y ∈ s ∧ coord y ≤ a + d / 2 := by simpa [c] using hy
      rw [hcoord_dist x hx'.1 y hy'.1, abs_le]
      have hax := ha_le x hx'.1
      have hay := ha_le y hy'.1
      constructor <;> linarith [hx'.2, hy'.2]
    · have hx' : x ∈ s ∧ a + d / 2 ≤ coord x := by simpa [c] using hx
      have hy' : y ∈ s ∧ a + d / 2 ≤ coord y := by simpa [c] using hy
      rw [hcoord_dist x hx'.1 y hy'.1, abs_le]
      have hbx := hle_ad x hx'.1
      have hby := hle_ad y hy'.1
      constructor <;> linarith [hx'.2, hy'.2]
    · simp [c] at hx
    · simp [c] at hx
    · simp [c] at hx

/-- Hypothesis 1 (Borsuk 1933 / Hadwiger 1945):
    every unit-diameter bounded nontrivial subset of `ℝ⁴` enclosed in a closed ball of
    radius `R ≥ 0` with `15 * R ^ 2 < 4 * diam s ^ 2` (covering every centrally-symmetric
    set, Euclidean ball, ellipsoid, cube, cross-polytope, and zonotope in `ℝ⁴`) admits a
    5-part Borsuk cover. -/
def H1 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), IsBounded s → s.Nontrivial → ediam s = 1 →
    (∃ (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 ≤ R ∧ 15 * R ^ 2 < 4 * diam s ^ 2 ∧
      ∀ x ∈ s, dist x c ≤ R) →
    HasBorsukCover 5 s

/-- Hypothesis 2 (Orthonormal Thin-Slab / 2D-Planar & 1D-Tube Theorem in `ℝ⁴`):
    every unit-diameter bounded nontrivial subset of `ℝ⁴` admitting an orthonormal frame
    `u : Fin 4 → ℝ⁴` whose 2D transverse width satisfies `2 * (w2 ^ 2 + w3 ^ 2) < diam s ^ 2`
    (covering all 2D planar sets and flat slabs) or whose 3D transverse width satisfies
    `25 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 24 * diam s ^ 2` (covering all thin tubes/cigars)
    admits a 5-part Borsuk cover. -/
def H2 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), IsBounded s → s.Nontrivial → ediam s = 1 →
    (∃ u : Fin 4 → EuclideanSpace ℝ (Fin 4),
      (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪u i, u j⟫ = 0) ∧
      ((∃ w2 w3 : ℝ, 0 ≤ w2 ∧ 0 ≤ w3 ∧ 2 * (w2 ^ 2 + w3 ^ 2) < diam s ^ 2 ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)) ∨
        (∃ w1 w2 w3 : ℝ, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
          25 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 24 * diam s ^ 2 ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 1⟫| ≤ w1) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)))) →
    HasBorsukCover 5 s

/-- Hypothesis 3 (Open Core of unit-diameter Borsuk's Conjecture in dimension 4):
    unit-diameter bounded nontrivial subsets of `ℝ⁴` with more than 5 points, not collinear,
    having circumradius `4 * diam s ^ 2 ≤ 15 * R ^ 2` for every enclosing ball, and admitting
    no orthonormal thin-slab or thin-tube decomposition. -/
def H3 : Prop :=
  ∀ s : Set (EuclideanSpace ℝ (Fin 4)), IsBounded s → s.Nontrivial → ediam s = 1 →
    (¬ ∃ f : Fin 5 → EuclideanSpace ℝ (Fin 4), s ⊆ Set.range f) →
    (¬ ∃ (p u : EuclideanSpace ℝ (Fin 4)), ‖u‖ = 1 ∧ ∀ x ∈ s, ∃ t : ℝ, x = p + t • u) →
    (¬ ∃ (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 ≤ R ∧ 15 * R ^ 2 < 4 * diam s ^ 2 ∧
      ∀ x ∈ s, dist x c ≤ R) →
    (¬ ∃ u : Fin 4 → EuclideanSpace ℝ (Fin 4),
      (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪u i, u j⟫ = 0) ∧
      ((∃ w2 w3 : ℝ, 0 ≤ w2 ∧ 0 ≤ w3 ∧ 2 * (w2 ^ 2 + w3 ^ 2) < diam s ^ 2 ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)) ∨
        (∃ w1 w2 w3 : ℝ, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
          25 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 24 * diam s ^ 2 ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 1⟫| ≤ w1) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
          (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)))) →
    HasBorsukCover 5 s

theorem main : H1 → H2 → H3 → OMA.R_Borsuk_borsuk_conjecture_four_R3.H2 := by
  intro h1 h2 h3 s hs_bdd hs_nt hed
  by_cases hfin : ∃ f : Fin 5 → EuclideanSpace ℝ (Fin 4), s ⊆ Set.range f
  · exact hasBorsukCover_of_subset_range_fin5 hs_bdd hs_nt hfin
  · by_cases hcol : ∃ (p u : EuclideanSpace ℝ (Fin 4)), ‖u‖ = 1 ∧
        ∀ x ∈ s, ∃ t : ℝ, x = p + t • u
    · exact hasBorsukCover_of_collinear hs_bdd hs_nt hcol
    · by_cases hrad : ∃ (c : EuclideanSpace ℝ (Fin 4)) (R : ℝ), 0 ≤ R ∧
          15 * R ^ 2 < 4 * diam s ^ 2 ∧ ∀ x ∈ s, dist x c ≤ R
      · exact h1 s hs_bdd hs_nt hed hrad
      · by_cases hslab : ∃ u : Fin 4 → EuclideanSpace ℝ (Fin 4),
            (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪u i, u j⟫ = 0) ∧
            ((∃ w2 w3 : ℝ, 0 ≤ w2 ∧ 0 ≤ w3 ∧ 2 * (w2 ^ 2 + w3 ^ 2) < diam s ^ 2 ∧
                (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
                (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)) ∨
              (∃ w1 w2 w3 : ℝ, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧
                25 * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) < 24 * diam s ^ 2 ∧
                (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 1⟫| ≤ w1) ∧
                (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 2⟫| ≤ w2) ∧
                (∀ x ∈ s, ∀ y ∈ s, |⟪x - y, u 3⟫| ≤ w3)))
        · exact h2 s hs_bdd hs_nt hed hslab
        · exact h3 s hs_bdd hs_nt hed hfin hcol hrad hslab

end OMA.R_Borsuk_borsuk_conjecture_four_R3_H2_R2
