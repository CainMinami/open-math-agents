import OMAStatements.S_oeis_a379732

/-!
Transfer local volume bounds on cells to density in large balls.
For each observation ball use finitely many disjoint measurable cells
meeting and covering it. Their diameter bound D may depend on the
packing and on the accuracy but is independent of the radius.
The cells may change from ball to ball.

For the lower bound one can seek fundamental cells in the periodic
construction of Jiao and Torquato (arXiv:1107.2300). For the upper
bound the cell estimate must hold for arbitrary packings. These two
geometric problems are separate from finite additivity and the
vanishing relative boundary error, handled by H1 and H2.
-/

namespace OMA.R_oeis_a379732_R1

open OMA.S_oeis_a379732 MeasureTheory Metric

/-- Sum the cell bounds, accounting for the boundary cells by a radius increment. -/
def H1 : Prop :=
  ∀ (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) (l u D : ℝ), 0 ≤ l → 0 ≤ u → 0 ≤ D →
    (∀ R : ℝ, 0 < R →
      ∃ (n : ℕ) (W : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        Pairwise (fun i j => Disjoint (W i) (W j)) ∧
        ball 0 R ⊆ ⋃ i, W i ∧
        ∀ i, MeasurableSet (W i) ∧ MeasurableSet ((⋃₀ P) ∩ W i) ∧
          (W i ∩ ball 0 R).Nonempty ∧
          (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ D) ∧
          l * volume.real (W i) ≤ volume.real ((⋃₀ P) ∩ W i) ∧
          volume.real ((⋃₀ P) ∩ W i) ≤ u * volume.real (W i)) →
    ∀ R : ℝ, 0 < R →
      l * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≤
        volume.real ((⋃₀ P) ∩ ball 0 (R+D)) ∧
      volume.real ((⋃₀ P) ∩ ball 0 R) ≤
        u * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) (R+D))

/-- The fixed radius increment vanishes upon normalization. -/
def H2 : Prop :=
  ∀ (P : Set (Set (EuclideanSpace ℝ (Fin 3)))) (l u D : ℝ), 0 ≤ l → 0 ≤ u → 0 ≤ D →
    (∀ R : ℝ, 0 < R →
      l * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) R) ≤
        volume.real ((⋃₀ P) ∩ ball 0 (R+D)) ∧
      volume.real ((⋃₀ P) ∩ ball 0 R) ≤
        u * volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) (R+D))) →
    l ≤ upperDensity P ∧ upperDensity P ≤ u

/-- Local upper certificates with arbitrarily small slack. -/
def H3 : Prop :=
  ∀ P, IsPacking P → ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ R : ℝ, 0 < R →
      ∃ (n : ℕ) (W : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        Pairwise (fun i j => Disjoint (W i) (W j)) ∧
        ball 0 R ⊆ ⋃ i, W i ∧
        ∀ i, MeasurableSet (W i) ∧ MeasurableSet ((⋃₀ P) ∩ W i) ∧
          (W i ∩ ball 0 R).Nonempty ∧
          (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ D) ∧
          0 * volume.real (W i) ≤ volume.real ((⋃₀ P) ∩ W i) ∧
          volume.real ((⋃₀ P) ∩ W i) ≤ (207/208 + ε) * volume.real (W i)

/-- One packing with cells attaining the desired volume fraction. -/
def H4 : Prop :=
  ∃ P, IsPacking P ∧ ∃ D : ℝ, 0 ≤ D ∧
    ∀ R : ℝ, 0 < R →
      ∃ (n : ℕ) (W : Fin n → Set (EuclideanSpace ℝ (Fin 3))),
        Pairwise (fun i j => Disjoint (W i) (W j)) ∧
        ball 0 R ⊆ ⋃ i, W i ∧
        ∀ i, MeasurableSet (W i) ∧ MeasurableSet ((⋃₀ P) ∩ W i) ∧
          (W i ∩ ball 0 R).Nonempty ∧
          (∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ D) ∧
          (207/208) * volume.real (W i) ≤ volume.real ((⋃₀ P) ∩ W i) ∧
          volume.real ((⋃₀ P) ∩ W i) ≤ (207/208) * volume.real (W i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a379732.main := by
  intro cells transfer upper lower
  constructor
  · obtain ⟨P, hp, D, hd, hc⟩ := lower
    have h := transfer P (207/208) (207/208) D (by norm_num) (by norm_num) hd
      (cells P _ _ D (by norm_num) (by norm_num) hd hc)
    exact ⟨P, hp, le_antisymm h.1 h.2⟩
  · rintro _ ⟨P, hp, rfl⟩
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨D, hd, hc⟩ := upper P hp ε he
    exact (transfer P 0 (207/208 + ε) D le_rfl (by positivity) hd
      (cells P _ _ D le_rfl (by positivity) hd hc)).2

end OMA.R_oeis_a379732_R1
