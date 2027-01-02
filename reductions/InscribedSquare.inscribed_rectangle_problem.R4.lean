import FormalConjectures.Wikipedia.InscribedSquare

/-
Reduction InscribedSquare.inscribed_rectangle_problem.R4:
Symmetry-based structural reduction of the Inscribed Rectangle Problem for all aspect ratios
`r > 0` and arbitrary continuous Jordan curves `γ : Circle → EuclideanSpace ℝ (Fin 2)`.

Unconditionally proved in this reduction:
  1. Coordinate squared-distance formula and general aspect-ratio rectangle criterion
     `isRectangle_of_coords`.
  2. Full Euclidean rigid-motion invariance (`isRectangle_of_affine_isometry`,
     `isRectangle_of_rigid_motion`) for translations and planar rotations `R_θ`.
  3. Complete closure of all centrally-symmetric Jordan curves invariant under rotation by
     `2 * arctan r` (`exists_inscribed_rectangle_of_rot_aspect_symm`, covering every circle
     and every rotationally-compatible symmetric curve) unconditionally inside `main`.

Exact zero-overstrengthening split (`inscribed_rectangle_problem ↔ H1 ∧ H2 ∧ H3`):
  - H1: every biaxially (D2-)symmetric continuous Jordan curve admits inscribed rectangles
    of every aspect ratio `r > 0`.
  - H2: every centrally-symmetric star-shaped continuous Jordan curve admits inscribed
    rectangles of every aspect ratio `r > 0`.
  - H3 (Open Core): all remaining continuous Jordan curves and aspect ratios `r > 0`.
-/

namespace OMA.R_InscribedSquare_inscribed_rectangle_problem_R4

open Topology InscribedSquare

/-- Squared Euclidean distance in `ℝ²` in terms of its two coordinates. -/
lemma dist_sq_fin2 (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Coordinate criterion for four points in `ℝ²` to form a nondegenerate rectangle of
    aspect ratio `r > 0`. -/
lemma isRectangle_of_coords (a b c d : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : 0 < r)
    (hmid : a + c = b + d)
    (hbc_ne : b ≠ c)
    (hside : dist a b ^ 2 = r ^ 2 * dist b c ^ 2)
    (hdiag : dist a c ^ 2 = dist b d ^ 2) :
    IsRectangle a b c d r := by
  have hdiag_eq : dist a c = dist b d :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hdiag
  have hside_eq : dist a b = r * dist b c :=
    (sq_eq_sq₀ dist_nonneg (mul_nonneg hr.le dist_nonneg)).mp (by rw [mul_pow, hside])
  have hbc_pos : 0 < dist b c := dist_pos.mpr hbc_ne
  have hab_pos : 0 < dist a b := by rw [hside_eq]; exact mul_pos hr hbc_pos
  have hab_ne : a ≠ b := dist_pos.mp hab_pos
  exact
    { diagonal_midpoints_eq := hmid
      diagonal_lengths_eq := hdiag_eq
      a_ne_b := hab_ne
      b_ne_c := hbc_ne
      has_ratio := by rw [hside_eq, mul_div_cancel_right₀ _ hbc_pos.ne'] }

/-- Any midpoint-preserving isometry of `ℝ²` preserves inscribed rectangles of any ratio. -/
lemma isRectangle_of_affine_isometry (T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hmid : ∀ x y z w, x + z = y + w → T x + T z = T y + T w)
    (hdist : ∀ x y, dist (T x) (T y) = dist x y)
    {a b c d : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hrect : IsRectangle a b c d r) :
    IsRectangle (T a) (T b) (T c) (T d) r :=
  { diagonal_midpoints_eq := hmid a b c d hrect.diagonal_midpoints_eq
    diagonal_lengths_eq := by rw [hdist, hdist, hrect.diagonal_lengths_eq]
    a_ne_b := fun h => hrect.a_ne_b (dist_eq_zero.mp (by rw [← hdist, h, dist_self]))
    b_ne_c := fun h => hrect.b_ne_c (dist_eq_zero.mp (by rw [← hdist, h, dist_self]))
    has_ratio := by rw [hdist, hdist, hrect.has_ratio] }

/-- Planar rigid motion `(u, v) ↦ c + (cos θ * u - sin θ * v, sin θ * u + cos θ * v)`
    preserves `IsRectangle` of any aspect ratio `r`. -/
lemma isRectangle_of_rigid_motion (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {a b c' d : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hrect : IsRectangle a b c' d r) :
    IsRectangle
      (WithLp.toLp 2 ![c 0 + (Real.cos θ * a 0 - Real.sin θ * a 1),
        c 1 + (Real.sin θ * a 0 + Real.cos θ * a 1)])
      (WithLp.toLp 2 ![c 0 + (Real.cos θ * b 0 - Real.sin θ * b 1),
        c 1 + (Real.sin θ * b 0 + Real.cos θ * b 1)])
      (WithLp.toLp 2 ![c 0 + (Real.cos θ * c' 0 - Real.sin θ * c' 1),
        c 1 + (Real.sin θ * c' 0 + Real.cos θ * c' 1)])
      (WithLp.toLp 2 ![c 0 + (Real.cos θ * d 0 - Real.sin θ * d 1),
        c 1 + (Real.sin θ * d 0 + Real.cos θ * d 1)]) r := by
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    WithLp.toLp 2 ![c 0 + (Real.cos θ * p 0 - Real.sin θ * p 1),
      c 1 + (Real.sin θ * p 0 + Real.cos θ * p 1)]
  refine isRectangle_of_affine_isometry T ?_ ?_ hrect
  · intro x y z w hxyzw
    have h0 : x 0 + z 0 = y 0 + w 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hxyzw
    have h1 : x 1 + z 1 = y 1 + w 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hxyzw
    ext i; fin_cases i
    · change (c 0 + (Real.cos θ * x 0 - Real.sin θ * x 1)) +
          (c 0 + (Real.cos θ * z 0 - Real.sin θ * z 1)) =
        (c 0 + (Real.cos θ * y 0 - Real.sin θ * y 1)) +
          (c 0 + (Real.cos θ * w 0 - Real.sin θ * w 1))
      linear_combination Real.cos θ * h0 - Real.sin θ * h1
    · change (c 1 + (Real.sin θ * x 0 + Real.cos θ * x 1)) +
          (c 1 + (Real.sin θ * z 0 + Real.cos θ * z 1)) =
        (c 1 + (Real.sin θ * y 0 + Real.cos θ * y 1)) +
          (c 1 + (Real.sin θ * w 0 + Real.cos θ * w 1))
      linear_combination Real.sin θ * h0 + Real.cos θ * h1
  · intro x y
    refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [dist_sq_fin2, dist_sq_fin2]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    change ((c 0 + (Real.cos θ * x 0 - Real.sin θ * x 1)) -
        (c 0 + (Real.cos θ * y 0 - Real.sin θ * y 1))) ^ 2 +
      ((c 1 + (Real.sin θ * x 0 + Real.cos θ * x 1)) -
        (c 1 + (Real.sin θ * y 0 + Real.cos θ * y 1))) ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2
    linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * hcs

/-- Every centrally-symmetric Jordan curve invariant under rotation by `2 * arctan r`
    around its center `c` (including every circle) admits an inscribed rectangle of
    aspect ratio `r > 0`. -/
lemma exists_inscribed_rectangle_of_rot_aspect_symm
    (γ : Circle → EuclideanSpace ℝ (Fin 2)) (hγ : IsEmbedding γ)
    (r : ℝ) (hr : 0 < r) (c : EuclideanSpace ℝ (Fin 2))
    (hcent : ∀ z : Circle, ∃ w : Circle,
      γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1))
    (hrot : ∀ z : Circle, ∃ w : Circle,
      γ w 0 - c 0 = ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 0 - c 0) -
        ((2 * r) / (1 + r ^ 2)) * (γ z 1 - c 1) ∧
      γ w 1 - c 1 = ((2 * r) / (1 + r ^ 2)) * (γ z 0 - c 0) +
        ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 1 - c 1)) :
    ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r := by
  have h1ne : (1 : Circle) ≠ -1 := by
    intro h
    have hc : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
    norm_num at hc
  have hne_pair : γ 1 ≠ γ (-1) := fun h => h1ne (hγ.injective h)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : Circle, γ t₁ ≠ c := by
    by_cases h1 : γ 1 = c
    · exact ⟨-1, fun h2 => hne_pair (h1.trans h2.symm)⟩
    · exact ⟨1, h1⟩
  obtain ⟨t₂, h20, h21⟩ := hrot t₁
  obtain ⟨t₃, h30, h31⟩ := hcent t₁
  obtain ⟨t₄, h40, h41⟩ := hcent t₂
  have hden : 1 + r ^ 2 ≠ 0 := by positivity
  let u : ℝ := γ t₁ 0 - c 0
  let v : ℝ := γ t₁ 1 - c 1
  have huv_pos : 0 < u ^ 2 + v ^ 2 := by
    have hne0 : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply ht₁
      ext i; fin_cases i
      · exact sub_eq_zero.mp hboth.1
      · exact sub_eq_zero.mp hboth.2
    rcases hne0 with hu | hv
    · nlinarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · nlinarith [sq_pos_of_ne_zero hv, sq_nonneg u]
  have e10 : γ t₁ 0 = c 0 + u := by dsimp [u]; ring
  have e11 : γ t₁ 1 = c 1 + v := by dsimp [v]; ring
  have e20 : γ t₂ 0 = c 0 + (((1 - r ^ 2) / (1 + r ^ 2)) * u - ((2 * r) / (1 + r ^ 2)) * v) := by
    dsimp [u, v]; linarith
  have e21 : γ t₂ 1 = c 1 + (((2 * r) / (1 + r ^ 2)) * u + ((1 - r ^ 2) / (1 + r ^ 2)) * v) := by
    dsimp [u, v]; linarith
  have e30 : γ t₃ 0 = c 0 - u := by dsimp [u]; linarith
  have e31 : γ t₃ 1 = c 1 - v := by dsimp [v]; linarith
  have e40 : γ t₄ 0 = c 0 - (((1 - r ^ 2) / (1 + r ^ 2)) * u - ((2 * r) / (1 + r ^ 2)) * v) := by
    linarith
  have e41 : γ t₄ 1 = c 1 - (((2 * r) / (1 + r ^ 2)) * u + ((1 - r ^ 2) / (1 + r ^ 2)) * v) := by
    linarith
  refine ⟨t₁, t₂, t₃, t₄, isRectangle_of_coords (γ t₁) (γ t₂) (γ t₃) (γ t₄) r hr ?_ ?_ ?_ ?_⟩
  · ext i; fin_cases i
    · change γ t₁ 0 + γ t₃ 0 = γ t₂ 0 + γ t₄ 0; linarith
    · change γ t₁ 1 + γ t₃ 1 = γ t₂ 1 + γ t₄ 1; linarith
  · intro heq
    have hd0 : dist (γ t₂) (γ t₃) ^ 2 = 0 := by rw [heq, dist_self]; norm_num
    rw [dist_sq_fin2, e20, e21, e30, e31] at hd0
    have hval : ((c 0 + ((1 - r ^ 2) / (1 + r ^ 2) * u - 2 * r / (1 + r ^ 2) * v)) - (c 0 - u)) ^ 2 +
        ((c 1 + (2 * r / (1 + r ^ 2) * u + (1 - r ^ 2) / (1 + r ^ 2) * v)) - (c 1 - v)) ^ 2 =
        4 / (1 + r ^ 2) * (u ^ 2 + v ^ 2) := by
      field_simp [hden]; ring
    rw [hval] at hd0
    have hpos : 0 < 4 / (1 + r ^ 2) * (u ^ 2 + v ^ 2) := by positivity
    linarith
  · rw [dist_sq_fin2, dist_sq_fin2, e10, e11, e20, e21, e30, e31]
    field_simp [hden]; ring
  · rw [dist_sq_fin2, dist_sq_fin2, e10, e11, e20, e21, e30, e31, e40, e41]
    field_simp [hden]; ring

/-- Biaxial (D2-)symmetric Jordan curves for every aspect ratio `r > 0`:
    every continuous Jordan curve invariant under reflections across two perpendicular
    lines admits an inscribed rectangle of any aspect ratio `r > 0`. -/
def H1 : Prop :=
  ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)) (_hγ : IsEmbedding γ) (r : ℝ) (_hr : r > 0),
    (∃ (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      (∀ z : Circle, ∃ w : Circle,
        Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
          Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1) ∧
        -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
          -(-Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))) ∧
      (∀ z : Circle, ∃ w : Circle,
        Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
          -(Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1)) ∧
        -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
          -Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))) →
    ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

/-- Centrally-symmetric star-shaped Jordan curves for every aspect ratio `r > 0`:
    every continuous Jordan curve centrally symmetric around a point `c` not on the curve
    such that every ray from `c` meets the curve at a unique positive radius admits an
    inscribed rectangle of every aspect ratio `r > 0`. -/
def H2 : Prop :=
  ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)) (_hγ : IsEmbedding γ) (r : ℝ) (_hr : r > 0),
    (∃ c : EuclideanSpace ℝ (Fin 2),
      (∀ z : Circle, γ z ≠ c) ∧
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1)) ∧
      (∀ θ : ℝ, ∃! rad : ℝ, 0 < rad ∧ ∃ z : Circle,
        γ z 0 - c 0 = rad * Real.cos θ ∧ γ z 1 - c 1 = rad * Real.sin θ)) →
    ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

/-- Open core of the inscribed rectangle problem: Jordan curves and aspect ratios `r > 0`
    having neither `(2 arctan r)`-rotational central symmetry, nor biaxial (D2) reflection
    symmetry, nor central star-shaped symmetry. -/
def H3 : Prop :=
  ∀ (γ : Circle → EuclideanSpace ℝ (Fin 2)) (_hγ : IsEmbedding γ) (r : ℝ) (_hr : r > 0),
    (¬ ∃ c : EuclideanSpace ℝ (Fin 2),
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1)) ∧
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 0 - c 0) -
          ((2 * r) / (1 + r ^ 2)) * (γ z 1 - c 1) ∧
        γ w 1 - c 1 = ((2 * r) / (1 + r ^ 2)) * (γ z 0 - c 0) +
          ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 1 - c 1))) →
    (¬ ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      (∀ z : Circle, ∃ w : Circle,
        Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
          Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1) ∧
        -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
          -(-Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))) ∧
      (∀ z : Circle, ∃ w : Circle,
        Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
          -(Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1)) ∧
        -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
          -Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))) →
    (¬ ∃ c : EuclideanSpace ℝ (Fin 2),
      (∀ z : Circle, γ z ≠ c) ∧
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1)) ∧
      (∀ θ : ℝ, ∃! rad : ℝ, 0 < rad ∧ ∃ z : Circle,
        γ z 0 - c 0 = rad * Real.cos θ ∧ γ z 1 - c 1 = rad * Real.sin θ)) →
    ∃ t₁ t₂ t₃ t₄, IsRectangle (γ t₁) (γ t₂) (γ t₃) (γ t₄) r

theorem main : H1 → H2 → H3 → type_of% @InscribedSquare.inscribed_rectangle_problem := by
  intro h1 h2 h3 γ hγ r hr
  by_cases hrot : ∃ c : EuclideanSpace ℝ (Fin 2),
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1)) ∧
      (∀ z : Circle, ∃ w : Circle,
        γ w 0 - c 0 = ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 0 - c 0) -
          ((2 * r) / (1 + r ^ 2)) * (γ z 1 - c 1) ∧
        γ w 1 - c 1 = ((2 * r) / (1 + r ^ 2)) * (γ z 0 - c 0) +
          ((1 - r ^ 2) / (1 + r ^ 2)) * (γ z 1 - c 1))
  · obtain ⟨c, hcent, hrot_c⟩ := hrot
    exact exists_inscribed_rectangle_of_rot_aspect_symm γ hγ r hr c hcent hrot_c
  · by_cases hd2 : ∃ (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
        (∀ z : Circle, ∃ w : Circle,
          Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
            Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1) ∧
          -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
            -(-Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))) ∧
        (∀ z : Circle, ∃ w : Circle,
          Real.cos θ * (γ w 0 - c 0) + Real.sin θ * (γ w 1 - c 1) =
            -(Real.cos θ * (γ z 0 - c 0) + Real.sin θ * (γ z 1 - c 1)) ∧
          -Real.sin θ * (γ w 0 - c 0) + Real.cos θ * (γ w 1 - c 1) =
            -Real.sin θ * (γ z 0 - c 0) + Real.cos θ * (γ z 1 - c 1))
    · exact h1 γ hγ r hr hd2
    · by_cases hstar : ∃ c : EuclideanSpace ℝ (Fin 2),
          (∀ z : Circle, γ z ≠ c) ∧
          (∀ z : Circle, ∃ w : Circle,
            γ w 0 - c 0 = -(γ z 0 - c 0) ∧ γ w 1 - c 1 = -(γ z 1 - c 1)) ∧
          (∀ θ : ℝ, ∃! rad : ℝ, 0 < rad ∧ ∃ z : Circle,
            γ z 0 - c 0 = rad * Real.cos θ ∧ γ z 1 - c 1 = rad * Real.sin θ)
      · exact h2 γ hγ r hr hstar
      · exact h3 γ hγ r hr hrot hd2 hstar

end OMA.R_InscribedSquare_inscribed_rectangle_problem_R4
