import OMAStatements.S_mo_506633_c2
import Mathlib

namespace P506633
open OMA.S_mo_506633_c2 Matrix

variable {K A : Type} [Field K] [Ring A] [Algebra K A] [Module.Finite K A]

omit [Module.Finite K A] in
lemma mem_corner (e f x : A) : x ∈ corner K e f ↔ ∃ a, e * (a * f) = x := by
  simp [corner, LinearMap.mem_range]

omit [Module.Finite K A] in
lemma symm {ι : Type} (e : ι → A) (D : Duality K e) : (cartan K e).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cartan]
  have h : (corner K (e j) (e i)).map (D.τ : A →ₗ[K] A) = corner K (e i) (e j) := by
    ext x
    simp only [Submodule.mem_map, mem_corner]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨D.τ a, by simp [D.map_mul, D.fixes, mul_assoc]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨D.τ.symm a, rfl⟩, by simp [D.map_mul, D.fixes, mul_assoc]⟩
  rw [← h]
  exact_mod_cast (LinearEquiv.finrank_eq (D.τ.submoduleMap (corner K (e j) (e i))))

lemma det_cast {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ) :
    (C.map (Int.cast : ℤ → ℝ)).det = (C.det : ℝ) := by
  have := (Int.castRingHom ℝ).map_det C
  simpa using this.symm

lemma det_one {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℤ) (hu : IsUnit C.det)
    (h : IsPosDef C) : C.det = 1 := by
  have h1 := Matrix.PosDef.det_pos h
  rw [det_cast] at h1
  have h2 : 0 < C.det := by exact_mod_cast h1
  rcases Int.isUnit_iff.1 hu with h | h <;> omega

lemma diag_pos {ι : Type} (e : ι → A) (i : ι) (hi : IsIdempotentElem (e i)) (h0 : e i ≠ 0) :
    0 < cartan K e i i := by
  have hm : e i ∈ corner K (e i) (e i) := (mem_corner _ _ _).2 ⟨1, by rw [one_mul, hi.eq]⟩
  have : Nontrivial (corner K (e i) (e i)) :=
    ⟨⟨⟨e i, hm⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  have := Module.finrank_pos (R := K) (M := corner K (e i) (e i))
  simpa [cartan] using this

lemma two (C : Matrix (Fin 2) (Fin 2) ℤ) (hs : C.IsSymm) (h0 : 0 < C 0 0) (hd : C.det = 1) :
    IsPosDef C := by
  have h01 : C 1 0 = C 0 1 := hs.apply 0 1
  rw [Matrix.det_fin_two, h01] at hd
  have hdR : (C 0 0 : ℝ) * C 1 1 - C 0 1 * C 0 1 = 1 := by exact_mod_cast hd
  have h0R : (0:ℝ) < C 0 0 := by exact_mod_cast h0
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h01]
  · intro x hx
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.map_apply, star_trivial, h01]
    generalize (C 0 0 : ℝ) = a at *
    generalize (C 0 1 : ℝ) = b at *
    generalize (C 1 1 : ℝ) = c at *
    have key : a * (x 0 * (a * x 0 + b * x 1) + x 1 * (b * x 0 + c * x 1)) =
        (a * x 0 + b * x 1) ^ 2 + x 1 ^ 2 := by linear_combination (x 1) ^ 2 * hdR
    refine (mul_pos_iff_of_pos_left h0R).1 ?_
    rw [key]
    by_cases h1 : x 1 = 0
    · have h2 : x 0 ≠ 0 := fun h => hx (by ext i; fin_cases i <;> simp [h, h1])
      rw [h1]
      have := mul_pos h0R h0R
      have := sq_pos_of_ne_zero h2
      nlinarith [mul_pos h0R (mul_pos h0R this)]
    · have := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (a * x 0 + b * x 1)]

end P506633

theorem OMA.solution : type_of% @OMA.S_mo_506633_c2.main := by
  intro K A _ _ _ _
  refine ⟨fun ι _ _ e _ _ D => ⟨P506633.symm e D, P506633.det_one _⟩, fun e he h0 D hu => ?_⟩
  exact ⟨P506633.det_one _ hu,
    P506633.two _ (P506633.symm e D) (P506633.diag_pos e 0 (he.idem 0) (h0 0))⟩
