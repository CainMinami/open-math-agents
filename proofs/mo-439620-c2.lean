import OMAStatements.S_mo_439620_c2
import Mathlib

namespace P439620
open Matrix OMA.S_mo_439620_c2

theorem coord {n : ℕ} (d z y : Fin n → ℝ) (α t : ℝ) :
    update (diagonal d) α z *ᵥ y = t • y ↔ ∀ i, (d i - t) * y i = -(α * (z ⬝ᵥ y)) * z i := by
  have h : ∀ i, (update (diagonal d) α z *ᵥ y) i = d i * y i + α * (z ⬝ᵥ y) * z i := by
    intro i
    simp only [update, add_mulVec, Pi.add_apply, mulVec_diagonal, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro H i
    have := congrFun H i
    rw [h] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    linarith
  · intro H
    funext i
    rw [h]
    have := H i
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith

theorem dotw {n : ℕ} (d z : Fin n → ℝ) (t c : ℝ) :
    z ⬝ᵥ (fun i => c * (z i / (d i - t))) = c * ∑ i, z i ^ 2 / (d i - t) := by
  simp only [dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem form {n : ℕ} (d z y : Fin n → ℝ) (α t : ℝ) (ht : ∀ i, t ≠ d i)
    (H : ∀ i, (d i - t) * y i = -(α * (z ⬝ᵥ y)) * z i) :
    y = fun i => -(α * (z ⬝ᵥ y)) * (z i / (d i - t)) := by
  funext i
  have h0 : d i - t ≠ 0 := sub_ne_zero.mpr (ht i).symm
  rw [mul_div_assoc', eq_div_iff h0, mul_comm, H i]

theorem secular {n : ℕ} (d z y : Fin n → ℝ) (α t : ℝ) (ht : ∀ i, t ≠ d i) (hy : y ≠ 0)
    (H : ∀ i, (d i - t) * y i = -(α * (z ⬝ᵥ y)) * z i) :
    1 + α * ∑ i, z i ^ 2 / (d i - t) = 0 := by
  have hf := form d z y α t ht H
  have hs : z ⬝ᵥ y ≠ 0 := by
    intro h0
    apply hy
    rw [hf, h0]
    funext i
    simp
  have h1 : z ⬝ᵥ y = -(α * (z ⬝ᵥ y)) * ∑ i, z i ^ 2 / (d i - t) := by
    rw [← dotw, ← hf]
  have h2 : (z ⬝ᵥ y) * (1 + α * ∑ i, z i ^ 2 / (d i - t)) = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left hs

theorem eigw {n : ℕ} (d z : Fin n → ℝ) (α t c : ℝ) (ht : ∀ i, t ≠ d i)
    (H : 1 + α * ∑ i, z i ^ 2 / (d i - t) = 0) (i : Fin n) :
    (d i - t) * (c * (z i / (d i - t))) =
      -(α * (z ⬝ᵥ (fun i => c * (z i / (d i - t))))) * z i := by
  have h0 : d i - t ≠ 0 := sub_ne_zero.mpr (ht i).symm
  rw [dotw]
  have : (d i - t) * (c * (z i / (d i - t))) = c * z i := by field_simp
  rw [this]
  linear_combination c * z i * H

theorem ldl (e : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → ℝ) (h : IsLDL !![e, 1; 1, 0] L d) :
    d 0 = e ∧ L 1 0 * e = 1 ∧ L 1 0 * L 1 0 * e + d 1 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := congrFun (congrFun h4 0) 0
  have b := congrFun (congrFun h4 1) 0
  have c := congrFun (congrFun h4 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, diagonal_apply] at a b c
  refine ⟨a.symm, by rw [a]; exact b.symm, ?_⟩
  rw [a]
  linear_combination -c

theorem spectral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Qᵀ * Q = 1 ∧ A = Q * diagonal d * Qᵀ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this

end P439620

open Matrix OMA.S_mo_439620_c2 P439620 in
theorem OMA.solution : type_of% @OMA.S_mo_439620_c2.main := by
  refine ⟨fun n A hA => spectral A hA, ?_, ?_, ?_⟩
  · intro n A Q d u z α hQ hA hz
    have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
    have hu : Q *ᵥ z = u := by rw [hz, mulVec_mulVec, hQ', one_mulVec]
    have hup : update A α u = Q * update (diagonal d) α z * Qᵀ := by
      have : vecMulVec u u = Q * vecMulVec z z * Qᵀ := by
        rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hu]
      simp only [update, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, this, hA]
    refine ⟨hup, fun t ht => ?_⟩
    have tr : ∀ v, update A α u *ᵥ v = t • v ↔
        update (diagonal d) α z *ᵥ (Qᵀ *ᵥ v) = t • (Qᵀ *ᵥ v) := by
      intro v
      rw [hup, ← mulVec_mulVec, ← mulVec_mulVec]
      constructor
      · intro h
        have := congrArg (fun w => Qᵀ *ᵥ w) h
        simp only [mulVec_smul] at this
        rwa [mulVec_mulVec (v := update (diagonal d) α z *ᵥ (Qᵀ *ᵥ v)), hQ, one_mulVec] at this
      · intro h
        rw [h, mulVec_smul, mulVec_mulVec, hQ', one_mulVec]
    have back : ∀ v, Q *ᵥ (Qᵀ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hQ', one_mulVec]
    have fwd : ∀ v, Qᵀ *ᵥ (Q *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hQ, one_mulVec]
    have key : 1 + α * ∑ i, z i ^ 2 / (d i - t) = 0 →
          (Q *ᵥ fun i => z i / (d i - t)) ≠ 0 ∧
          ∀ v : Fin n → ℝ, update A α u *ᵥ v = t • v ↔
            ∃ c : ℝ, v = c • (Q *ᵥ fun i => z i / (d i - t)) := by
      intro H
      refine ⟨?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
      · intro h0
        have h1 : (fun i => z i / (d i - t)) = 0 := by rw [← fwd (fun i => z i / (d i - t)), h0, mulVec_zero]
        have h2 : ∑ i, z i ^ 2 / (d i - t) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          have := congrFun h1 i
          simp only [Pi.zero_apply] at this
          rw [pow_two, mul_div_assoc, this, mul_zero]
        rw [h2] at H
        norm_num at H
      · have hf := form d z _ α t ht ((coord _ _ _ _ _).mp ((tr v).mp hv))
        refine ⟨-(α * (z ⬝ᵥ (Qᵀ *ᵥ v))), ?_⟩
        rw [← mulVec_smul]
        conv_lhs => rw [← back v, hf]
        rfl
      · rintro ⟨c, rfl⟩
        rw [tr, mulVec_smul, fwd, coord]
        exact eigw d z α t c ht H
    refine ⟨⟨?_, fun H => ?_⟩, key⟩
    · rintro ⟨v, hv, h⟩
      refine secular d z (Qᵀ *ᵥ v) α t ht ?_ ((coord _ _ _ _ _).mp ((tr v).mp h))
      intro h0
      exact hv (by rw [← back v, h0, mulVec_zero])
    · obtain ⟨h1, h2⟩ := key H
      exact ⟨_, h1, (h2 _).mpr ⟨1, by rw [one_smul]⟩⟩
  · rintro ⟨L, d, h⟩
    have := (ldl 0 L d h).2.1
    norm_num at this
  · intro e he L d h
    obtain ⟨-, h1, h2⟩ := ldl e L d h
    have h3 : L 1 0 = 1 / e := by rw [eq_div_iff he, h1]
    refine ⟨h3, ?_⟩
    rw [eq_div_iff he]
    linear_combination e * h2 - (L 1 0 * e + 1) * h1
