import OMAStatements.S_arxiv_2011_13987_c2
import Mathlib

namespace WE02d

lemma sq_single {d : ℕ} (a : Fin d) : ∑ i, (Pi.single a (1 : ℝ) : Fin d → ℝ) i ^ 2 = 1 := by
  simp [Pi.single_apply]

lemma sq_two {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    ∑ i, (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) : Fin d → ℝ) i ^ 2 = 2 := by
  have h : ∀ i, (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ) : Fin d → ℝ) i ^ 2 =
      (Pi.single a (1 : ℝ) : Fin d → ℝ) i ^ 2 + (Pi.single b (1 : ℝ) : Fin d → ℝ) i ^ 2 := by
    intro i
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · simp [ha]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, sq_single, sq_single]
  norm_num

lemma anticomm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A * A = -(1 : ℝ) • 1) (hB : B * B = -(1 : ℝ) • 1)
    (hAB : (A + B) * (A + B) = -(2 : ℝ) • 1) : B * A = -(A * B) := by
  have e : (A + B) * (A + B) = A * A + A * B + B * A + B * B := by
    rw [add_mul, mul_add, mul_add]; abel
  rw [e, hA, hB] at hAB
  have : A * B + B * A = 0 := by
    have h2 : -(2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = -(1 : ℝ) • 1 + -(1 : ℝ) • 1 := by
      rw [← add_smul]; norm_num
    rw [h2] at hAB
    have := congrArg (fun X => X - (-(1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      -(1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) hAB
    rw [sub_self] at this
    rw [← this]
    abel
  exact eq_neg_of_add_eq_zero_right this

end WE02d

open Quaternion in

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987_c2.main := by
  intro d₁ d₂ hd J hJ
  set e1 : Fin d₂ → ℝ := Pi.single ⟨0, by omega⟩ 1
  set e2 : Fin d₂ → ℝ := Pi.single ⟨1, by omega⟩ 1
  have hne : (⟨0, by omega⟩ : Fin d₂) ≠ ⟨1, by omega⟩ := by
    intro h; simp [Fin.ext_iff] at h
  have h1 : J e1 * J e1 = -(1 : ℝ) • 1 := by rw [hJ, WE02d.sq_single]
  have h2 : J e2 * J e2 = -(1 : ℝ) • 1 := by rw [hJ, WE02d.sq_single]
  have h12 : (J e1 + J e2) * (J e1 + J e2) = -(2 : ℝ) • 1 := by
    rw [← map_add, hJ, WE02d.sq_two _ _ hne]
  have hanti := WE02d.anticomm _ _ h1 h2 h12
  let qb : QuaternionAlgebra.Basis (Matrix (Fin d₁) (Fin d₁) ℝ) (-1 : ℝ) 0 (-1) :=
    { i := J e1
      j := J e2
      k := J e1 * J e2
      i_mul_i := by rw [h1]; simp
      j_mul_j := h2
      i_mul_j := rfl
      j_mul_i := by rw [hanti]; simp }
  let ψ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ (Fin d₁ → ℝ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin d₁) (Fin d₁) ℝ ≃ₐ[ℝ] _).toAlgHom.comp
      (QuaternionAlgebra.lift qb)
  letI : Module ℍ[ℝ] (Fin d₁ → ℝ) := Module.compHom (Fin d₁ → ℝ) ψ.toRingHom
  haveI : IsScalarTower ℝ ℍ[ℝ] (Fin d₁ → ℝ) := by
    constructor
    intro r q v
    show ψ (r • q) v = r • ψ q v
    rw [map_smul]
    rfl
  have key := Module.finrank_mul_finrank ℝ ℍ[ℝ] (Fin d₁ → ℝ)
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at key
  exact Dvd.intro _ key
