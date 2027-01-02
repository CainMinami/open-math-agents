import OMAStatements.S_mo_377955_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_377955_c2 Matrix

lemma conj_apply {n : ℕ} (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (P σ * adjMat G * (P σ)ᵀ) i j = adjMat G (σ i) (σ j) := by
  simp [Matrix.mul_apply, P, Matrix.transpose_apply]

def code {n : ℕ} (x : Fin n × Fin n) : ℕ := x.1.val * n + x.2.val

lemma code_inj {n : ℕ} : Function.Injective (code (n := n)) := by
  intro x y h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simp only [code] at h
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm n, Nat.mul_comm n]
  omega

open Classical in
lemma objective_eq {n : ℕ} (G : Digraph (Fin n)) (σ : Equiv.Perm (Fin n)) :
    objective G σ = ∑ k ∈ (Finset.univ.filter
      (fun x : Fin n × Fin n => G.Adj (σ x.1) (σ x.2))).map ⟨code, code_inj⟩, 2 ^ k := by
  rw [Finset.sum_map, Finset.sum_filter]
  unfold objective
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conj_apply]
  simp [adjMat, code]

lemma adj_of_eq {n : ℕ} {G H : Digraph (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : objective G σ = objective H τ) (i j : Fin n) :
    G.Adj (σ i) (σ j) ↔ H.Adj (τ i) (τ j) := by
  classical
  rw [objective_eq, objective_eq] at h
  have h1 := Finset.geomSum_injective (le_refl 2) h
  have h2 := Finset.map_injective _ h1
  have h3 := Finset.ext_iff.mp h2 (i, j)
  simpa using h3

lemma eq_of_adj {n : ℕ} {G H : Digraph (Fin n)} {σ τ : Equiv.Perm (Fin n)}
    (h : ∀ i j, G.Adj (σ i) (σ j) ↔ H.Adj (τ i) (τ j)) :
    objective G σ = objective H τ := by
  classical
  rw [objective_eq, objective_eq]
  simp only [h]

end OMA_Helpers

open OMA.S_mo_377955_c2 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_377955_c2.main := by
  intro n G H
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Nat.sInf_mem (Set.range_nonempty (objective G))
    obtain ⟨τ, hτ⟩ := Nat.sInf_mem (Set.range_nonempty (objective H))
    have e : objective G σ = objective H τ := by
      rw [hσ, hτ]; exact h
    refine ⟨σ.symm.trans τ, fun i j => ?_⟩
    have := adj_of_eq e (σ.symm i) (σ.symm j)
    simpa using this
  · rintro ⟨ρ, hρ⟩
    have : Set.range (objective G) = Set.range (objective H) := by
      ext k
      constructor
      · rintro ⟨σ, rfl⟩
        exact ⟨σ.trans ρ, (eq_of_adj fun i j => by simpa using hρ (σ i) (σ j)).symm⟩
      · rintro ⟨σ, rfl⟩
        exact ⟨σ.trans ρ.symm, eq_of_adj fun i j => by
          simpa using hρ (ρ.symm (σ i)) (ρ.symm (σ j))⟩
    unfold F
    rw [this]
