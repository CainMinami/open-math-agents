import OMAStatements.S_mo_338752_c2
import Mathlib

namespace W9_338752
open OMA.S_mo_338752_c2

theorem comm_eq (a t b u : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    commMap a t b u = fun z => z + ((a - 1) * u - (b - 1) * t) := by
  funext z
  simp only [commMap, affInv, aff, Function.comp]
  field_simp
  ring

theorem phi_apply {g : ℕ} (a b t u : Fin g → ℂ) :
    Φ a b (t, u) = ∑ i, ((a i - 1) * u i - (b i - 1) * t i) := by
  simp [Φ, LinearMap.sum_apply]

theorem foldr_eq {g : ℕ} (τ : Fin g → ℂ) (L : List (Fin g)) :
    L.foldr (fun i f => (fun z => z + τ i) ∘ f) id = fun z => z + (L.map τ).sum := by
  induction L with
  | nil => funext z; simp
  | cons i L ih =>
    rw [List.foldr_cons, ih]
    funext z; simp only [Function.comp, List.map_cons, List.sum_cons]; ring

theorem part1 (g : ℕ) (a b : Fin g → ℂ) (ha : ∀ i, ‖a i‖ = 1) (hb : ∀ i, ‖b i‖ = 1)
    (t u : Fin g → ℂ) : relator g a t b u = id ↔ (t, u) ∈ LinearMap.ker (Φ a b) := by
  have ha0 : ∀ i, a i ≠ 0 := fun i h => by simpa [h] using ha i
  have hb0 : ∀ i, b i ≠ 0 := fun i h => by simpa [h] using hb i
  let τ : Fin g → ℂ := fun i => (a i - 1) * u i - (b i - 1) * t i
  have hrel : relator g a t b u = fun z => z + ∑ i, τ i := by
    unfold relator
    simp_rw [comm_eq _ _ _ _ (ha0 _) (hb0 _)]
    rw [foldr_eq τ, Fin.sum_univ_def]
  rw [LinearMap.mem_ker, phi_apply, hrel]
  constructor
  · intro h; have := congrFun h 0; simpa [τ] using this
  · intro h; funext z; simp [τ, h]

theorem phi_ne_zero {g : ℕ} (a b : Fin g → ℂ) (h : ∃ i, a i ≠ 1 ∨ b i ≠ 1) : Φ a b ≠ 0 := by
  obtain ⟨i, hi | hi⟩ := h
  · intro h0
    have := congrArg (fun f => f (0, Pi.single i 1)) h0
    simp only [phi_apply, LinearMap.zero_apply, Pi.zero_apply, mul_zero, sub_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simp at this
    exact hi (sub_eq_zero.mp this)
  · intro h0
    have := congrArg (fun f => f (Pi.single i 1, 0)) h0
    simp only [phi_apply, LinearMap.zero_apply, Pi.zero_apply, mul_zero, zero_sub] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simp at this
    exact hi (sub_eq_zero.mp this).symm

theorem part2 {g : ℕ} (a b : Fin g → ℂ) (h : ∃ i, a i ≠ 1 ∨ b i ≠ 1) :
    Module.finrank ℂ (LinearMap.ker (Φ a b)) = 2 * g - 1 := by
  have := Module.Dual.finrank_ker_add_one_of_ne_zero (phi_ne_zero a b h)
  rw [Module.finrank_prod, Module.finrank_fin_fun] at this
  omega

theorem part3 {g : ℕ} (a b : Fin g → ℂ) (h : ∀ i, a i = 1 ∧ b i = 1) :
    LinearMap.ker (Φ a b) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨t, u⟩ -
  rw [LinearMap.mem_ker, phi_apply]
  simp [(h _).1, (h _).2]

end W9_338752

theorem OMA.solution : type_of% @OMA.S_mo_338752_c2.main := by
  intro g a b ha hb
  exact ⟨W9_338752.part1 g a b ha hb, W9_338752.part2 a b, W9_338752.part3 a b⟩
