import OMAStatements.S_mo_298249_c2
import Mathlib

namespace ConeSum
open OMA.S_mo_298249_c2

lemma sum_mem {n : ℕ} (Γ : ConvexCone ℝ (Fin n → ℝ)) {ι : Type} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Fin n → ℝ) (hf : ∀ i ∈ s, f i ∈ Γ) : ∑ i ∈ s, f i ∈ Γ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (by simp)
  | cons a t ha ht ih =>
    rw [Finset.sum_cons]
    exact Γ.add_mem (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

lemma zero_not_mem {n : ℕ} (Γ : ConvexCone ℝ (Fin n → ℝ)) (ho : IsOpen (Γ : Set (Fin n → ℝ)))
    (hne : (Γ : Set (Fin n → ℝ)) ≠ Set.univ) : (0 : Fin n → ℝ) ∉ Γ := by
  intro h0
  apply hne
  ext z
  simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 h0
  set t : ℝ := 2 * ‖z‖ / ε + 1 with ht
  have ht0 : 0 < t := by positivity
  have hw : t⁻¹ • z ∈ Metric.ball (0 : Fin n → ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    rw [inv_mul_lt_iff₀ ht0, ht]
    have : 0 ≤ ‖z‖ := norm_nonneg z
    have : 2 * ‖z‖ / ε * ε = 2 * ‖z‖ := div_mul_cancel₀ _ hε.ne'
    nlinarith
  have := Γ.smul_mem ht0 (hb hw)
  rwa [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul] at this

lemma pos_sum {n : ℕ} (hn : 0 < n) (Γ : ConvexCone ℝ (Fin n → ℝ)) (hΓ : Admissible n Γ)
    (x : Fin n → ℝ) (hx : x ∈ Γ) : 0 < ∑ i, x i := by
  obtain ⟨ho, hne, hsym, hpos⟩ := hΓ
  have h0 := zero_not_mem Γ ho hne
  set y : Fin n → ℝ := ∑ σ : Equiv.Perm (Fin n), x ∘ σ with hy
  have hyΓ : y ∈ Γ := sum_mem Γ _ Finset.univ_nonempty _ (fun σ _ => hsym σ x hx)
  have yapp : ∀ i, y i = ∑ σ : Equiv.Perm (Fin n), x (σ i) := by
    intro i; rw [hy, Finset.sum_apply]; rfl
  have yconst : ∀ i j, y i = y j := by
    intro i j
    rw [yapp, yapp]
    exact (Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun σ => x (σ j))).symm.trans
      (by simp) |>.symm
  have i0 : Fin n := ⟨0, hn⟩
  set c := y i0
  have hyc : y = c • (fun _ => (1 : ℝ)) := by ext i; simp [c, yconst i i0]
  have hsum : (n : ℝ) * c = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ i, x i := by
    have : ∑ i, y i = ∑ σ : Equiv.Perm (Fin n), ∑ i, x (σ i) := by
      simp only [yapp]; exact Finset.sum_comm
    simp only [Equiv.sum_comp] at this
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    rw [← this, hyc]; simp
  have one : (fun _ => (1 : ℝ)) ∈ Γ := hpos _ fun _ => one_pos
  by_contra hs
  push Not at hs
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : c ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  rcases hc.lt_or_eq with hc | hc
  · have : (-c)⁻¹ • y ∈ Γ := Γ.smul_mem (by simp [hc]) hyΓ
    rw [hyc, smul_smul] at this
    have e : (-c)⁻¹ * c = -1 := by rw [inv_neg, neg_mul, inv_mul_cancel₀ hc.ne]
    rw [e] at this
    have := Γ.add_mem this one
    simp at this
    exact h0 this
  · rw [hyc, hc, zero_smul] at hyΓ; exact h0 hyΓ

end ConeSum

open ConeSum OMA.S_mo_298249_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_298249_c2.main := by
  intro n hn
  refine ⟨fun Γ hΓ => ⟨pos_sum hn Γ hΓ, fun x hx => ?_⟩, ?_⟩
  · have hc : IsClosed {x : Fin n → ℝ | 0 ≤ ∑ i, x i} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)
    exact closure_minimal (fun y hy => (pos_sum hn Γ hΓ y hy).le) hc hx
  · let H : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := {x | 0 < ∑ i, x i}
        smul_mem' := fun c hc x hx => by
          simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
          positivity
        add_mem' := fun x hx y hy => by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hx hy ⊢
          linarith }
    have memH : ∀ x, x ∈ H ↔ 0 < ∑ i, x i := fun x => Iff.rfl
    refine ⟨H, ⟨?_, ?_, ?_, ?_⟩, memH⟩
    · exact isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => continuous_apply i)
    · intro h
      have : (0 : Fin n → ℝ) ∈ (H : Set (Fin n → ℝ)) := h ▸ Set.mem_univ _
      rw [SetLike.mem_coe, memH] at this
      simp at this
    · intro σ x hx
      rw [memH] at hx ⊢
      simpa [Function.comp, Equiv.sum_comp σ x] using hx
    · intro x hx
      rw [memH]
      exact Finset.sum_pos (fun i _ => hx i) (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
