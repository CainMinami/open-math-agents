import OMAStatements.S_mo_293113_c2
import Mathlib

namespace CT293113
open OMA.S_mo_293113_c2 Matrix

variable {G : Type} [Group G] {D N : ℕ} (ρ : G →* unitaryGroup (Fin D) ℂ) (g : Fin N → G)

/-- The trace pairing. -/
noncomputable def B (D : ℕ) : LinearMap.BilinForm ℂ (Mat D) :=
  LinearMap.mk₂ ℂ (fun X A => (A * X).trace) (by intros; simp [mul_add]) (by intros; simp)
    (by intros; simp [add_mul]) (by intros; simp)

lemma B_apply (X A : Mat D) : B D X A = (A * X).trace := rfl

lemma B_refl : (B D).IsRefl := fun X A h => (trace_mul_comm X A).trans h

lemma B_nondeg : (B D).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft B_refl).2 fun X hX => ?_
  refine Matrix.ext_iff_trace_mul_left.2 fun A => ?_
  have := hX A
  rw [B_apply] at this
  simpa using this

lemma orth_eq : orth ρ g = (B D).orthogonal (opSpan ρ g) := by
  ext A
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro hA X hX
    change B D X A = 0
    induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact hA p.1 p.2
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro hA i a
    exact hA _ (Submodule.subset_span ⟨(i, a), rfl⟩)

lemma clause1 : Module.finrank ℂ (orth ρ g) + Module.finrank ℂ (opSpan ρ g) = D ^ 2 := by
  rw [orth_eq, LinearMap.BilinForm.finrank_orthogonal B_nondeg, Nat.sub_add_cancel (Submodule.finrank_le _),
    Module.finrank_matrix]
  simp [pow_two]

lemma clause2a {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (σ : Representation ℂ G W)
    (P : Mat D →ₗ[ℂ] W) (h : ∀ h X, P ((ρ h : Mat D) * X * (ρ h : Mat D)ᴴ) = σ h (P X)) :
    Module.finrank ℂ ((opSpan ρ g).map P) ≤ N * Module.finrank ℂ ((diag D).map P) := by
  let Ψ : (Fin N → (diag D).map P) →ₗ[ℂ] W :=
    ∑ a, σ (g a) ∘ₗ ((diag D).map P).subtype ∘ₗ LinearMap.proj a
  have hle : (opSpan ρ g).map P ≤ LinearMap.range Ψ := by
    rw [opSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨i, a⟩, rfl⟩, rfl⟩
    refine ⟨Pi.single a ⟨P (Matrix.single i i 1),
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)⟩, ?_⟩
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, op, h]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  calc _ ≤ Module.finrank ℂ (LinearMap.range Ψ) := Submodule.finrank_mono hle
    _ ≤ _ := LinearMap.finrank_range_le Ψ
    _ = _ := by rw [Module.finrank_pi_fintype]; simp

lemma clause2 {L : Type} [Fintype L] (W : L → Type) [∀ l, AddCommGroup (W l)] [∀ l, Module ℂ (W l)]
    [∀ l, FiniteDimensional ℂ (W l)] (S : Submodule ℂ (Mat D)) (P : ∀ l, Mat D →ₗ[ℂ] W l)
    (hi : ∀ X, (∀ l, P l X = 0) → X = 0) :
    Module.finrank ℂ S ≤ ∑ l, Module.finrank ℂ (S.map (P l)) := by
  let Φ : S →ₗ[ℂ] (∀ l, S.map (P l)) := LinearMap.pi fun l => (P l).submoduleMap S
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    apply Subtype.ext
    exact hi _ fun l => congrArg Subtype.val (congrFun hX l)
  have := LinearMap.finrank_le_finrank_of_injective hΦ
  rwa [Module.finrank_pi_fintype] at this

lemma sum_op (a : Fin N) : ∑ i, op ρ g i a = 1 := by
  simp only [op]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have : ∑ i : Fin D, Matrix.single i i (1 : ℂ) = 1 := by
    ext x y
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  rw [this, mul_one]
  exact Matrix.mem_unitaryGroup_iff.1 (ρ (g a)).2

lemma clause4 : Module.finrank ℂ (opSpan ρ g) ≤ N * (D - 1) + 1 := by
  rcases D with _ | d
  · have : Module.finrank ℂ (opSpan ρ g) ≤ _ := Submodule.finrank_le _
    simp [Module.finrank_matrix] at this
    rw [this, finrank_bot]; omega
  let f : Option (Fin N × Fin d) → Mat (d + 1) := fun o => o.elim 1 fun p => op ρ g p.2.succ p.1
  have hle : opSpan ρ g ≤ Submodule.span ℂ (Set.range f) := by
    rw [opSpan, Submodule.span_le]
    rintro _ ⟨⟨i, a⟩, rfl⟩
    have hs : ∀ j : Fin d, op ρ g j.succ a ∈ Submodule.span ℂ (Set.range f) :=
      fun j => Submodule.subset_span ⟨some (a, j), rfl⟩
    refine Fin.cases ?_ hs i
    have h := sum_op ρ g a
    rw [Fin.sum_univ_succ] at h
    change op ρ g 0 a ∈ _
    rw [eq_sub_of_add_eq h]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨none, rfl⟩) (Submodule.sum_mem _ fun j _ => hs j)
  calc _ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card (Option (Fin N × Fin d)) := finrank_range_le_card f
    _ = _ := by simp

end CT293113

open OMA.S_mo_293113_c2 CT293113 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_293113_c2.main := by
  intro G _ D N ρ g
  refine ⟨clause1 ρ g, ?_, clause4 ρ g, ?_⟩
  · intro L _ W _ _ _ σ P hP
    refine ⟨fun hi => ?_, fun l hl ht => ?_⟩
    · refine (clause2 W (opSpan ρ g) P hi).trans (Finset.sum_le_sum fun l _ => le_min ?_ (Submodule.finrank_le _))
      exact clause2a ρ g (σ l) (P l) (hP l)
    · have := clause2a ρ g (σ l) (P l) (hP l)
      rw [ht, Submodule.map_top, LinearMap.range_eq_top.2 hl, finrank_top] at this
      exact this
  · intro hD ht
    have h := clause4 ρ g
    rw [ht, finrank_top, Module.finrank_matrix] at h
    obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
    simp at h
    by_contra hc
    have : N ≤ d + 1 := by omega
    have := Nat.mul_le_mul_right d this
    nlinarith
