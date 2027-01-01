import OMAReductions.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n M
  let S := fun j : Fin n => univ.filter (fun f : Fin n → Fin n => ∀ i, f i ≠ j)
  let w := fun f : Fin n → Fin n => ∏ i, M (f i) i
  have surj (f : Fin n → Fin n) :
      f ∈ (univ.inf fun j => (S j)ᶜ) ↔ Function.Surjective f := by
    simp [Finset.mem_inf, S, Function.Surjective]
  have hp : M.permanent = ∑ f ∈ (univ.inf fun j => (S j)ᶜ), w f := by
    unfold Matrix.permanent
    apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
    · exact fun σ _ => (surj σ).mpr σ.surjective
    · intro σ _ τ _ he
      exact Equiv.ext (congrFun he)
    · intro f hf
      have hb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨(surj f).mp hf, rfl⟩
      exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
    · intro σ _
      rfl
  rw [hp, inclusion_exclusion_sum_inf_compl]
  refine sum_congr rfl fun s _ => ?_
  have ht : s.inf S = Fintype.piFinset (fun _ : Fin n => sᶜ) := by
    ext f
    simp only [mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    exact ⟨fun h i hi => h _ hi i rfl, fun h j hj i hij => h i (hij.symm ▸ hj)⟩
  rw [ht, prod_univ_sum (fun _ : Fin n => sᶜ) (fun i j => M j i), zsmul_eq_mul]
  simp [w]
