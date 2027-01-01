import OMAStatements.S_arxiv_1810_03178_c2
import Mathlib

namespace Pf181003178
open OMA.S_arxiv_1810_03178_c2

theorem dist {A : Type} (m : A → A → A → A) (hm : IsMajority m) (θ φ ψ : Setoid A)
    (hθ : Compat m θ) (hφ : Compat m φ) (hψ : Compat m ψ) :
    θ ⊓ (φ ⊔ ψ) ≤ (θ ⊓ φ) ⊔ (θ ⊓ ψ) := by
  rw [Setoid.le_def]
  intro a b hab
  obtain ⟨hθab, hj0⟩ := Setoid.inf_iff_and.1 hab
  have hj : Relation.EqvGen (fun x y => φ x y ∨ ψ x y) a b := by
    have e := Setoid.sup_eq_eqvGen φ ψ
    rw [e] at hj0
    exact hj0
  set T := (θ ⊓ φ) ⊔ (θ ⊓ ψ)
  have toA : ∀ x, θ (m a x b) a := by
    intro x
    have := hθ a a x x b a (θ.refl' a) (θ.refl' x) (θ.symm' hθab)
    rwa [(hm a x).2.1] at this
  have claim : ∀ x y, Relation.EqvGen (fun x y => φ x y ∨ ψ x y) x y → T (m a x b) (m a y b) := by
    intro x y h
    induction h with
    | rel x y hr =>
      have h1 : θ (m a x b) (m a y b) := θ.trans' (toA x) (θ.symm' (toA y))
      rcases hr with hr | hr
      · have h2 := hφ a a x y b b (φ.refl' a) hr (φ.refl' b)
        exact (le_sup_left : θ ⊓ φ ≤ T) (Setoid.inf_iff_and.2 ⟨h1, h2⟩)
      · have h2 := hψ a a x y b b (ψ.refl' a) hr (ψ.refl' b)
        exact (le_sup_right : θ ⊓ ψ ≤ T) (Setoid.inf_iff_and.2 ⟨h1, h2⟩)
    | refl x => exact T.refl' _
    | symm x y _ ih => exact T.symm' ih
    | trans x y z _ _ ih1 ih2 => exact T.trans' ih1 ih2
  have := claim a b hj
  rwa [(hm a b).1, (hm b a).2.2] at this

end Pf181003178

open Pf181003178 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03178_c2.main := by
  intro A m hm θ φ ψ hθ hφ hψ
  have hd := dist m hm θ φ ψ hθ hφ hψ
  refine ⟨hd, fun h => le_antisymm (inf_le_inf_left θ le_sup_left) ?_⟩
  calc θ ⊓ (φ ⊔ ψ) ≤ (θ ⊓ φ) ⊔ (θ ⊓ ψ) := hd
    _ = θ ⊓ φ := by rw [← h, sup_idem]
