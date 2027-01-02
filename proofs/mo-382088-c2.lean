import OMAStatements.S_mo_382088_c2
import Mathlib.Init

open OMA.S_mo_382088_c2

private theorem supportBound {V : Type} [DecidableEq V] (N : V → V → Bool)
    (f : V → V) (hf : ∀ x y, N (f x) (f y) = N x y) (x : V) (L : List V) :
    L.countP (N x) + L.countP (N (f x)) ≤ 2 * common L N x (f x) + moved L f := by
  unfold common moved
  induction L with
  | nil => simp
  | cons y L ih =>
    simp only [List.countP_cons]
    simp at ih
    by_cases hy : f y = y
    · have h := hf x y
      rw [hy] at h
      cases hx : N x y <;> simp [h, hy, hx] <;> omega
    · cases hx : N x y <;> cases hz : N (f x) y <;> simp [hy] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_382088_c2.main := by
  intro V _ L N f _ _ hf
  refine ⟨fun x => supportBound N f hf x L, ?_⟩
  intro deg hcommon hadj
  constructor
  · rintro ⟨x, hx⟩
    have h := supportBound N f hf x L
    rw [deg, deg] at h
    have h₁ := hcommon x (f x) (fun e => hx e.symm)
    omega
  · rintro ⟨x, hx⟩
    have h := supportBound N f hf x L
    rw [deg, deg, hadj x (f x) hx] at h
    omega
