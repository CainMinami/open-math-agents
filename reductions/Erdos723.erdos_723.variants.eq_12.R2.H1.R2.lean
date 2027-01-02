import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R2

/-
Source: https://www.erdosproblems.com/723 (the order 12 case).
Credit: @djinyus.

In a putative affine plane one can label each of eleven parallel
classes by its intersections with a line from another class. Deleting
that line deletes exactly the constant words. Delete one more point.
The remaining words have distinct entries and any two agree at most once.

This file proves sufficiency. H1 is the open packing search on 131 partial
permutations. H2 is a general sum identity for an injection missing one value.
Each projection gives the same prescription for the final row, coordinate
by coordinate. No choices of missing pairs have to be made in the search.
-/

namespace OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2
open Finset

def H1 : Prop :=
  ∃ w : Fin 131 → (Fin 11 ↪ Fin 12), ∀ x y, x ≠ y →
    ∀ i j, w x i = w y i → w x j = w y j → i = j

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (n : ℕ), Fintype.card G = n+1 →
    ∀ f : Fin n → G, Function.Injective f → ∀ x, f x ≠ (∑ y : G, y) - ∑ z, f z

theorem restore (w : Fin 131 → (Fin 11 ↪ Fin 12))
    (pack : ∀ x y, x ≠ y → ∀ i j, w x i = w y i → w x j = w y j → i = j) :
    ∃ f : Fin 11 → Fin 143 → Fin 12, ∀ i j, i ≠ j →
      Function.Injective (fun x => (f i x, f j x)) := by
  let e := Fintype.equivOfCardEq (α := Fin 143) (β := Fin 131 ⊕ Fin 12) (by simp)
  let a := fun i => Sum.elim (fun x => w x i) (id : Fin 12 → Fin 12)
  refine ⟨fun i x => a i (e x), ?_⟩
  intro i j hij
  suffices h : Function.Injective (fun x => (a i x, a j x)) from h.comp e.injective
  intro x y he
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      by_cases h : x = y
      · rw [h]
      exact (hij (pack x y h i j (congrArg Prod.fst he) (congrArg Prod.snd he))).elim
    | inr y =>
      have h : w x i = y := congrArg Prod.fst he
      have k : w x j = y := congrArg Prod.snd he
      exact (hij ((w x).injective (h.trans k.symm))).elim
  | inr x =>
    cases y with
    | inl y =>
      have h : x = w y i := congrArg Prod.fst he
      have k : x = w y j := congrArg Prod.snd he
      exact (hij ((w y).injective (h.symm.trans k))).elim
    | inr y =>
      exact congrArg Sum.inr (show x = y from congrArg Prod.fst he)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_eq_12_R2.H1 := by
  rintro ⟨w, pack⟩ missing
  obtain ⟨f, hf⟩ := restore w pack
  let t := ∑ x : Fin 12 × Fin 12, x.1
  have swap : (∑ x : Fin 12 × Fin 12, x.2) = t :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun _ => rfl)
  let r := fun i => t - ∑ x, f i x
  have gap (i j) (h : i ≠ j) (x) : (f i x, f j x) ≠ (r i, r j) := by
    have m := missing (Fin 12 × Fin 12) 143 (by simp) (fun z => (f i z, f j z)) (hf i j h) x
    have total : (∑ y : Fin 12 × Fin 12, y) = (t, t) := by
      conv_rhs => rhs; rw [← swap]
      exact (prod_mk_sum (univ : Finset (Fin 12 × Fin 12)) Prod.fst Prod.snd).symm
    rw [total, ← prod_mk_sum univ (f i) (f j)] at m
    exact m
  let e := Fintype.equivOfCardEq (α := Fin 12 × Fin 12) (β := Option (Fin 143)) (by simp)
  let F := fun i x => Option.elim x (r i) (f i)
  refine ⟨fun i x => F i (e x), ?_⟩
  intro i j h
  suffices inject : Function.Injective (fun x => (F i x, F j x)) from inject.comp e.injective
  intro x y eq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y => exact (gap i j h y eq.symm).elim
  | some x =>
    cases y with
    | none => exact (gap i j h x eq).elim
    | some y => exact congrArg some (hf i j h eq)

end OMA.R_Erdos723_erdos_723_variants_eq_12_R2_H1_R2
