import OMAStatements.S_mo_66962_c2
import Mathlib

namespace W10_mo66962

open Polynomial

theorem fin_of_multiset (s : Multiset ℂ) :
    ∀ m : ℕ, Multiset.card s = m →
      ∃ b : Fin m → ℂ, ∏ k, (X - C (b k)) = (s.map fun t => X - C t).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    intro m hm
    simp at hm
    subst hm
    exact ⟨Fin.elim0, by simp⟩
  | cons a s ih =>
    intro m hm
    rw [Multiset.card_cons] at hm
    subst hm
    obtain ⟨b, hb⟩ := ih _ rfl
    refine ⟨Fin.cons a b, ?_⟩
    rw [Fin.prod_univ_succ, Multiset.map_cons, Multiset.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hb]

theorem part1 (n : ℕ) (a : Fin n → ℂ) :
    ∃ b : Fin (n - 1) → ℂ, (a, b) ∈ OMA.S_mo_66962_c2.V n := by
  set P : ℂ[X] := ∏ k, (X - C (a k)) with hP
  have hmon : P.Monic := monic_prod_X_sub_C a Finset.univ
  have hdeg : P.natDegree = n := by
    rw [hP, natDegree_finsetProd_X_sub_C_eq_card]; simp
  set D := derivative P with hD
  have hDdeg : D.natDegree = n - 1 := by rw [hD, natDegree_derivative, hdeg]
  have hDlc : D.leadingCoeff = (n : ℂ) := by
    rw [hD, leadingCoeff_derivative, hmon.leadingCoeff, hdeg, one_mul]
  have hroots : Multiset.card D.roots = D.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  obtain ⟨b, hb⟩ := fin_of_multiset D.roots (n - 1) (by rw [hroots, hDdeg])
  refine ⟨b, ?_⟩
  show derivative (∏ k, (X - C (a k))) = C (n : ℂ) * ∏ k, (X - C (b k))
  rw [← hP, ← hD, hb, ← hDlc, hfac]

theorem part2 :
    OMA.S_mo_66962_c2.V 2 =
      Set.range (fun y : Fin 2 → ℂ => (y, fun _ : Fin (2 - 1) => (y 0 + y 1) / 2)) := by
  ext ⟨a, b⟩
  simp only [OMA.S_mo_66962_c2.V, Set.mem_setOf_eq, Set.mem_range, Prod.mk.injEq]
  have hL : derivative (∏ k : Fin 2, (X - C (a k))) = 2 * X - C (a 0 + a 1) := by
    rw [Fin.prod_univ_two, derivative_mul]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, mul_one, C_add]
    ring
  have hR' : ∀ c : Fin 1 → ℂ,
      C ((2 : ℕ) : ℂ) * ∏ k : Fin 1, (X - C (c k)) = 2 * X - C (2 * c 0) := by
    intro c
    rw [Fin.prod_univ_one, C_mul]
    simp only [Nat.cast_ofNat]
    rw [show (C (2 : ℂ)) = (2 : ℂ[X]) from rfl]
    ring
  have hR : C ((2 : ℕ) : ℂ) * ∏ k : Fin (2 - 1), (X - C (b k)) = 2 * X - C (2 * b 0) :=
    hR' b
  rw [hL, hR]
  constructor
  · intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    simp only [coeff_sub, coeff_C_zero, mul_coeff_zero, coeff_X_zero, mul_zero, zero_sub,
      neg_inj] at h0
    refine ⟨a, rfl, ?_⟩
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; simp at this ⊢)
    subst hi
    linear_combination h0 / 2
  · rintro ⟨y, rfl, rfl⟩
    congr 2
    ring
end W10_mo66962

theorem OMA.solution : type_of% @OMA.S_mo_66962_c2.main :=
  ⟨W10_mo66962.part1, W10_mo66962.part2⟩
