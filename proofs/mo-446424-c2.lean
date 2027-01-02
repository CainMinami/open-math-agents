import OMAStatements.S_mo_446424_c2
import Mathlib

namespace W446424
open OMA.S_mo_446424_c2

private lemma symm (A m x : ℕ) (h : x ∈ S A m) : m - x ∈ S A m := by
  simp only [S, Finset.mem_filter, Finset.mem_Ioo] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e : (m - x) ^ 2 % m = x ^ 2 % m := by
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast [Nat.cast_sub h2.le]
    simp
  exact ⟨⟨by omega, by omega⟩, e ▸ h3⟩

private lemma small (A m x : ℕ) (hA : A < m) (h1 : 1 ≤ x) (h2 : x ^ 2 ≤ A) : x ∈ S A m := by
  have hx : x ≤ x ^ 2 := by nlinarith
  simp only [S, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨⟨by omega, by omega⟩, by nlinarith, h2⟩

private lemma castEq {p : ℕ} [Fact p.Prime] (x : ℕ) (hx : x < p) (y : ZMod p) : (x : ZMod p) = y ↔ x = y.val := by
  constructor
  · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
  · rintro rfl; exact ZMod.natCast_zmod_val y

open Classical in
private lemma count (p a : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (ha1 : 1 ≤ a) (ha : a < p) :
    (roots p a).card = if IsSquare (a : ZMod p) then 2 else 0 := by
  have := Fact.mk hp
  have key : ∀ x, x < p → (x ^ 2 % p = a ↔ (x : ZMod p) ^ 2 = (a : ZMod p)) := fun x hx => by
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by omega) h; omega
  split_ifs with hs
  · obtain ⟨y, hy⟩ := hs
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; exact ha0 hy
    have hne : y ≠ -y := by
      intro e
      have h3 : (2 : ZMod p) * y = 0 := by linear_combination e
      have h4 : (2 : ZMod p) ≠ 0 := by
        have : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hd
          exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd)
        simpa using this
      exact hy0 ((mul_eq_zero.1 h3).resolve_left h4)
    have hr : roots p a = {y.val, (-y).val} := by
      ext x
      simp only [roots, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hx⟩, h⟩
        rw [key x hx, hy, ← sq, sq_eq_sq_iff_eq_or_eq_neg] at h
        rcases h with h | h
        · exact Or.inl ((castEq x hx _).1 h)
        · exact Or.inr ((castEq x hx _).1 h)
      · rintro (rfl | rfl)
        · refine ⟨⟨(ZMod.val_pos).2 hy0, ZMod.val_lt _⟩, ?_⟩
          rw [key _ (ZMod.val_lt _), ZMod.natCast_zmod_val, hy, sq]
        · refine ⟨⟨(ZMod.val_pos).2 (neg_ne_zero.2 hy0), ZMod.val_lt _⟩, ?_⟩
          rw [key _ (ZMod.val_lt _), ZMod.natCast_zmod_val, hy, neg_sq, sq]
    rw [hr, Finset.card_pair]
    exact fun e => hne (ZMod.val_injective p e)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [roots, Finset.mem_filter, Finset.mem_Ioo] at hx
    rw [key x hx.1.2] at hx
    exact hs ⟨x, by rw [← hx.2, sq]⟩

end W446424

open Classical OMA.S_mo_446424_c2 W446424 in
theorem OMA.solution : type_of% @OMA.S_mo_446424_c2.main := by
  refine ⟨symm, small, count, fun p A hp h2 hA => ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x ^ 2 % p) (s := S A p) (t := Finset.Icc 1 A)
    (fun x hx => by rw [Finset.mem_coe, S, Finset.mem_filter] at hx; exact hx.2)]
  have : ∀ a ∈ Finset.Icc 1 A, ((S A p).filter fun x => x ^ 2 % p = a).card =
      if IsSquare (a : ZMod p) then 2 else 0 := fun a ha => by
    rw [Finset.mem_Icc] at ha
    rw [← count p a hp h2 ha.1 (by omega)]
    congr 1
    ext x
    simp only [S, roots, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega, by omega⟩, h3⟩
  rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
  simp [mul_comm]
