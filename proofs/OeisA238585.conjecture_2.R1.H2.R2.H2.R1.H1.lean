import OMAReductions.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1
import Mathlib

/-! # The square correction for the prime-indexed norms -/

open Finset
open scoped Classical

private theorem primeLegSquare {x a r : ℕ} (hx : x.Prime) (ha : 0 < a)
    (he : x^2+a^2 = r^2) : r = a+1 ∧ x^2 = 2*a+1 := by
  have hlt : a < r := by nlinarith [hx.two_le]
  have hs : x < r+a := by nlinarith
  have hmul : (r-a)*(r+a) = x*x := by
    have := Nat.sub_add_cancel hlt.le
    nlinarith
  have hd : r-a ∣ x*x := ⟨r+a, hmul.symm⟩
  have hsmall : r-a < x := by
    by_contra! hh
    exact (Nat.mul_lt_mul_of_pos_left hs hx.pos).not_ge
      (by rw [← hmul]; exact Nat.mul_le_mul_right _ hh)
  have hone : r-a = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hqx : q ∣ x := (hq.dvd_mul.mp (hqd.trans hd)).elim id id
    have heq := (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx
    have := Nat.le_of_dvd (by omega : 0 < r-a) hqd
    omega
  have hr : r = a+1 := by omega
  exact ⟨hr, by rw [hr] at he; nlinarith⟩

private theorem normSquareIff {x a : ℕ} (hx : x.Prime) (ha : 0 < a) :
    IsSquare (x^2+a^2) ↔ x^2 = 2*a+1 := by
  constructor
  · rintro ⟨r,hr⟩
    exact (primeLegSquare hx ha (r:=r) (by rw [pow_two r]; exact hr)).2
  · intro h
    exact ⟨a+1, by nlinarith⟩

private theorem squareCorrection (a : ℕ) (ha : 0 < a)
    (S : Finset ℕ) (hs : ∀ p ∈ S, 1 ≤ p) :
    (S.filter fun p => IsSquare (Nat.nth Nat.Prime (p-1)^2+a^2)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hsp,hp⟩ := mem_filter.mp hp
  obtain ⟨hsq,hq⟩ := mem_filter.mp hq
  have he := ((normSquareIff (Nat.prime_nth_prime (p-1)) ha).mp hp).trans
    ((normSquareIff (Nat.prime_nth_prime (q-1)) ha).mp hq).symm
  have hx : Nat.nth Nat.Prime (p-1) = Nat.nth Nat.Prime (q-1) := by nlinarith
  have hi := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hx
  have := hs p hsp
  have := hs q hsq
  omega

private theorem countSquares (a : ℕ) (ha : 0 < a)
    (S : Finset ℕ) (hs : ∀ p ∈ S, 1 ≤ p) :
    (S.filter fun p => IsSquare (Nat.nth Nat.Prime (p-1)^2+a^2)).card =
      if ∃ p ∈ S, Nat.nth Nat.Prime (p-1)^2 = 2*a+1 then 1 else 0 := by
  have hle := squareCorrection a ha S hs
  split
  · rename_i h
    obtain ⟨p,hp,he⟩ := h
    have hpos : 0 < (S.filter fun j => IsSquare (Nat.nth Nat.Prime (j-1)^2+a^2)).card :=
      card_pos.mpr ⟨p, mem_filter.mpr
        ⟨hp,(normSquareIff (Nat.prime_nth_prime (p-1)) ha).mpr he⟩⟩
    omega
  · rename_i h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    exact h ⟨p,hp,(normSquareIff (Nat.prime_nth_prime (p-1)) ha).mp he⟩

/-- A square contributes the unique possible correction. -/
theorem OMA.solution : OMA.R_OeisA238585_conjecture_2_R1_H2_R2_H2_R1.H1 :=
  countSquares
