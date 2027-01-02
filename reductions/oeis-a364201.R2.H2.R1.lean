import OMAReductions.R_oeis_a364201_R2
import Mathlib

/-!
Look only at the first prefix covering all binary factors through 16m².
A full dyadic block of equal-length words needs distinct leading ones.
Thus the prefix has more than 4m² ones. Some newly covered word lies
inside the last term or straddles the last join.
-/

-- Source: https://oeis.org/A364201
-- Credit: Sudharsan Rajendiran (statement), @huynd2210 (reduction #406476)

namespace OMA.R_oeis_a364201_R2_H2_R1

open OMA.S_oeis_a364201 Finset
open OMA.R_oeis_a364201_R2 (digits_length_of_bounds high_bits a_succ)

-- Two binary words of the same length starting at the same place coincide.
private theorem starts (k : ℕ) (w : List ℕ) (S : Finset ℕ)
    (size : ∀ x ∈ S, (bin x).length = k+1)
    (lead : ∀ x ∈ S, List.IsPrefix [1] (bin x))
    (hit : ∀ x ∈ S, List.IsInfix (bin x) w) : S.card ≤ w.count 1 := by
  induction w generalizing S with
  | nil =>
    have empty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := (hit x hx).length_le
      rw [size x hx, List.length_nil] at h
      omega
    simp [empty]
  | cons d w ih =>
    by_cases h : ∃ x ∈ S, List.IsPrefix (bin x) (d :: w)
    · obtain ⟨x, hx, first⟩ := h
      have hd : d = 1 := by
        obtain ⟨rest, eq⟩ := (lead x hx).trans first
        exact (List.cons.inj eq).1.symm
      subst d
      have tail : ∀ y ∈ S.erase x, List.IsInfix (bin y) w := by
        intro y hy
        obtain ⟨hne, hys⟩ := Finset.mem_erase.mp hy
        refine (List.infix_cons_iff.mp (hit y hys)).resolve_left ?_
        intro hy'
        have front (z : ℕ) (hz : z ∈ S) (p : List.IsPrefix (bin z) (1 :: w)) :
            (1 :: w).take (k+1) = bin z := by
          obtain ⟨u, hu⟩ := p
          rw [← hu]
          exact List.take_left' (size z hz)
        have eq := (front y hys hy').symm.trans (front x hx first)
        apply hne
        apply (Nat.digits_inj_iff (b := 2)).mp
        simpa [bin] using congrArg List.reverse eq
      have hcard := ih (S.erase x)
        (fun y hy => size y (mem_of_mem_erase hy))
        (fun y hy => lead y (mem_of_mem_erase hy)) tail
      rw [Finset.card_erase_of_mem hx] at hcard
      rw [List.count_cons_self]
      omega
    · have hcard := ih S size lead (fun x hx =>
        (List.infix_cons_iff.mp (hit x hx)).resolve_left (fun p => h ⟨x,hx,p⟩))
      rw [List.count_cons]
      exact hcard.trans (Nat.le_add_right _ _)

private theorem many (m : ℕ) (hm : 0 < m) (w : List ℕ)
    (all : ∀ x : ℕ, 0 < x → x ≤ 16*m^2 → List.IsInfix (bin x) w) :
    4*m^2 < w.count 1 := by
  let k := (8*m^2).log2
  obtain ⟨low, high⟩ := (Nat.log2_eq_iff (show 8*m^2 ≠ 0 by positivity)).mp
    (rfl : (8*m^2).log2 = k)
  rw [pow_succ 2 k] at high
  have large : 4*m^2 < 2^k := by omega
  let S : Finset ℕ := Ico (2^k) (2^(k+1))
  have b : S.card ≤ w.count 1 := by
    apply starts k
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
      rw [bin, List.length_reverse]
      exact digits_length_of_bounds h₁ h₂
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
      rw [show [1] = bin 1 by decide +kernel]
      exact high_bits (k := k) (by decide) (by simpa using h₁)
        (by rw [pow_succ] at h₂; omega)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
      rw [pow_succ] at h₂
      exact all x (lt_of_lt_of_le (by positivity) h₁) (by omega)
  dsimp only [S] at b
  rw [Nat.card_Ico, pow_succ 2 k, Nat.mul_two, Nat.add_sub_cancel] at b
  exact large.trans_le b

def H1 : Prop := ∀ m n x : ℕ, 0 < m → 0 < x → x ≤ 16*m^2 →
    4*m^2 < ((terms (n+1)).flatMap bin).count 1 →
    (∀ y : ℕ, 0 < y → y ≤ 16*m^2 → List.IsInfix (bin y) ((terms (n+1)).flatMap bin)) →
    ¬ List.IsInfix (bin x) ((terms n).flatMap bin) →
    List.IsInfix (bin x) (bin (a (n+1))) → m ∈ terms (n+1)

def H2 : Prop := ∀ m n x : ℕ, 0 < m → 0 < x → x ≤ 16*m^2 →
    4*m^2 < ((terms (n+1)).flatMap bin).count 1 →
    (∀ y : ℕ, 0 < y → y ≤ 16*m^2 → List.IsInfix (bin y) ((terms (n+1)).flatMap bin)) →
    ¬ List.IsInfix (bin x) ((terms n).flatMap bin) →
    (∃ u v : List ℕ, u ≠ [] ∧ v ≠ [] ∧ bin x = u ++ v ∧
      List.IsSuffix u ((terms n).flatMap bin) ∧ List.IsPrefix v (bin (a (n+1)))) → m ∈ terms (n+1)

theorem main : H1 → H2 → OMA.R_oeis_a364201_R2.H2 := by
  intro inside across m n hm missing
  by_contra! covered
  apply missing
  clear missing
  induction n with
  | zero =>
    have h := many m hm _ covered
    simp [terms] at h
  | succ n ih =>
    by_cases old : ∀ x : ℕ, 0 < x → x ≤ 16*m^2 → List.IsInfix (bin x) ((terms n).flatMap bin)
    · exact (OMA.R_oeis_a364201_R2.terms_prefix (Nat.le_succ n)).subset (ih old)
    push Not at old
    obtain ⟨x, hx, lim, fresh⟩ := old
    have big := many m hm _ covered
    have hit := covered x hx lim
    rw [show (terms (n+1)).flatMap bin = (terms n).flatMap bin ++ bin (a (n+1)) by
      simp [terms, a_succ]] at hit
    rcases List.infix_append_iff_ne_nil.mp hit with prev | last | joint
    · exact False.elim (fresh prev)
    · exact inside m n x hm hx lim big covered fresh last
    · exact across m n x hm hx lim big covered fresh joint

end OMA.R_oeis_a364201_R2_H2_R1
