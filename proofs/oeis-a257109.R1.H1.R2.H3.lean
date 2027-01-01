import OMAReductions.R_oeis_a257109_R1_H1_R2
import Mathlib

namespace PigeonB

lemma box {m : ℕ} (hm : 0 < m) (r : ZMod m) :
    ∃ a b : ℤ, (a : ZMod m) = (b : ZMod m)*r ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ a.natAbs ≤ m.sqrt ∧ b.natAbs ≤ m.sqrt := by
  let : NeZero m := ⟨hm.ne'⟩
  let f := fun p : Fin (m.sqrt+1) × Fin (m.sqrt+1) => (p.1.val : ZMod m) - p.2.val * r
  have small : Fintype.card (ZMod m) < Fintype.card (Fin (m.sqrt+1) × Fin (m.sqrt+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.lt_succ_sqrt' m
  obtain ⟨⟨a,b⟩,⟨c,d⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  dsimp only [f] at eq
  refine ⟨(a.val:ℤ)-c.val,(b.val:ℤ)-d.val,?_,?_,by omega,by omega⟩
  · push_cast
    linear_combination eq
  · by_contra! hz
    exact ne (Prod.ext (show a = c from Fin.ext (by omega)) (show b = d from Fin.ext (by omega)))

lemma norm {m : ℕ} (hm : Odd m) (h : IsSquare (-3 : ZMod m)) :
    ∃ a b : ℕ, m = a^2 + 3*b^2 := by
  have mo := Nat.odd_iff.mp hm
  have pos : 0 < m := by omega
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,b,ha,ne,sa,sb⟩ := box pos r
  have dvd : m ∣ a.natAbs^2 + 3*b.natAbs^2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have key (z : ℤ) : ((z.natAbs : ℕ) : ZMod m)^2 = (z : ZMod m)^2 := by
      have eq : (z.natAbs : ℤ)^2 = z^2 := by rw [Int.natCast_natAbs,sq_abs]
      have h1 := congrArg (fun x : ℤ => (x : ZMod m)) eq
      simp only [Int.cast_pow, Int.cast_natCast] at h1
      exact h1
    push_cast
    rw [key,key,ha]
    linear_combination -(b : ZMod m)^2 * hr
  have hi : m.sqrt^2 ≤ m := Nat.sqrt_le' _
  have ua := (Nat.pow_le_pow_left sa 2).trans hi
  have ub := (Nat.pow_le_pow_left sb 2).trans hi
  have lo : 0 < a.natAbs^2 + 3*b.natAbs^2 := by
    rcases ne with ha'|hb'
    · have : 0 < a.natAbs := by omega
      positivity
    · have : 0 < b.natAbs := by omega
      positivity
  obtain ⟨k,eq⟩ := dvd
  have small : k ≤ 4 := by
    exact Nat.le_of_mul_le_mul_left (show m*k ≤ m*4 by omega) pos
  have sq4 (u : ℕ) : u^2 % 4 = 0 ∨ u^2 % 4 = 1 := by
    have t : ∀ i < 4, i^2 % 4 = 0 ∨ i^2 % 4 = 1 := by decide
    have e := Nat.pow_mod u 2 4
    rw [e]
    exact t (u%4) (Nat.mod_lt _ (by decide))
  interval_cases k
  · simp at eq
    omega
  · exact ⟨a.natAbs,b.natAbs,by omega⟩
  · have := sq4 a.natAbs
    have := sq4 b.natAbs
    omega
  · have dv : 3 ∣ a.natAbs := Nat.prime_three.dvd_of_dvd_pow (n:=2) (by omega)
    obtain ⟨t,ht⟩ := dv
    rw [ht] at eq
    exact ⟨b.natAbs,t,by nlinarith only [eq]⟩
  · exact ⟨a.natAbs,0,by simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]; omega⟩
end PigeonB

theorem OMA.solution : OMA.R_oeis_a257109_R1_H1_R2.H3 := fun _ => PigeonB.norm
