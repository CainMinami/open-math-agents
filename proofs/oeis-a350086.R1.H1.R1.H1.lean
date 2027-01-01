import OMAReductions.R_oeis_a350086_R1_H1_R1
import Mathlib

/-!
# Prescribing composite values without losing local admissibility

At each step restrict the progression parameter to a residue modulo a fresh
prime q. This preserves the full old range modulo every other prime. At q
the new bad form vanishes and every good coefficient differs from the bad
coefficient even after reduction. The extra shift by q makes q a proper divisor.
-/

namespace Progression350086
open Finset

theorem solve_linear {q v : ℕ} (hq : q.Prime) (hv : ¬ q ∣ v) (u y : ℕ) :
    ∃ x : ℕ, (u : ZMod q) + v*x = (y : ZMod q) := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h : (v : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  refine ⟨(((y : ZMod q)-u)/v).val, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ h]
  ring

theorem other_coeff {A : Finset ℕ} {b q z : ℕ} (hq : q.Prime)
    (hb : b < q) (hA : ∀ a ∈ A, a < q) (hba : b ∉ A)
    (hz : q ∣ b*z+1) : ¬ q ∣ z ∧ ∀ a ∈ A, ¬ q ∣ a*z+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_zero_iff] at hz
  push_cast at hz
  have hzn : (z : ZMod q) ≠ 0 := by
    intro h
    simp [h] at hz
  refine ⟨fun h => hzn ((ZMod.natCast_eq_zero_iff _ _).mpr h), ?_⟩
  intro a ha h
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast at h
  have e : (a : ZMod q) = b :=
    mul_right_cancel₀ hzn (add_right_cancel (h.trans hz.symm))
  have ee := congrArg ZMod.val e
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hA a ha),
    Nat.mod_eq_of_lt hb] at ee
  exact hba (ee ▸ ha)

theorem transfer {A : Finset ℕ} {u v x y r : ℕ}
    (e : (x : ZMod r) = y)
    (good : ¬ r ∣ u+v*y ∧ ∀ d ∈ A, ¬ r ∣ d*(u+v*y)+1) :
    ¬ r ∣ u+v*x ∧ ∀ d ∈ A, ¬ r ∣ d*(u+v*x)+1 := by
  constructor
  · intro h
    apply good.1
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    push_cast at h ⊢
    rwa [e] at h
  · intro d hd h
    apply good.2 d hd
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    push_cast at h ⊢
    rwa [e] at h

end Progression350086

open Progression350086 Finset

theorem OMA.solution : OMA.R_oeis_a350086_R1_H1_R1.H1 := by
  intro A B hb hdis hadm
  induction B using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, by decide, ?_, by simp⟩
    simpa using hadm
  | @insert b B _ ih =>
    have hba : b ∉ A := fun h => Finset.disjoint_left.mp hdis h (mem_insert_self _ _)
    have hbp : 0 < b := hb b (mem_insert_self _ _)
    obtain ⟨u, v, hv, local_ok, composites⟩ :=
      ih (fun a ha => hb a (mem_insert_of_mem ha))
        (Finset.disjoint_left.mpr fun _ ha h => Finset.disjoint_left.mp hdis ha (mem_insert_of_mem h))
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (A.sup id + b + v + 1)
    have hA (a : ℕ) (ha : a ∈ A) : a < q := by
      have : a ≤ A.sup id := Finset.le_sup (f := id) ha
      omega
    have nd : ¬ q ∣ b * v := by
      intro h
      rcases prime.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd hbp h
        omega
      · have := Nat.le_of_dvd hv h
        omega
    obtain ⟨x, hx⟩ := solve_linear prime nd (b*u+1) 0
    let w := u+v*(x+q)
    have eq (t : ℕ) : w + v*q*t = u+v*(x+q+q*t) := by unfold w; ring
    have div (t : ℕ) : q ∣ b*(w+v*q*t)+1 := by
      rw [eq, ← ZMod.natCast_eq_zero_iff]
      push_cast at hx ⊢
      rw [ZMod.natCast_self]
      linear_combination hx
    refine ⟨w, v*q, Nat.mul_pos hv prime.pos, ?_, ?_⟩
    · intro r hr
      by_cases h : r = q
      · subst r
        exact ⟨0, other_coeff prime (by omega) hA hba (div 0)⟩
      have hn : ¬ r ∣ q := fun e => h ((Nat.dvd_prime prime).mp e |>.resolve_left hr.ne_one)
      obtain ⟨y, hy⟩ := local_ok r hr
      obtain ⟨t, ht⟩ := solve_linear hr hn (x+q) y
      refine ⟨t, ?_⟩
      rw [eq]
      exact transfer (by push_cast; simpa only [Nat.cast_add] using ht) hy
    · intro a ha t
      rcases mem_insert.mp ha with rfl | h
      · intro hp
        have hq' := ((Nat.dvd_prime hp).mp (div t)).resolve_left prime.ne_one
        have hl : q ≤ w+v*q*t := by
          have := Nat.le_mul_of_pos_left (x+q) hv
          unfold w
          omega
        have := Nat.le_mul_of_pos_left (w+v*q*t) hbp
        omega
      · rw [eq]
        exact composites a h _

