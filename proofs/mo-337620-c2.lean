import OMAStatements.S_mo_337620_c2
import Mathlib

namespace W3hPL
open OMA.S_mo_337620_c2

lemma comm {n : ℕ} (x y : Pic n) : dot x y = dot y x := by
  unfold dot
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma addl {n : ℕ} (x y z : Pic n) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma smull {n : ℕ} (c : ℤ) (x z : Pic n) : dot (c • x) z = c * dot x z := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sub,
    Finset.mul_sum, mul_assoc]

lemma subl {n : ℕ} (x y z : Pic n) : dot (x - y) z = dot x z - dot y z := by
  have := addl (x - y) y z
  rw [sub_add_cancel] at this
  omega

lemma addr {n : ℕ} (x y z : Pic n) : dot z (x + y) = dot z x + dot z y := by
  rw [comm, addl, comm x, comm y]

lemma smulr {n : ℕ} (c : ℤ) (x z : Pic n) : dot z (c • x) = c * dot z x := by
  rw [comm, smull, comm x]

lemma subr {n : ℕ} (x y z : Pic n) : dot z (x - y) = dot z x - dot z y := by
  rw [comm, subl, comm x, comm y]

lemma nz {n : ℕ} {e : Pic n} (h : dot e e = -1) : e ≠ 0 := by
  rintro rfl
  simp [dot] at h

lemma inv {n : ℕ} {r : Pic n} (h : dot r r = -2) : Function.Involutive (T r) := by
  intro x
  have : dot (x + dot x r • r) r = - dot x r := by rw [addl, smull, h]; ring
  unfold T
  rw [this, neg_smul, add_neg_cancel_right]

lemma iso {n : ℕ} {r : Pic n} (h : dot r r = -2) (x y : Pic n) :
    dot (T r x) (T r y) = dot x y := by
  unfold T
  rw [addl, addr, addr, smull, smulr, smull, smulr, h, comm r y]
  ring

end W3hPL

open OMA.S_mo_337620_c2 W3hPL in
theorem OMA.solution : type_of% @OMA.S_mo_337620_c2.main := by
  intro n
  refine ⟨fun e he => ⟨fun hi => ?_, fun h => ?_⟩, fun r hr => ?_, fun e e' he he' h => ?_⟩
  · apply nz he.1
    apply hi
    have h0 : dot (0 : Pic n) e = 0 := by simp [dot]
    simp only [T, he.1, h0]
    simp
  · rw [comm, he.2, add_eq_left] at h
    rcases smul_eq_zero.mp h with h | h
    · norm_num at h
    · exact nz he.1 h
  · have hK : T r (K n) = K n := by
      unfold T
      rw [comm, hr.2, zero_smul, add_zero]
    have hm : Set.MapsTo (T r) {e | IsLine e} {e | IsLine e} := by
      intro e he
      refine ⟨by rw [iso hr.1]; exact he.1, ?_⟩
      conv_lhs => rw [← hK]
      rw [iso hr.1]
      exact he.2
    refine ⟨inv hr.1, iso hr.1, hK, hm, (inv hr.1).injective.injOn, ?_⟩
    intro e he
    exact ⟨T r e, hm he, inv hr.1 e⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [subl, subr, subr, he.1, he'.1, comm e' e, h]; norm_num
    · rw [subl, he.2, he'.2]; norm_num
    · unfold T
      rw [subr, he.1, h]; simp
    · unfold T
      rw [subr, he'.1, comm e' e, h]; simp
