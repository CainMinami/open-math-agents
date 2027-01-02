import OMAStatements.S_mo_404703_c2
import Mathlib

namespace MO404703c2
open Polynomial OMA.S_mo_404703_c2

lemma has_iff (P Q : ℤ[X]) :
    HasIntegerValue P Q ↔ ∃ x y : ℤ, Q.eval y ≠ 0 ∧ Q.eval y ∣ P.eval x := by
  unfold HasIntegerValue
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun h => ?_
  have hq : ((Q.eval y : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  constructor
  · rintro ⟨k, hk⟩
    rw [div_eq_iff hq] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [div_eq_iff hq, hk]; push_cast; ring

/-- every integer has a representative in `range |a|` with the same values of `Q` mod `a` -/
lemma rep (a : ℤ) (ha : a ≠ 0) (Q : ℤ[X]) (y : ℤ) :
    ∃ n ∈ Finset.range a.natAbs, a ∣ Q.eval (n : ℤ) - Q.eval y := by
  have h0 := Int.emod_nonneg y ha
  have h1 := Int.emod_lt_abs y ha
  rw [Int.abs_eq_natAbs] at h1
  refine ⟨(y % a).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]; omega
  · rw [Int.toNat_of_nonneg h0]
    refine dvd_trans ?_ (Q.sub_dvd_eval_sub (y % a) y)
    exact ⟨-(y / a), by have := Int.emod_add_mul_ediv y a; linarith⟩

lemma shift (a : ℤ) (ha : a ≠ 0) (Q : ℤ[X]) (hQ : Q ≠ 0) (y : ℤ) :
    ∃ z : ℤ, Q.eval z ≠ 0 ∧ a ∣ Q.eval z - Q.eval y := by
  have hinf : (Set.range fun k : ℤ => y + k * a).Infinite :=
    Set.infinite_range_of_injective fun k l h => by
      have : k * a = l * a := by simpa using h
      exact mul_right_cancel₀ ha this
  obtain ⟨z, ⟨k, rfl⟩, hz⟩ := hinf.exists_notMem_finset Q.roots.toFinset
  refine ⟨y + k * a, ?_, ?_⟩
  · intro h
    exact hz (by simp [hQ, IsRoot, h])
  · refine dvd_trans ?_ (Q.sub_dvd_eval_sub (y + k * a) y)
    exact ⟨k, by ring⟩

end MO404703c2

open Polynomial OMA.S_mo_404703_c2 MO404703c2 in
theorem OMA.solution : type_of% @OMA.S_mo_404703_c2.main := by
  refine ⟨fun a b Q ha hQ => ?_, fun P c hc => ?_⟩
  · rw [has_iff]
    constructor
    · rintro ⟨x, y, -, h⟩
      obtain ⟨n, hn, hd⟩ := rep a ha Q y
      refine ⟨n, hn, ?_⟩
      have g1 : (Int.gcd a (Q.eval (n : ℤ)) : ℤ) ∣ a := Int.gcd_dvd_left ..
      have g2 : (Int.gcd a (Q.eval (n : ℤ)) : ℤ) ∣ Q.eval (n : ℤ) := Int.gcd_dvd_right ..
      have g3 := (dvd_sub_right g2).1 (g1.trans hd)
      have g4 := g3.trans h
      simp only [eval_add, eval_mul, eval_C, eval_X] at g4
      exact (dvd_add_right (g1.mul_right x)).1 g4
    · rintro ⟨n, -, h⟩
      obtain ⟨z, hz, hd⟩ := shift a ha Q hQ n
      have h1 : (Int.gcd a (Q.eval z) : ℤ) ∣ b := by
        refine dvd_trans (Int.dvd_coe_gcd (Int.gcd_dvd_left ..) ?_) h
        exact (dvd_sub_right (Int.gcd_dvd_right ..)).1 ((Int.gcd_dvd_left ..).trans hd)
      obtain ⟨t, ht⟩ := h1
      have hb := Int.gcd_eq_gcd_ab a (Q.eval z)
      refine ⟨-(Int.gcdA a (Q.eval z) * t), z, hz, Int.gcdB a (Q.eval z) * t, ?_⟩
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [hb] at ht
      linear_combination ht
  · rw [has_iff]
    simp only [eval_C]
    constructor
    · rintro ⟨x, -, -, h⟩
      obtain ⟨n, hn, hd⟩ := rep c hc P x
      exact ⟨n, hn, by simpa using dvd_add hd h⟩
    · rintro ⟨n, -, h⟩
      exact ⟨n, 0, hc, h⟩
