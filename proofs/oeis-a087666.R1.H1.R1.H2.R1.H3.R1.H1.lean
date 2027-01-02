import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Bound the number of survivors by recovering each starting value from its binary word. -/

open Finset

private theorem recover_digit :
    ∀ x y d : ℕ, x % 3 ≠ 0 → x % 3 = y % 3 →
    x * (x / 3) ≡ y * (y / 3) [MOD 3^d] → x ≡ y [MOD 3^(d+1)] := by
  intro x y d hx hxy h
  let r := x % 3
  have hfx : 3 * (x * (x / 3)) + x*r = x*x := by
    have h₀ : 3 * (x / 3) + r = x := Nat.div_add_mod x 3
    nlinarith [congrArg (fun a : ℕ => x*a) h₀]
  have hfy : 3 * (y * (y / 3)) + y*r = y*y := by
    have h₀ : 3 * (y / 3) + r = y := by rw [show r = y%3 from hxy]; exact Nat.div_add_mod y 3
    nlinarith [congrArg (fun a : ℕ => y*a) h₀]
  have hle : r ≤ x := Nat.mod_le _ _
  have hc : Nat.Coprime (x + y - r) 3 := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm
    unfold r
    omega
  apply Nat.ModEq.cancel_left_of_coprime (hc.pow_right (d+1)).symm
  rw [pow_succ']
  have hm := h.mul_left' 3
  have ex : (x+y-r)*x = 3*(x*(x/3)) + x*y := by
    nlinarith [Nat.sub_add_cancel (show r ≤ x+y by omega),
      congrArg (fun a : ℕ => a*x) (Nat.sub_add_cancel (show r ≤ x+y by omega))]
  have ey : (x+y-r)*y = 3*(y*(y/3)) + x*y := by
    nlinarith [congrArg (fun a : ℕ => a*y) (Nat.sub_add_cancel (show r ≤ x+y by omega))]
  rw [ex,ey]
  exact hm.add_right _

private theorem recover_prefix (d : ℕ) :
    let f := fun x : ℕ => x * (x / 3)
    ∀ a b : ℕ, (∀ i < d, f^[i] a % 3 ≠ 0) →
    (∀ i < d, f^[i] a % 3 = f^[i] b % 3) → a ≡ b [MOD 3^d] := by
  intro f
  induction d with
  | zero => intros; simp only [Nat.ModEq, pow_zero, Nat.mod_one]
  | succ d ih =>
    intro a b h he
    refine recover_digit _ _ d (h 0 (by omega)) (he 0 (by omega)) (ih (f a) (f b) ?_ ?_)
    · intro i hi
      rw [← Function.iterate_succ_apply]
      exact h _ (by omega)
    · intro i hi
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
      exact he _ (by omega)

theorem OMA.solution : OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H3_R1.H1
  intro f d
  let S := (range (3^(d+5))).filter fun n =>
    n % 243 = 115 ∧ ∀ i < d+5, f^[i] n % 3 ≠ 0
  let w := fun n : ℕ => fun j : Fin d => decide (f^[j.val+5] n % 3 = 1)
  have hin : Set.InjOn w (S : Set ℕ) := by
    intro a ha b hb he
    obtain ⟨ha0,ha1,ha2⟩ := mem_filter.mp ha
    obtain ⟨hb0,hb1,hb2⟩ := mem_filter.mp hb
    apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp ha0) (mem_range.mp hb0)
    refine recover_prefix (d+5) a b ha2 ?_
    intro i hi
    by_cases hi' : i < 5
    · have hdiv : 3^i * 3 ∣ 243 := by
        rw [← pow_succ, show 243 = 3^5 by decide]
        exact pow_dvd_pow _ hi'
      have hba : a ≡ b [MOD 243] := ha1.trans hb1.symm
      have h1 := OMA.R_oeis_a087666_R1_H1_R1_H2_R1.gMod_iter_modEq
        i 3 243 a b hdiv (Nat.ModEq.of_dvd hdiv hba)
      have h2 := OMA.R_oeis_a087666_R1_H1_R1_H2_R1.gMod_iter_modEq
        i 3 243 b b hdiv Nat.ModEq.rfl
      exact h1.trans h2.symm
    have hbit := congrFun he (⟨i-5,by omega⟩ : Fin d)
    change decide (f^[i-5+5] a % 3 = 1) = decide (f^[i-5+5] b % 3 = 1) at hbit
    rw [Nat.sub_add_cancel (by omega : 5 ≤ i), decide_eq_decide] at hbit
    have hna : f^[i] a % 3 ≠ 0 := ha2 i hi
    have hnb : f^[i] b % 3 ≠ 0 := hb2 i hi
    change f^[i] a % 3 = f^[i] b % 3
    omega
  have hcard : (S.image w).card ≤ Fintype.card (Fin d → Bool) := card_le_univ _
  rw [card_image_iff.mpr hin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  exact hcard
