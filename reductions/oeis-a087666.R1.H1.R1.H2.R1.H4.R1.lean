import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1
import Mathlib

/-!
# Rationality of the ternary residue series

A common denominator prime to three gives bounded integer carries.
A repeated carry determines a repeated digit tail. While all digits
are units, that tail determines the integer state by repeated lifting.
Strict growth excludes equality of two states at distinct times.
-/
namespace OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1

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

def H1 : Prop :=
  ∀ (r : ℕ → ℕ) (a b : ℕ), (∀ i, r i < 3) →
    (∀ k : ℕ, b * (∑ i ∈ range k, 3^i * r i) ≡ a [MOD 3^k]) →
    ∃ c : ℕ → ℕ, ∀ i, c i ≤ a+b ∧ c i + 2*b = b*r i + 3*c (i+1)

def H2 : Prop :=
  ∀ (r c : ℕ → ℕ) (M b : ℕ), b.Coprime 3 →
    (∀ i, r i < 3) → (∀ i, c i ≤ M ∧ c i + 2*b = b*r i + 3*c (i+1)) →
    ∃ i j : ℕ, i ≠ j ∧ ∀ t, r (i+t) = r (j+t)

def H3 : Prop :=
  ∀ n : ℕ, n % 243 = 142 →
    (∀ i < 13, (fun x : ℕ => x * (x / 3))^[i] n % 3 ≠ 0) →
    ∃ a b : ℕ, b.Coprime 3 ∧ ∀ k : ℕ,
      b * (∑ i ∈ range k, 3^i * ((fun x : ℕ => x * (x / 3) % 3^k)^[i] n % 3))
        ≡ a [MOD 3^k]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087666_R1_H1_R1_H2_R1.H4 := by
  intro h₁ h₂ h₃ n hn h27 h9 _
  let f := fun x : ℕ => x * (x / 3)
  let u := fun k : ℕ => f^[k] n
  let r := fun k : ℕ => u k % 3
  have hr (k : ℕ) : r k < 3 := Nat.mod_lt _ (by decide)
  have hs (k : ℕ) : u (k+1) = u k * (u k / 3) := Function.iterate_succ_apply' _ k n
  by_contra h
  have hu (k : ℕ) : u k % 3 ≠ 0 := by
    intro hk
    apply h
    exact ⟨k, by rw [OMA.R_oeis_a087666_R1.b_eq]; exact OMA.R_oeis_a087666_R1.den_third _ hk⟩
  have hge (k : ℕ) : 6 ≤ u k := by
    induction k with
    | zero => exact hn
    | succ k ih =>
      rw [hs]
      exact le_trans (by decide : 6 ≤ 6*2) (Nat.mul_le_mul ih (by omega))
  have hstrict : StrictMono u := strictMono_nat_of_lt_succ fun k => by
    rw [hs]
    have hk := hge k
    exact lt_of_lt_of_le (show u k < u k * 2 by omega)
      (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨a,b,hb,hq⟩ := h₃ n (by omega) (fun i _ => hu i)
  have he (k : ℕ) : b * (∑ i ∈ range k, 3^i * r i) ≡ a [MOD 3^k] := by
    have hv : (∑ i ∈ range k, 3^i * r i) =
        ∑ i ∈ range k, 3^i * ((fun x : ℕ => x * (x / 3) % 3^k)^[i] n % 3) := by
      refine sum_congr rfl fun i hi => congrArg (3^i * ·) ?_
      apply OMA.R_oeis_a087666_R1_H1_R1_H2_R1.gMod_iter_modEq
      · rw [← pow_succ]
        exact pow_dvd_pow _ (mem_range.mp hi)
      · exact Nat.ModEq.rfl
    rw [hv]
    exact hq k
  obtain ⟨c,hc⟩ := h₁ r a b hr he
  obtain ⟨i,j,hne,het⟩ := h₂ r c (a+b) b hb hr hc
  have shift (i t : ℕ) : f^[t] (u i) = u (i+t) := by
    unfold u
    rw [add_comm i, Function.iterate_add_apply]
  have hcon (k : ℕ) : u i ≡ u j [MOD 3^k] := by
    apply recover_prefix k
    · intro t _
      change f^[t] (u i) % 3 ≠ 0
      rw [shift]
      exact hu _
    · intro t _
      change f^[t] (u i) % 3 = f^[t] (u j) % 3
      rw [shift,shift]
      exact het t
  have hl : max (u i) (u j) < 3^(max (u i) (u j)) := Nat.lt_pow_self (by decide)
  exact hne (hstrict.injective ((hcon _).eq_of_lt_of_lt
    (lt_of_le_of_lt (le_max_left _ _) hl) (lt_of_le_of_lt (le_max_right _ _) hl)))

end OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H4_R1
