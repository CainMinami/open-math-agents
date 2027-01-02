import OMAReductions.R_oeis_a082607_R1_H2_R1_H2_R1
import Mathlib

/-! Two unique successor rows from a product of quadratic values.

A collision with a second successor forces z to divide (t-s)(t+s),
hence a squared factorial at the common cutoff. H3 picks two rows
escaping this divisor constraint from the excess of the whole product
over its smooth part. H4 is the remaining large-factor estimate.
-/

open Finset

namespace OMA.R_oeis_a082607_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ x z t T : ℕ, z*x = t^2+1 → 2*t ≤ T → ¬z ∣ T.factorial^2 →
  ∀ d : ℕ, d ≤ x → (∃ s : ℕ, d*z = s^2+1) → d = x

def H2 : Prop := ∀ R x b k : ℕ, 9 ≤ R → 0 < x → b < x → x ∣ b^2+1 → k ∈ Icc 1 R.sqrt →
  let t := x*k+b
  let z := (t^2+1)/x
  z*x = t^2+1 ∧ x < z ∧ z ≤ 2*R*x ∧ 2*t ≤ 2*x*(R.sqrt+1)

def H3 : Prop := ∀ (I : Finset ℕ) (f : ℕ → ℕ) (A T : ℕ), 1 ≤ A → (∀ i ∈ I, f i ≤ A) →
  let W := ∏ i ∈ I, f i
  A * Nat.gcd W (T^I.card) < W →
  ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ¬f i ∣ T ∧ ¬f j ∣ T

def H4 : Prop := ∃ L : ℕ, ∀ R : ℕ, L ≤ R → ∃ E : Finset ℕ, E.card ≤ R ∧
  ∀ x b : ℕ, 0 < x → x ≤ 4*R^3 → b < x → x ∣ b^2+1 → x ∉ E →
    let I := Icc 1 R.sqrt
    let W := ∏ k ∈ I, (((x*k+b)^2+1) / x)
    let T := (2*x*(R.sqrt+1)).factorial^2
    2*R*x * Nat.gcd W (T^I.card) < W

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a082607_R1_H2_R1_H2_R1.H1 := by
  intro unique rows select big
  obtain ⟨L,hL⟩ := big
  refine ⟨max L 9,fun R hR => ?_⟩
  obtain ⟨E,hE,h⟩ := hL R (by omega)
  refine ⟨E,hE,?_⟩
  rintro x hx hmax ⟨v,u,hu⟩ hne
  let b := u%x
  have hb : b < x := Nat.mod_lt _ hx
  have hd : x ∣ b^2+1 := (((Nat.mod_modEq u x).pow 2).add_right 1).dvd_iff (dvd_refl x) |>.mpr ⟨v,hu.symm⟩
  let I := Icc 1 R.sqrt
  let T := 2*x*(R.sqrt+1)
  let f := fun k : ℕ => ((x*k+b)^2+1)/x
  have he := fun k (hk : k ∈ I) => rows R x b k (by omega) hx hb hd hk
  obtain ⟨i,hi,j,hj,hij,bi,bj⟩ := select I f (2*R*x) (T.factorial^2)
    (by have hpos : 0 < R := by omega
        exact Nat.succ_le_of_lt (by positivity))
    (fun k hk => (he k hk).2.2.1) (h x b hx hmax hb hd hne)
  have ne : f i ≠ f j := by
    intro h
    have hi' : f i*x = (x*i+b)^2+1 := (he i hi).1
    have hj' : f j*x = (x*j+b)^2+1 := (he j hj).1
    rw [h,hj'] at hi'
    have hsq := congrArg Nat.sqrt (Nat.add_right_cancel hi')
    rw [Nat.sqrt_eq',Nat.sqrt_eq'] at hsq
    exact hij ((Nat.eq_of_mul_eq_mul_left hx (Nat.add_right_cancel hsq)).symm)
  refine ⟨{f i,f j},{x},by simp [ne],?_⟩
  intro z hz
  obtain ⟨k,hk,rfl,bad⟩ : ∃ k ∈ I, z = f k ∧ ¬f k ∣ T.factorial^2 := by
    rcases mem_insert.mp hz with h|h
    · exact ⟨i,hi,h,bi⟩
    · exact ⟨j,hj,mem_singleton.mp h,bj⟩
  obtain ⟨eqn,gt,le,cap⟩ := he k hk
  exact ⟨gt.ne',le,⟨_,eqn⟩,fun d _ dl dg =>
    mem_singleton.mpr (unique x (f k) (x*k+b) T eqn cap bad d dl dg)⟩

end OMA.R_oeis_a082607_R1_H2_R1_H2_R1_H1_R1
