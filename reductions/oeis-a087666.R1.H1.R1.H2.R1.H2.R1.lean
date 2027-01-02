import OMAReductions.R_oeis_a087666_R1_H1_R1_H2_R1
import Mathlib

/-!
# Linear lifting of the next ternary digit

At depth d the next residue is affine in the new digit. Its coefficient
is a product of earlier states. Computing these states modulo 3^(d+1)
suffices, so the remaining question concerns escape of finite lists of
least representatives. No rational or unbounded squaring orbit occurs
in the list construction.
-/
namespace OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  let f := fun x : ℕ => x * (x / 3)
  ∀ d a t : ℕ, f^[d] (a + 3^d * t) ≡
    f^[d] a + t * (∏ i ∈ range d, f^[i] a) [MOD 3]

def H2 : Prop :=
  ∀ (ok : ℕ → ℕ → ℕ → Bool) (n : ℕ), n % 243 = 61 →
    (∀ d ≥ 5, ok d (n % 3^d) (n / 3^d % 3) = true) →
    let V : ℕ → List ℕ := Nat.rec [61] (fun j S => S.flatMap fun a =>
      ((List.range 3).filter (ok (j+5) a)).map fun t => a + 3^(j+5)*t)
    ∀ j : ℕ, n % 3^(j+5) ∈ V j

def H3 : Prop :=
  let ok := fun d a t : ℕ =>
      let g := fun x : ℕ => (x * (x / 3)) % 3^(d+1)
      decide ((g^[d] a + t * (∏ i ∈ range d, g^[i] a)) % 3 ≠ 0)
  let V : ℕ → List ℕ := Nat.rec [61] (fun j S => S.flatMap fun a =>
    ((List.range 3).filter (ok (j+5) a)).map fun t => a + 3^(j+5)*t)
  ∀ B : ℕ, ∃ j : ℕ, ∀ a ∈ V j, B < a

theorem main : H1 → H2 → H3 → OMA.R_oeis_a087666_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n _ h27 h9 _
  let f := fun x : ℕ => x * (x / 3)
  let ok := fun d a t : ℕ =>
      let g := fun x : ℕ => (x * (x / 3)) % 3^(d+1)
      decide ((g^[d] a + t * (∏ i ∈ range d, g^[i] a)) % 3 ≠ 0)
  by_contra hn
  have hs (d : ℕ) : f^[d] n % 3 ≠ 0 := by
    intro hz
    exact hn ⟨d, by rw [OMA.R_oeis_a087666_R1.b_eq]; exact OMA.R_oeis_a087666_R1.den_third _ hz⟩
  have hall (d : ℕ) (_ : 5 ≤ d) : ok d (n % 3^d) (n / 3^d % 3) = true := by
    let a := n % 3^d
    let g := fun x : ℕ => (x * (x / 3)) % 3^(d+1)
    have hm (i : ℕ) (hi : i ≤ d) : f^[i] a ≡ g^[i] a [MOD 3] := by
      apply OMA.R_oeis_a087666_R1_H1_R1_H2_R1.gMod_iter_modEq
      · rw [← pow_succ]
        exact pow_dvd_pow _ (by omega)
      · exact Nat.ModEq.rfl
    have hp : (∏ i ∈ range d, f^[i] a) ≡ (∏ i ∈ range d, g^[i] a) [MOD 3] := by
      unfold Nat.ModEq
      rw [prod_nat_mod, prod_nat_mod (range d) 3 (fun i => g^[i] a)]
      exact congrArg (· % 3) (prod_congr rfl fun i hi => hm i (mem_range.mp hi).le)
    have hstep : f^[d] n ≡ g^[d] a + (n / 3^d % 3) * (∏ i ∈ range d, g^[i] a) [MOD 3] := by
      have he : f^[d] (n % 3^d + 3^d * (n / 3^d)) ≡
          f^[d] a + n / 3^d * (∏ i ∈ range d, f^[i] a) [MOD 3] := h₁ d a (n / 3^d)
      rw [Nat.mod_add_div] at he
      exact he.trans ((hm d le_rfl).add ((Nat.mod_modEq _ 3).symm.mul hp))
    exact decide_eq_true (fun h => hs d (Eq.trans hstep h))
  obtain ⟨j,hj⟩ := h₃ n
  exact (Nat.mod_le _ _).not_gt (hj _ (h₂ ok n (by omega) hall j))

end OMA.R_oeis_a087666_R1_H1_R1_H2_R1_H2_R1
