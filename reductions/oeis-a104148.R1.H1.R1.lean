import OMAReductions.R_oeis_a104148_R1
import Mathlib

/-! Local growth of the least common multiple immediately before a cube.

In an interval (a,x] with (x-a)^2 ≤ a there is at most one power
of each fixed exponent ≥ 2. If there are no primes, each maximal
prime power contributing to the LCM jump has its own exponent.
H4 is a local lower bound on the jump for sufficiently large cubes.
-/

open Finset Nat

namespace OMA.R_oeis_a104148_R1_H1_R1

def H1 : Prop := ∀ a x u v e : ℕ, (x-a)^2 ≤ a → 2 ≤ e →
  a < u^e → u^e ≤ x → a < v^e → v^e ≤ x → u = v

def H2 : Prop := ∀ a x : ℕ, 0 < x → a ≤ x →
  (∀ u v e : ℕ, 2 ≤ e → a < u^e → u^e ≤ x → a < v^e → v^e ≤ x → u = v) →
  (∀ p : ℕ, a < p → p ≤ x → ¬p.Prime) →
  lcmUpto x ≤ lcmUpto a * x^(Nat.log 2 x)

def H3 : Prop := ∀ K : ℝ, 0 ≤ K → ∀ m a : ℕ, 2 ≤ m → (4*K)^2 + 4*K + 1 ≤ m →
  a ≤ m^3-1 → ((m^3-1-a : ℕ) : ℝ) ≤ K * (Real.log m)^2 →
  (m^3-1-a)^2 ≤ a

def H4 : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
  let x := (n+2)^3-1
  ∃ a : ℕ, a ≤ x ∧ ((x-a : ℕ) : ℝ) ≤ K * (Real.log ((n:ℝ)+2))^2 ∧
    lcmUpto a * x^(Nat.log 2 x) < lcmUpto x

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a104148_R1.H1 := by
  intro sep grow width estimate
  obtain ⟨K,hK,N,h⟩ := estimate
  obtain ⟨M,hM⟩ := exists_nat_ge ((4*K)^2+4*K+1)
  let T := max M N
  let D : ℝ := (↑(T+2:ℕ):ℝ)^3 / (Real.log 2)^2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨K+D,add_nonneg hK hD,?_⟩
  intro n hn _ _
  have h8 := OMA.R_oeis_a104148_R1.cube_ge_eight n
  by_cases large : T ≤ n
  · have hm : (4*K)^2+4*K+1 ≤ (↑(n+2 : ℕ):ℝ) := by
      have hmn : M ≤ n+2 := by unfold T at large; omega
      exact hM.trans (by exact_mod_cast hmn)
    obtain ⟨a,ha,hgap,hjump⟩ := h n (by unfold T at large; omega) hn
    let x := (n+2)^3-1
    have hw : (x-a)^2 ≤ a := width K hK (n+2) a (by omega) hm ha (by push_cast; exact hgap)
    have hit : ∃ p : ℕ, a < p ∧ p ≤ x ∧ p.Prime := by
      by_contra! empty
      exact hjump.not_ge (grow a x (by unfold x; omega) ha (fun u v e => sep a x u v e hw) empty)
    obtain ⟨p,hp,hpx,hprime⟩ := hit
    unfold x at hpx
    refine ⟨p,hprime,by omega,?_⟩
    have hle : (n+2)^3-p ≤ (n+2)^3-1-a := by omega
    exact le_trans (Nat.cast_le.mpr hle) (le_trans hgap
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (sq_nonneg _)))
  · refine ⟨2,Nat.prime_two,by omega,?_⟩
    have hl' : Real.log 2 ≤ Real.log ((n:ℝ)+2) := Real.log_le_log (by norm_num) (by simp)
    have ht : (n+2)^3-2 ≤ (T+2)^3 :=
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) 3)
    calc
      _ ≤ (↑(T+2:ℕ):ℝ)^3 := by exact_mod_cast ht
      _ = D * (Real.log 2)^2 := (div_mul_cancel₀ _ (by positivity : (Real.log 2)^2 ≠ 0)).symm
      _ ≤ (K+D) * (Real.log ((n:ℝ)+2))^2 :=
        mul_le_mul (le_add_of_nonneg_left hK) (pow_le_pow_left₀ hl.le hl' _) (sq_nonneg _)
          (add_nonneg hK hD)

end OMA.R_oeis_a104148_R1_H1_R1
