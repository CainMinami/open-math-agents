import OMAReductions.R_oeis_a281789_R1_H4_R2
import Mathlib

/-!
# Recover one signed cube root by lifting for A281789

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A281789. Statement by @max-otc.
The short interval and local conditions are from @kumagi in #403446.

One of y and -(9u^4+h) is 1 modulo 9. Write this base as 1+9t.
Its cube determines t+9(t^2+3t^3), so each fixed point iteration
recovers another base-9 digit of t. Arithmetic can be reduced modulo
the final precision at every step. An ordinary size bound then picks
the signed representative. Each remaining test has only one search
variable for a fixed input v.
-/

namespace OMA.R_oeis_a281789_R1_H4_R2_H1_R1

open OMA.S_oeis_a281789

private lemma recover (N z b : ℤ) (k : ℕ) (_hn : 0 < N)
    (bound : -2*N ≤ z ∧ z ≤ 2*N) (prec : 2*N < (9:ℤ)^k)
    (res : z % 9 = 1) (cube : z^3 = b + 1) :
    let F := fun s : ℤ => (b / 27 - 9*(s^2 + 3*s^3)) % (9^k)
    z = 1 + 9 * ((F^[k] 0 + N) % (9^k) - N) := by
  let t := (z-1)/9
  let F := fun s : ℤ => (b / 27 - 9*(s^2 + 3*s^3)) % (9^k)
  have ht : z = 1 + 9*t := by unfold t; omega
  have eb : b = 27 * (t + 9*(t^2 + 3*t^3)) := by
    rw [ht] at cube
    linarith
  have fix : b / 27 - 9*(t^2 + 3*t^3) = t := by omega
  have lift (i : ℕ) (hi : i ≤ k) : F^[i] 0 ≡ t [ZMOD (9:ℤ)^i] := by
    induction i with
    | zero => simp [Int.ModEq]
    | succ i ih =>
      have h := ih (by omega)
      have a := (h.pow 2).add ((h.pow 3).mul_left 3)
      have e := (Int.ModEq.refl (b / 27)).sub (a.mul_left' (c := 9))
      rw [fix, ← pow_succ'] at e
      rw [Function.iterate_succ_apply']
      refine Int.ModEq.trans ?_ e
      apply Int.ModEq.of_dvd (pow_dvd_pow (9:ℤ) hi)
      exact Int.emod_emod _ _
  have final := (lift k le_rfl).add_right N
  change (F^[k] 0 + N) % (9^k) = (t + N) % (9^k) at final
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ t+N) (by omega : t+N < (9:ℤ)^k)] at final
  change z = 1 + 9 * ((F^[k] 0 + N) % (9^k) - N)
  omega

/-- For displacements divisible by 3 compute the only possible y. -/
def H1 : Prop :=
  ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u : ℤ := 10*v
    let N := 9*u^4
    ∃ k : ℕ, 2*N < 9^k ∧ ∀ h : ℤ, 0 < |h| → |h| ≤ 3*u^2 → h%3 = 0 →
      (∀ z : ℤ, z^3 ≠ 9*u^2*h) →
      (|h| ≤ 5*u → ∀ b : ℤ, b^3 + N^3 ≠ (N + -h)^3 + 1) →
      let B := ((N+h)^3 - N^3) / 27
      let F := fun s : ℤ => (B - 9*(s^2 + 3*s^3)) % (9^k)
      let y := 1 + 9 * ((F^[k] 0 + N) % (9^k) - N)
      y^3 + N^3 ≠ (N+h)^3 + 1

/-- For y divisible by 3 recover the displacement from the opposite base. -/
def H2 : Prop :=
  ∀ v : ℕ, 0 < v → IsTerm (9*v^4) →
    let u : ℤ := 10*v
    let N := 9*u^4
    ∃ k : ℕ, 2*N < 9^k ∧ ∀ y : ℤ, -N ≤ y → y ≤ 2*N → y%3 = 0 →
      let B := (-(y^3 + N^3)) / 27
      let F := fun s : ℤ => (B - 9*(s^2 + 3*s^3)) % (9^k)
      let h := -(1 + 9 * ((F^[k] 0 + N) % (9^k) - N)) - N
      0 < |h| → |h| ≤ 3*u^2 →
      (∀ z : ℤ, z^3 ≠ 9*u^2*h) →
      (|h| ≤ 5*u → ∀ b : ℤ, b^3 + N^3 ≠ (N + -h)^3 + 1) →
      y^3 + N^3 ≠ (N+h)^3 + 1

theorem main : H1 → H2 → OMA.R_oeis_a281789_R1_H4_R2.H1 := by
  intro first second v hv term u
  let N := 9*u^4
  intro h y nz size loc nc mirror eq
  have hu : 1 ≤ u := by unfold u; omega
  have hp : 1 ≤ N := by
    unfold N
    linarith [show 1 ≤ u^4 from one_le_pow₀ hu]
  have range : 0 ≤ N+h ∧ N+h ≤ 2*N := by
    have hu2 : 1 ≤ u^2 := one_le_pow₀ hu
    have aux : 3*u^2 ≤ N := by
      unfold N
      nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg u)]
    have hh := abs_le.mp (show |h| ≤ 3*u^2 from size)
    omega
  change y^3 + N^3 = (N+h)^3 + 1 at eq
  have lower : -N ≤ y := by
    apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).le_iff_le.mp
    linarith [pow_nonneg range.1 3]
  have upper : y ≤ 2*N := by
    have yx : y ≤ N+h := by
      apply (Odd.strictMono_pow (R := ℤ) (by decide : Odd 3)).le_iff_le.mp
      linarith [show 1 ≤ N^3 from one_le_pow₀ hp]
    exact yx.trans range.2
  rcases loc with ⟨dh, ry⟩ | ⟨rh, dy⟩
  · obtain ⟨k, prec, test⟩ := first v hv term
    have hy := recover N y ((N+h)^3 - N^3) k (by omega) ⟨by omega, upper⟩ prec ry (by linarith)
    rw [hy] at eq
    exact test h nz size dh nc mirror eq
  · obtain ⟨k, prec, test⟩ := second v hv term
    have r : (-(N+h)) % 9 = 1 := by unfold N; omega
    have hx := recover N (-(N+h)) (-(y^3 + N^3)) k (by omega) ⟨by omega, by omega⟩ prec r (by linarith)
    let B := (-(y^3 + N^3)) / 27
    let F := fun s : ℤ => (B - 9*(s^2 + 3*s^3)) % (9^k)
    let d := -(1 + 9 * ((F^[k] 0 + N) % (9^k) - N)) - N
    have hd : d = h := by
      change -(N+h) = 1 + 9 * ((F^[k] 0 + N) % (9^k) - N) at hx
      unfold d
      omega
    have t := test y lower upper dy
    change 0 < |d| → |d| ≤ 3*u^2 → (∀ z : ℤ, z^3 ≠ 9*u^2*d) →
      (|d| ≤ 5*u → ∀ b : ℤ, b^3 + N^3 ≠ (N + -d)^3 + 1) →
      y^3 + N^3 ≠ (N+d)^3 + 1 at t
    rw [hd] at t
    exact t nz size nc mirror eq

end OMA.R_oeis_a281789_R1_H4_R2_H1_R1
