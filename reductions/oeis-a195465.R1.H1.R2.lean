import OMAReductions.R_oeis_a195465_R1
import Mathlib

/-!
# Prime clusters inside a scaled prime gap

H1 constructs a congruence class of starting points for an interval
of arbitrary length L. Set A = (nL)! and a = A². For every offset j
from 1 to nL which is not a multiple of n, include the factor

    d(j) = n (A / j) A + 1

in the modulus Q. It divides n a + j. Any prime common to d(j)
and a+i would divide the nonzero difference between j and n i,
so would divide A. This is impossible since d(j) is one modulo A.
Thus the original interval remains coprime to Q while the interior
of its dilation consists entirely of composite numbers.

H2 verifies admissibility of the translated tuple at spacing k!.
H3 is the bounded gaps theorem for admissible linear forms with
a common positive leading coefficient, in the two-prime case.
Only this general prime distribution statement remains to prove.
-/

namespace OMA.R_oeis_a195465_R1_H1_R2

def H1 : Prop :=
  ∀ n L : ℕ, 2 ≤ n →
    ∃ Q a : ℕ, 0 < Q ∧ 0 < a ∧ (∀ i ≤ L, Nat.Coprime (a+i) Q) ∧
      ∀ z : ℕ, 0 < z → ∀ r : ℕ, n*(Q*z+a) < r → r < n*(Q*z+a+L) → ¬ r.Prime

def H2 : Prop :=
  ∀ k Q a : ℕ, (∀ i ≤ k*k.factorial, Nat.Coprime (a+i) Q) →
    ∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i : Fin k, ¬ p ∣ Q*z+(a+i.val*k.factorial)

def H3 : Prop :=
  ∃ k : ℕ, ∀ (Q : ℕ) (f : Fin k → ℕ), 0 < Q → Function.Injective f →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ i : Fin k, ¬ p ∣ Q*z+f i) →
    ∀ B : ℕ, ∃ z ≥ B, ∃ i j : Fin k, i < j ∧ (Q*z+f i).Prime ∧ (Q*z+f j).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a195465_R1.H1 := by
  intro cover admissible gaps n B hn
  obtain ⟨k,cluster⟩ := gaps
  obtain ⟨Q,a,hQ,_,hc,hfree⟩ := cover n (k*k.factorial) hn
  let f (i : Fin k) := a+i.val*k.factorial
  have hs : StrictMono f := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (show i.val < j.val from hij) (Nat.factorial_pos k)) a
  obtain ⟨z,hz,i,j,hij,hi,hj⟩ := cluster Q f hQ hs.injective (admissible k Q a hc) (B+1)
  refine ⟨Q*z+a,Q*z+a+k*k.factorial,Q*z+f i,Q*z+f j,?_,?_,?_,?_,hi,hj,hfree z (by omega)⟩
  · have := Nat.mul_le_mul_right z hQ
    omega
  · unfold f
    omega
  · exact Nat.add_lt_add_left (hs hij) _
  · have := Nat.mul_le_mul_right k.factorial j.isLt.le
    unfold f
    omega

end OMA.R_oeis_a195465_R1_H1_R2

