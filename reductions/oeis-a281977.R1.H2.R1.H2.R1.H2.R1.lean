import OMAReductions.R_oeis_a281977_R1_H2_R1_H2_R1
import Mathlib

/-!
# A281977 via roots of minus six

Project the last three coordinates onto the orthogonal vectors
(-1,1,2), (1,1,0), (1,-1,1). After fixing the two squares, the
remaining norm M has the binary form 3 B² + 2 C².

H1 characterizes the representations in the required cone by a square
divisor of M, a root of minus six modulo the quotient D and a nonzero
short vector in the associated lattice. Only an upper bound on the
vector's norm is needed. The parity for reconstruction is automatic.

H2 asks for such a lattice and vector on fourth-power-free inputs.
The descent scales all four coordinates by a square.
-/

namespace OMA.R_oeis_a281977_R1_H2_R1_H2_R1_H2_R1

private lemma parityLiftJ (b c d s : ℤ)
    (eq : 6*s = d^2 + 3*b^2 + 2*c^2) : (b-d)%2=0 := by
  have sq (x : ℤ) : x^2%2 = x%2 := by
    rw [sq, Int.mul_emod]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide
  have h₁ := sq b
  have h₂ := sq d
  omega

private lemma normIdentityJ (y z w : ℤ) :
    (-y + z + 2*w)^2 + 3*(y+z)^2 + 2*(y-z+w)^2 = 6*(y^2+z^2+w^2) := by
  ring

private lemma recoverJ (n a : ℕ) (v d B C : ℤ)
    (hd : 8*d = 7*(a : ℤ)^2 + v^2)
    (eq : 6*((n : ℤ)-(a : ℤ)^4) - d^2 = 3*B^2+2*C^2)
    (h3 : 3 ∣ d+C) (h0 : 0 ≤ d+C) (cone : |2*C-d| ≤ 3*B) :
    ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
  have norm : 6*((n : ℤ)-(a : ℤ)^4) = d^2+3*B^2+2*C^2 := by linarith
  have par := parityLiftJ _ _ _ _ norm
  rw [Int.dvd_iff_emod_eq_zero] at h3
  rw [abs_le] at cone
  let w := (d+C)/3
  let y := (B+2*w-d)/2
  let z := (B-2*w+d)/2
  have hw : 0 ≤ w := by unfold w; omega
  have hy : 0 ≤ y := by unfold y w; omega
  have hz : 0 ≤ z := by unfold z w; omega
  have de : d = -y+z+2*w := by unfold y z w; omega
  have be : B = y+z := by unfold y z; omega
  have ce : C = y-z+w := by unfold y z w; omega
  rw [de,be,ce,normIdentityJ] at norm
  refine ⟨a^2,y.toNat,z.toNat,w.toNat,?_,⟨a,sq a⟩,v,?_⟩
  · zify
    rw [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz, Int.toNat_of_nonneg hw]
    linarith
  · push_cast
    rw [Int.toNat_of_nonneg hy, Int.toNat_of_nonneg hz, Int.toNat_of_nonneg hw]
    rw [de] at hd
    linarith

private lemma scaleJ {m k : ℕ} (h : ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = m ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ))) :
    ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = k^4*m ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
  obtain ⟨x,y,z,w,eq,⟨a,ha⟩,v,hv⟩ := h
  refine ⟨k^2*x,k^2*y,k^2*z,k^2*w,?_,⟨k*a,?_⟩,(k:ℤ)*v,?_⟩
  · rw [← eq]
    ring
  · rw [ha]
    ring
  · push_cast
    linear_combination (k:ℤ)^2 * hv

def H1 : Prop :=
  ∀ M d : ℤ, 0 < M →
    ((∃ B C : ℤ, M = 3*B^2+2*C^2 ∧ 3 ∣ d+C ∧ 0 ≤ d+C ∧ |2*C-d| ≤ 3*B) ↔
    ∃ s D r b c : ℤ, 0 < s ∧ 0 < D ∧ M = s^2*D ∧
      0 ≤ r ∧ r < D ∧ D ∣ r^2+6 ∧ D ∣ r*b-2*c ∧ D ∣ r*c+3*b ∧
      0 < 3*b^2 + 2*c^2 ∧ 3*b^2 + 2*c^2 < 2*D ∧
      3 ∣ d+s*c ∧ 0 ≤ d+s*c ∧ |2*s*c-d| ≤ 3*s*b)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ k : ℕ, 1 < k → ¬ k^4 ∣ n) →
    ∃ a : ℕ, ∃ v d : ℤ, 8*d = 7*(a : ℤ)^2 + v^2 ∧
    let M := 6*((n : ℤ)-(a : ℤ)^4) - d^2
    ∃ s D r b c : ℤ, 0 < s ∧ 0 < D ∧ M = s^2*D ∧
      0 ≤ r ∧ r < D ∧ D ∣ r^2+6 ∧ D ∣ r*b-2*c ∧ D ∣ r*c+3*b ∧
      0 < 3*b^2 + 2*c^2 ∧ 3*b^2 + 2*c^2 < 2*D ∧
      3 ∣ d+s*c ∧ 0 ≤ d+s*c ∧ |2*s*c-d| ≤ 3*s*b

theorem main : H1 → H2 → OMA.R_oeis_a281977_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  have all (n : ℕ) (hn : 0 < n) : ∃ x y z w : ℕ, x^2 + y^2 + z^2 + w^2 = n ∧ IsSquare x ∧
      IsSquare (-7 * (x : ℤ) - 8 * (y : ℤ) + 8 * (z : ℤ) + 16 * (w : ℤ)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases one : n = 1
      · subst n
        exact ⟨0,0,0,1,by decide,⟨0,by decide⟩,4,by decide⟩
      by_cases free : ∀ k : ℕ, 1 < k → ¬ k^4 ∣ n
      · obtain ⟨a,v,d,hd,witness⟩ := h2 n (by omega) free
        let M := 6*((n : ℤ)-(a : ℤ)^4) - d^2
        have pos : 0 < M := by
          obtain ⟨s,D,_,_,_,hs,hD,eq,_⟩ := witness
          change M = s^2*D at eq
          rw [eq]
          positivity
        obtain ⟨B,C,eq,h3,h0,cone⟩ := (h1 M d pos).mpr witness
        exact recoverJ n a v d B C hd eq h3 h0 cone
      · push Not at free
        obtain ⟨k,hk,m,rfl⟩ := free
        have hm : 0 < m := by
          by_contra! hz
          rw [show m = 0 by omega, mul_zero] at hn
          omega
        have lt : m < k^4*m :=
          lt_mul_of_one_lt_left hm (hk.trans_le (Nat.le_self_pow (by decide) k))
        exact scaleJ (ih m lt hm)
  exact fun n hn => all n (by omega)

end OMA.R_oeis_a281977_R1_H2_R1_H2_R1_H2_R1
