import OMAReductions.R_oeis_a099119_R1_H2_R1
import Mathlib

/-!
Search over the unused factorial cofactor z, not the two consecutive
endpoints X and Y. Both limiting prime powers can be removed from the
search space. The larger endpoint has a lower bound L, giving an upper
bound on z. Finally the sum of the endpoints is recovered from a square
test, and the orientation determines two simultaneous congruences.
-/

namespace OMA.R_oeis_a099119_R1_H2_R1_H2_R1
open OMA.S_oeis_a099119

private lemma lift {p d g a e : ℕ} (_hp : p.Prime) (hd : 0 < d) (hg : 0 < g)
    (gd : g ∣ d) (nd : ¬p ∣ d/g) (dv : p^(e-d.factorization p) ∣ a) :
    p^e ∣ g*a := by
  have val : d.factorization p = g.factorization p := by
    have pos : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd gd) hg
    have h := congrArg (fun t : ℕ => t.factorization p) (Nat.mul_div_cancel' gd)
    rw [Nat.factorization_mul hg.ne' pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,add_zero] at h
    exact h.symm
  rw [val] at dv
  have h := Nat.mul_dvd_mul (Nat.ordProj_dvd g p) dv
  rw [← pow_add] at h
  exact dvd_trans (pow_dvd_pow p (by omega : e ≤ g.factorization p + (e-g.factorization p))) h

def H1 : Prop :=
  ∀ P Q g x y F z : ℕ, P.Coprime Q → P ∣ g*x → Q ∣ g*y →
    F = g*x*y*z → z ∣ F/(P*Q)

def H2 : Prop :=
  ∀ X Y P Q d B z C : ℕ, 0 < X → 0 < Y → P ∣ X → Q ∣ Y →
    B < max X Y → (X=Y+d ∨ Y=X+d) → X*Y*z = C →
    let L := max (B+1) (max P Q)
    L*(L-d)*z ≤ C

def H3 : Prop :=
  ∀ X Y P Q d B g F z : ℕ, 0 < z → P ∣ X → Q ∣ Y →
    B < max X Y → (X=Y+d ∨ Y=X+d) → X*Y*z = g*F → Nat.gcd X Y = g →
    let D := d^2 + 4*(g*F/z)
    let W := Nat.sqrt D
    W^2 = D ∧ 2*B < W+d ∧ Nat.gcd ((W+d)/2) ((W-d)/2) = g ∧
      ((2*P ∣ W+d ∧ 2*Q ∣ W-d) ∨ (2*P ∣ W-d ∧ 2*Q ∣ W+d))

def H4 : Prop :=
  ∀ pair ∈ estimates, ∀ m r u g : ℕ, 21 ≤ m*r → 2 ≤ m → m < r →
    r.Prime → u.Prime → u ∣ m → g ∣ pair.1 → 0 < g →
    ¬ r ∣ pair.1 / g → ¬ u ∣ pair.1 / g →
    let d := pair.1
    let F := (m*r).factorial
    let P := r^m
    let Q := u^((m*r-1).factorial.factorization u+1)
    let L := max (pair.2+1) (max P Q)
    ∀ z : ℕ, 0 < z → z ∣ F/(P*Q) → L*(L-d)*z ≤ g*F →
    let D := d^2 + 4*(g*F/z)
    let W := Nat.sqrt D
    W^2 = D → 2*pair.2 < W+d → Nat.gcd ((W+d)/2) ((W-d)/2) = g →
      ¬ ((2*P ∣ W+d ∧ 2*Q ∣ W-d) ∨ (2*P ∣ W-d ∧ 2*Q ∣ W+d))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a099119_R1_H2_R1.H2 := by
  intro strip bound recover none pair mem m r u g x y hs hm mr hr hu um gd gp dr du gap cop big fac px qy
  have hd : 0 < pair.1 := by
    have all : estimates.all (fun t => decide (0 < t.1)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp all _ mem)
  let F := (m*r).factorial
  let P := r^m
  let Q := u^((m*r-1).factorial.factorization u+1)
  have X : P ∣ g*x := lift hr hd gp gd dr px
  have Y : Q ∣ g*y := lift hu hd gp gd du qy
  have ne : r ≠ u := fun h => by have := Nat.le_of_dvd (by omega : 0 < m) um;omega
  have pq : P.Coprime Q := Nat.coprime_pow_primes _ _ hr hu ne
  obtain ⟨z,hz⟩ := fac
  have positive : 0 < g*x*y*z := hz ▸ Nat.factorial_pos (m*r)
  have zp : 0 < z := Nat.pos_of_mul_pos_left positive
  have xp : 0 < g*x := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right positive)
  have yp : 0 < g*y := Nat.mul_pos gp (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right positive))
  have prod : g*x*(g*y)*z = g*F := by unfold F;rw [hz];ring
  rw [← Nat.mul_max_mul_left] at big
  have side : g*x=g*y+pair.1 ∨ g*y=g*x+pair.1 := by
    rcases gap with h|h
    · left;rw [h,mul_add,Nat.mul_div_cancel' gd]
    · right;rw [h,mul_add,Nat.mul_div_cancel' gd]
  have common : Nat.gcd (g*x) (g*y) = g := by rw [Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  have dz := strip P Q g x y F z pq X Y hz
  have sz := bound _ _ _ _ _ _ _ _ xp yp X Y big side prod
  obtain ⟨sq,hi,cd,checks⟩ := recover _ _ _ _ _ _ _ _ _ zp X Y big side prod common
  exact none pair mem m r u g hs hm mr hr hu um gd gp dr du z zp dz sz sq hi cd checks

end OMA.R_oeis_a099119_R1_H2_R1_H2_R1
