import OMAReductions.R_oeis_a069228_R1_H1_R1_H2_R1
import Mathlib

/-!
# An arithmetic obstruction to a constant divisor product

Credit: @ckpxgfnksd-max
Source: https://oeis.org/A069228
Statement by @Dugongue. We use the primitive pairs in R1 and
the rigidity theorem of @Zihanbubu (#402778).

Clear each denominator d with the matrix having rows (0,d) and (1,1).
A positive even number of steps gives positive off-diagonal entries
and determinant P, the product of the denominators. If the starting
pair returns then its eigenvalue is P, so the trace is P+1.
Primitivity now forces P-1 to be a positive integer combination of
the entries of the pair at every phase.

H1 is proved below for all such matrices. H2 asks only about individual
pairs and a fixed integer. This recurrence question remains open.
-/

namespace OMA.R_oeis_a069228_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a069228 Finset
open OMA.R_oeis_a069228_R1 (pair_bounds)
open OMA.R_oeis_a069228_R1_H1_R1_H2_R1 (rigidity)

def H1 : Prop :=
  ∀ x y P A B C D : ℕ, 0 < x → 0 < y → x.Coprime y →
    0 < P → 0 < B → 0 < C → A*D = B*C + P →
    A*x + B*y = P*x → C*x + D*y = P*y →
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ P = 1 + r*x + s*y

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ r s : ℕ, 0 < r → 0 < s →
    2^38 ≠ 1 + r*a (n+2) + s*a (n+3)

private lemma row {x y P A B : ℕ} (hx : 0 < x) (hb : 0 < B)
    (cop : x.Coprime y) (eq : A*x + B*y = P*x) :
    ∃ s : ℕ, 0 < s ∧ B = x*s ∧ A+s*y = P := by
  have dv : x ∣ B*y := by
    rw [Nat.dvd_add_iff_right (dvd_mul_left x A), eq]
    exact dvd_mul_left _ _
  obtain ⟨s,hs⟩ := cop.dvd_of_dvd_mul_right dv
  refine ⟨s, Nat.pos_of_ne_zero (fun e => by simp [e] at hs; omega), hs, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hx
  rw [← eq, hs]
  ring

theorem positive_combination : H1 := by
  intro x y P A B C D hx hy cop hp hb hc det e f
  obtain ⟨s,hs,eb,ea⟩ := row hx hb cop e
  obtain ⟨r,hr,ec,ed⟩ := row hy hc cop.symm ((add_comm _ _).trans f)
  have tr : A+D = P+1 := by
    apply Nat.eq_of_mul_eq_mul_right hp
    calc
      (A+D)*P = A*(D+r*x) + D*(A+s*y) := by rw [ea, ed, add_mul]
      _ = A*D + (A*r*x + D*(A+s*y)) := by ring
      _ = B*C + P + (A*r*x + D*(A+s*y)) := by rw [det]
      _ = (A+s*y)*(D+r*x) + P := by rw [eb, ec]; ring
      _ = (P+1)*P := by rw [ea, ed]; ring
  exact ⟨r,s,hr,hs,by omega⟩

/-- Two steps at a time keep the determinant positive. -/
theorem transfer (x d : ℕ → ℕ) (hd : ∀ i, 0 < d i)
    (rule : ∀ i, d i * x (i+2) = x i + x (i+1)) (k : ℕ) :
    let P := ∏ i ∈ range (2*k), d i
    ∃ A B C D : ℕ, 0 < A ∧ 0 < D ∧ (0 < k → 0 < B ∧ 0 < C) ∧
      A*D = B*C + P ∧ A*x 0 + B*x 1 = P*x (2*k) ∧
      C*x 0 + D*x 1 = P*x (2*k+1) := by
  induction k with
  | zero => exact ⟨1,0,0,1,by simp⟩
  | succ k ih =>
    let j := 2*k
    let P := ∏ i ∈ range j, d i
    let u := d j
    let v := d (j+1)
    have hu : 0 < u := hd _
    have hv : 0 < v := hd _
    obtain ⟨A,B,C,D,ha,hd',_,det,e,f⟩ := ih
    change A*D = B*C + P at det
    change A*x 0 + B*x 1 = P*x j at e
    change C*x 0 + D*x 1 = P*x (j+1) at f
    have g : (A+C)*x 0 + (B+D)*x 1 = P*u*x (j+2) := by
      calc
        _ = (A*x 0 + B*x 1) + (C*x 0 + D*x 1) := by ring
        _ = _ := by rw [e, f, mul_assoc P u, show u*x (j+2) = _ from rule j, mul_add]
    dsimp only
    rw [show 2*(k+1) = j+2 by unfold j; ring, prod_range_succ, prod_range_succ]
    refine ⟨v*(A+C),v*(B+D),A+C+u*C,B+D+u*D,by positivity,by positivity,
      fun _ => ⟨by positivity,by positivity⟩, ?_, ?_, ?_⟩
    · change v*(A+C)*(B+D+u*D) = v*(B+D)*(A+C+u*C) + P*u*v
      calc
        _ = v*(B+D)*(A+C) + v*u*(A*D) + v*u*C*D := by ring
        _ = _ := by rw [det]; ring
    · change _ = P*u*v*x (j+2)
      rw [mul_right_comm (P*u) v, ← g]
      ring
    · change _ = P*u*v*x (j+1+2)
      calc
        _ = u*(C*x 0 + D*x 1) + ((A+C)*x 0 + (B+D)*x 1) := by ring
        _ = _ := by
          rw [f, g, mul_assoc (P*u) v, show v*x (j+1+2) = _ from rule (j+1)]
          ring

theorem main : H1 → H2 → OMA.R_oeis_a069228_R1_H1_R1_H2_R1.H2 := by
  intro h test N
  by_contra! fixed
  have cyc := rigidity N fixed
  obtain ⟨n,hn,bad⟩ := test N
  let x := fun i : ℕ => a (n+i+2)
  let d := fun i : ℕ => (a (n+i+3)+a (n+i+2)).gcd 4
  have hd : ∀ i, 0 < d i := fun i => Nat.gcd_pos_of_pos_right _ (by decide)
  have rel (i : ℕ) : d i * x (i+2) = x i + x (i+1) := by
    rw [add_comm (x i) (x (i+1))]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left (a (n+i+3) + a (n+i+2)) 4)
  obtain ⟨A,B,C,D,_,_,pos,det,e,f⟩ := transfer x d hd rel 18
  have last : (∏ i ∈ range (2*18), d i) = 2^38 := fixed n hn
  have left : x (2*18) = a (n+2) := cyc n hn
  have right : x (2*18+1) = a (n+3) := by
    simpa only [x, show n+(2*18+1)+2 = n+1+36+2 by omega] using cyc (n+1) (by omega)
  rw [last] at det e f
  rw [left] at e
  rw [right] at f
  obtain ⟨hx,hy,cop⟩ := pair_bounds n
  obtain ⟨hb,hc⟩ := pos (by decide)
  obtain ⟨r,s,hr,hs,eq⟩ := h (a (n+2)) (a (n+3)) (2^38) A B C D (by omega) (by omega) cop
    (by decide) hb hc det e f
  exact bad r s hr hs eq

end OMA.R_oeis_a069228_R1_H1_R1_H2_R1_H2_R1
