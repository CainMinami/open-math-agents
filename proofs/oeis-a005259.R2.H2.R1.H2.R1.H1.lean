import OMAReductions.R_oeis_a005259_R2_H2_R1_H2_R1

-- Credit: @timosachsenberg

-- Finite modular certificate for the Apéry polynomial of degree 3511.
namespace OMA.R_oeis_a005259_R2_H2_R1_H2_R1.Certificate
open Finset

/-- State after terms 0 to k. The entries are the unsquared binomial product,
the current power of t, and the partial sum modulo M. -/
def scan (n t M : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | k+1 =>
    let a := scan n t M k
    let u := a.1 * (n-k) * (n+k+1) / (k+1)^2
    let z := a.2.1 * t % M
    (u, z, (a.2.2 + u*u*z) % M)

theorem scan_spec (n t M k : ℕ) :
    (scan n t M k).1 = n.choose k * (n+k).choose k ∧
    ((scan n t M k).2.1 : ZMod M) = (t : ZMod M)^k ∧
    ((scan n t M k).2.2 : ZMod M) =
      ∑ i ∈ range (k+1), (n.choose i : ZMod M)^2 * ((n+i).choose i : ZMod M)^2 * (t : ZMod M)^i := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    have hu : n.choose k * (n+k).choose k * (n-k) * (n+k+1) / (k+1)^2 =
        n.choose (k+1) * (n+(k+1)).choose (k+1) := by
      have he : n.choose k * (n+k).choose k * (n-k) * (n+k+1) =
          n.choose (k+1) * (n+(k+1)).choose (k+1) * (k+1)^2 := by
        rw [show n+(k+1) = n+k+1 by omega]
        calc
          _ = (n.choose k * (n-k)) * ((n+k+1) * (n+k).choose k) := by ring
          _ = _ := by rw [← Nat.choose_succ_right_eq, Nat.add_one_mul_choose_eq]; ring
      rw [he, Nat.mul_div_cancel _ (by positivity)]
    simp only [scan, ih.1, hu, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      ih.2.1, ih.2.2, true_and]
    constructor
    · exact (pow_succ _ _).symm
    · rw [sum_range_succ _ (k+1), pow_succ _ k]
      ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem result : (scan 3511 11134472043 (3511^3) 3511).2.2 = 18318101806 := by decide +kernel

theorem finite_sum : OMA.R_oeis_a005259_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a005259_R2_H2_R1_H2_R1.H1
  rw [← (scan_spec 3511 11134472043 (3511^3) 3511).2.2, result, ne_eq, ZMod.natCast_eq_zero_iff]
  decide +kernel

end OMA.R_oeis_a005259_R2_H2_R1_H2_R1.Certificate

theorem OMA.solution : OMA.R_oeis_a005259_R2_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a005259_R2_H2_R1_H2_R1.Certificate.finite_sum
