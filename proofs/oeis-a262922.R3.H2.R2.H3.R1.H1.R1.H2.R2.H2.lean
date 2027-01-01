import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2
import Mathlib

/-! Second differences contract by at least a factor of two. -/

private lemma gain (L t : ℕ) :
    ∃ d : ℕ, 40*(d+L+2*t+2)*t < 2^d := by
  let n := 200*(L+t+1)
  have hn : n = 200*(L+t+1) := rfl
  have hpow : n < 2^n := Nat.lt_pow_self (by decide)
  refine ⟨n+n, ?_⟩
  rw [pow_add]
  apply lt_of_le_of_lt _ (Nat.mul_self_lt_mul_self hpow)
  have h1 : n+n+L+2*t+2 ≤ 3*n := by omega
  have h2 : 120*t ≤ n := by omega
  nlinarith [Nat.mul_le_mul_right t h1, Nat.mul_le_mul_left n h2]

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2.H2 := by
  intro R K t e b g _ inc hn hm blocks L
  obtain ⟨d,hd⟩ := gain L t
  obtain ⟨m,hk,hs⟩ := blocks (d+L+2*t)
  let z := fun i => (e (i+t+t) : ℤ) + e i - 2*(e (i+t) : ℤ)
  have step : ∀ i, m ≤ i → i ≤ m+d+L → 2*(z (i+1)).natAbs ≤ (z i).natAbs := by
    intro i hi htop
    obtain ⟨h0, hg, _⟩ := hs i hi (by omega)
    obtain ⟨h1, hg', _⟩ := hs (i+t) (by omega) (by omega)
    have h2 := (hs (i+t+t) (by omega) (by omega)).1
    have eq : z i = (g i : ℤ)*z (i+1) := by
      dsimp only [z]
      rw [show i+1+t+t = i+t+t+1 by omega, show i+1+t = i+t+1 by omega,
        hn (i+t+t) (by omega), hn i (by omega), hn (i+t) (by omega),
        hm (i+t+t) (by omega) h2, hm i (by omega) h0, hm (i+t) (by omega) h1, hg', hg]
      push_cast
      ring
    rw [eq, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ h0
  have hz : (z m).natAbs < 2^d := by
    apply lt_of_le_of_lt _ hd
    have h1 := (hs m le_rfl (by omega)).2.2
    have h2 := (hs (m+t) (by omega) (by omega)).2.2
    have h3 := inc m hk
    have h4 := inc (m+t) (by omega)
    dsimp only [z]
    omega
  have dec : ∀ j, j ≤ d+L → 2^j * (z (m+j)).natAbs ≤ (z m).natAbs := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_assoc, ← Nat.add_assoc]
      exact (Nat.mul_le_mul_left _ (step (m+j) (by omega) (by omega))).trans (ih (by omega))
  refine ⟨m+d, by omega, ?_⟩
  intro i hi hit
  have h := hs i (by omega) (by omega)
  refine ⟨h.1,h.2.1,?_⟩
  have he := dec (i-m) (by omega)
  rw [Nat.add_sub_of_le (by omega : m ≤ i)] at he
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ i-m by omega)
  have hv : (z i).natAbs = 0 := by
    by_contra! a
    have h' := Nat.le_mul_of_pos_right (2^(i-m)) (show 0 < (z i).natAbs by omega)
    omega
  dsimp only [z] at hv
  omega
