import OMAReductions.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1
import Mathlib

private lemma pow_inc (x d k : ℕ) : ∃ u, (x+d)^k = x^k + d*u := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨x^k + u*(x+d), by rw [pow_succ, hu]; ring⟩

theorem OMA.solution : OMA.R_oeis_a384537_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro a q e ha hq
  let F := fun x : ℕ => 2*x^(e+1) + a*x^e + q*x + 2
  have ordered (x y : ℕ) (hxy : x ≤ y) (hy : y < 2^a)
      (dx : 2^a ∣ F x) (dy : 2^a ∣ F y) : x = y := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
    obtain ⟨u,hu⟩ := pow_inc x d (e+1)
    obtain ⟨v,hv⟩ := pow_inc x d e
    have eq : F (x+d) = F x + (2*u+a*v+q)*d := by
      unfold F
      rw [hu,hv]
      ring
    rw [eq] at dy
    have delta := Nat.dvd_sub dy dx
    rw [Nat.add_sub_cancel_left] at delta
    have ho : Odd (2*u+a*v+q) := by
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hq
      exact ⟨u+i*v+j, by rw [hi,hj]; ring⟩
    have cop := (Nat.coprime_two_left.mpr ho).pow_left a
    have dd : 2^a ∣ d := cop.dvd_of_dvd_mul_left delta
    by_cases hd : d = 0
    · omega
    have := Nat.le_of_dvd (by omega : 0 < d) dd
    omega
  intro x y hx hy dx dy
  rcases le_total x y with h | h
  · exact ordered x y h hy dx dy
  · exact (ordered y x h hx dy dx).symm
