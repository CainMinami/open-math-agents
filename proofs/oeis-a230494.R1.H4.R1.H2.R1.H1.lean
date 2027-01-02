import OMAReductions.R_oeis_a230494_R1_H4_R1_H2_R1
import Mathlib

private theorem testD (y : ℕ) (hy : 2 ≤ y) :
    (2*y^2-1).Prime ↔
    ∀ d : ℕ, 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 →
      (2*(y%d)^2)%d ≠ 1 := by
  have hpos : 2 ≤ 2*y^2-1 := by
    have : 4 ≤ y^2 := by nlinarith
    omega
  have e : 2*y^2-1+1=2*y^2 := by omega
  have modD (d : ℕ) : (2*(y%d)^2)%d = (2*y^2)%d := by
    rw [Nat.mul_mod, Nat.mul_mod 2 (y^2), Nat.pow_mod y]
  constructor
  · intro hp d hd hd2 _ hr
    rw [modD, ← e] at hr
    have hv : d ∣ 2*y^2-1 := by
      have h := Nat.mod_add_div (2*y^2-1+1) d
      rw [hr] at h
      exact ⟨(2*y^2-1+1)/d, by omega⟩
    have hlt : d < 2*y^2-1 := by nlinarith
    exact (Nat.dvd_prime hp).mp hv |>.elim (by omega) (by omega)
  · intro h
    by_contra hn
    let d := (2*y^2-1).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.minFac_sq_le_self (by omega : 0 < 2*y^2-1) hn
    change d^2 ≤ 2*y^2-1 at hd
    have hdiv : d ∣ 2*y^2-1 := Nat.minFac_dvd _
    have hne : d ≠ 2 := by rintro he; rw [he] at hdiv; omega
    let _ : Fact d.Prime := ⟨hp⟩
    have hqr : d%8=1 ∨ d%8=7 := by
      apply (ZMod.exists_sq_eq_two_iff hne).mp
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
      have he := congrArg (fun n : ℕ => (n : ZMod d)) e
      rw [Nat.cast_add,hz] at he
      push_cast at he
      refine ⟨2*(y:ZMod d), ?_⟩
      linear_combination 2*he
    have h2 := hp.two_le
    apply h d (by omega) (by omega) hqr
    rw [modD, ← e, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv,
      Nat.mod_eq_of_lt (by omega : 1 < d), zero_add, Nat.mod_eq_of_lt (by omega : 1 < d)]

theorem OMA.solution : OMA.R_oeis_a230494_R1_H4_R1_H2_R1.H1 := testD
