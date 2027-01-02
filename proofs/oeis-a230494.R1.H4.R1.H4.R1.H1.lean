import OMAReductions.R_oeis_a230494_R1_H4_R1_H4_R1
import Mathlib

private theorem rootsD (y : ℕ) (hy : 2 ≤ y)
    (hs : ∀ d : ℕ, d.Prime → 7 ≤ d → d^2 < 2*y^2 → d%8 = 1 ∨ d%8 = 7 →
        ∃ t : ℕ, 1 ≤ t ∧ d ∣ 2*t^2-1 ∧ y%d ≠ t%d ∧ (y+t)%d ≠ 0) : (2*y^2-1).Prime := by
  have hpos : 2 ≤ 2*y^2-1 := by
    have : 4 ≤ y^2 := by nlinarith
    omega
  by_contra hn
  let d := (2*y^2-1).minFac
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_sq_le_self (by omega : 0 < 2*y^2-1) hn
  change d^2 ≤ 2*y^2-1 at hd
  have hdiv : d ∣ 2*y^2-1 := Nat.minFac_dvd _
  have hne : d ≠ 2 := by rintro he; rw [he] at hdiv; omega
  let _ : Fact d.Prime := ⟨hp⟩
  have root (u : ℕ) (hu : 1 ≤ u) (h : d ∣ 2*u^2-1) :
      1 = 2*(u : ZMod d)^2 := by
    have he : 2*u^2-1+1 = 2*u^2 := Nat.sub_add_cancel (by nlinarith)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have e := congrArg (fun n : ℕ => (n : ZMod d)) he
    rw [Nat.cast_add,hz,zero_add] at e
    push_cast at e
    exact e
  have ry := root y (by omega) hdiv
  have hqr : d%8=1 ∨ d%8=7 := by
    apply (ZMod.exists_sq_eq_two_iff hne).mp
    refine ⟨2*(y:ZMod d), ?_⟩
    linear_combination 2*ry
  have h2 := hp.two_le
  have h7 : 7 ≤ d := by omega
  obtain ⟨t,ht,hdt,hyt,hadd⟩ := hs d hp h7 (by omega) hqr
  have rt := root t ht hdt
  have hn2 : (2 : ZMod d) ≠ 0 := by
    have := (ZMod.natCast_eq_zero_iff 2 d).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    simpa using this
  have eq := mul_left_cancel₀ hn2 (ry.symm.trans rt)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with hh|hh
  · exact hyt ((ZMod.natCast_eq_natCast_iff y t d).mp hh)
  · apply hadd
    apply Nat.dvd_iff_mod_eq_zero.mp
    apply (ZMod.natCast_eq_zero_iff (y+t) d).mp
    rw [Nat.cast_add, hh, neg_add_cancel]

theorem OMA.solution : OMA.R_oeis_a230494_R1_H4_R1_H4_R1.H1 := rootsD
