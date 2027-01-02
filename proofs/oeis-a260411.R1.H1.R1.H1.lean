import OMAReductions.R_oeis_a260411_R1_H1_R1
import Mathlib

/-! A sieve by prime classes modulo eight for the shifted cube problem. -/

open OMA.R_oeis_a260411_R1

private lemma two_norm_dvd (p : ℕ) (hp : p.Prime) (h8 : p%8 = 1 ∨ p%8 = 3) :
    ∃ a b : ℕ, 0 < a^2+2*b^2 ∧ a^2+2*b^2 < 3*p ∧ p ∣ a^2+2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p:=p) (by omega)).mpr h8
  let s := Nat.sqrt p
  let f := fun z : Fin (s+1) × Fin (s+1) => (z.1.val : ZMod p) + r * z.2.val
  have hsize : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hsize
  let u : ℤ := (x.1.val : ℤ) - y.1.val
  let v : ℤ := (x.2.val : ℤ) - y.2.val
  have hz : (u : ZMod p) = -r * (v : ZMod p) := by
    dsimp [f] at he
    unfold u v
    push_cast
    linear_combination he
  have hd : (p : ℤ) ∣ u^2+2*v^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hz]
    linear_combination -(v : ZMod p)^2 * hr
  have hu : u.natAbs ≤ s := by unfold u; omega
  have hv : v.natAbs ≤ s := by unfold v; omega
  have hs : s^2 < p := by
    rw [pow_two]
    have hle : s*s ≤ p := Nat.le_sqrt.mp le_rfl
    refine lt_of_le_of_ne hle ?_
    intro h
    have hdiv : s ∣ p := ⟨s,h.symm⟩
    have hlt : s < p := Nat.sqrt_lt_self hp.one_lt
    have h1 := (Nat.prime_def_lt.mp hp).2 s hlt hdiv
    rw [h1,one_mul] at h
    omega
  refine ⟨u.natAbs,v.natAbs,?_,?_,?_⟩
  · by_cases h : u.natAbs = 0
    · have g : 0 < v.natAbs := by
        by_contra! bad
        apply hne
        unfold u at h
        unfold v at bad
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      positivity
    · have g : 0 < u.natAbs := by omega
      positivity
  · have := Nat.pow_le_pow_left hu 2
    have := Nat.pow_le_pow_left hv 2
    omega
  · rw [← Int.natAbs_sq u,← Int.natAbs_sq v] at hd
    exact_mod_cast hd

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a260411_R1_H1_R1.H1 := by
  intro p hp h8
  obtain ⟨a,b,hl,hu,k,hk⟩ := two_norm_dvd p hp h8
  have hk3 : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have hk0 : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
  rcases (show k = 1 ∨ k = 2 by omega) with h|h
  · exact ⟨a,b,by simpa [h] using hk⟩
  · rw [h] at hk
    have ha : a%2 = 0 := by
      have hm : a^2%2 = 0 := by omega
      rw [Nat.pow_mod] at hm
      by_contra bad
      rw [show a%2 = 1 by omega] at hm
      norm_num at hm
    refine ⟨b,a/2,?_⟩
    rw [show a = 2*(a/2) by omega] at hk
    nlinarith only [hk]
