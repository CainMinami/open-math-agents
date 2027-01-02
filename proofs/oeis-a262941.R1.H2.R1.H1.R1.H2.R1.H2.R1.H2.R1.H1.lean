import OMAReductions.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Splitting the triangular summand into two norm forms. -/

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_oeis_a262941_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm hv hgood
  have orient (n : ℕ) (ho : n%2 = 1) (hs : ∃ x y : ℕ, n = x^2+y^2) :
      ∃ a b : ℕ, n = a^2+b^2 ∧ a%2 = 1 ∧ b%2 = 0 := by
    have par (x : ℕ) : x^2%2 = x%2 := by
      rw [Nat.pow_mod]
      exact (by decide : ∀ r : ℕ, r < 2 → r^2%2 = r) _ (Nat.mod_lt _ (by decide))
    obtain ⟨x,y,rfl⟩ := hs
    have hpx := par x
    have hpy := par y
    by_cases hx : x%2 = 1
    · exact ⟨x,y,rfl,hx,by omega⟩
    · exact ⟨y,x,add_comm _ _,by omega,by omega⟩
  obtain ⟨a,b,hab,ha,_⟩ := orient _ (by omega : (8*m+1)%2 = 1)
    (Nat.eq_sq_add_sq_iff.mpr hv)
  by_cases h : a = 1
  · subst a
    have he : 8*m = b^2 := by norm_num at hab; omega
    have hnp : ¬ Nat.Prime (8*m+1) := fun hp => hgood hp ⟨b,by rw [he,sq]⟩
    let n := 8*m+1
    let r := n.minFac
    let t := n / r
    have hr : 1 < r := (Nat.minFac_prime (show n ≠ 1 by unfold n; omega)).one_lt
    have ht : 1 < t := hr.trans_le (Nat.minFac_le_div (by unfold n; omega) hnp)
    have hrt : r*t = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have decomp (d : ℕ) (hd : d ∣ n) :
        ∃ u v : ℕ, d = u^2+v^2 ∧ u%2 = 1 ∧ v%2 = 0 := by
      refine orient d ?_ ?_
      · by_contra hn
        have h2 : 2 ∣ d := by omega
        have := h2.trans hd
        unfold n at this
        omega
      · apply Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
        have hz := (ZMod.natCast_eq_zero_iff n d).mpr hd
        unfold n at hz
        rw [he] at hz
        push_cast at hz
        exact ⟨(b : ZMod d),by rw [← sq]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩
    obtain ⟨u,v,hu,huo,hve⟩ := decomp r (by rw [← hrt]; exact dvd_mul_right _ _)
    obtain ⟨w,s,hw,hwo,hse⟩ := decomp t (by rw [← hrt]; exact dvd_mul_left _ _)
    refine ⟨u*w+v*s,((u:ℤ)*s-v*w).natAbs,?_,?_,?_⟩
    · change n = _
      rw [← hrt,hu,hw]
      zify
      rw [sq_abs]
      ring
    · rw [Nat.add_mod,Nat.mul_mod,Nat.mul_mod v s,huo,hwo,hve,hse]
    · have hu1 : 1 ≤ u := by omega
      have hw1 : 1 ≤ w := by omega
      have hbig : 1 ≤ u*w := Nat.mul_pos hu1 hw1
      by_cases hv0 : v = 0
      · have : 1 < u := by
          by_contra! hle
          rw [show u = 1 by omega, hv0] at hu
          norm_num at hu
          omega
        have := Nat.le_mul_of_pos_right u hw1
        omega
      by_cases hs0 : s = 0
      · have : 1 < w := by
          by_contra! hle
          rw [show w = 1 by omega, hs0] at hw
          norm_num at hw
          omega
        have := Nat.le_mul_of_pos_left w hu1
        omega
      have hvs : 0 < v*s := Nat.mul_pos (by omega) (by omega)
      omega
  · exact ⟨a,b,hab,ha,h⟩

