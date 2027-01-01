import OMAReductions.R_oeis_a372457_R2_H1_R1_H2_R1_H2_R1

namespace OMA.Lift19
-- Uses ordinarybob's roots_exist and symmetric_least from R2.
open OMA.R_oeis_a372457_R2

-- Newton iteration for x³ = 1. We check the resulting root directly.
def root (a : ℕ) : ℕ :=
  let m := 19^a
  let c := (2*m+1)/3
  (fun x : ℕ => x * (1 + c * (m + 1 - x^3 % m)) % m)^[11] 7

-- A lower bound at the left endpoint suffices throughout a window.
lemma window (a b e : ℕ) (lo : a ≤ e) (hi : e ≤ b)
    (cert : root a < 19^a ∧ 19^a ∣ (root a)^2 + root a + 1 ∧
      ¬ 19 ∣ 2 * root a + 1 ∧ 7^b ≤ min (root a) (19^a - 1 - root a)) :
    sInf {k : ℕ | 7^e ∣ k^2+k+1} ≤ sInf {k : ℕ | 19^e ∣ k^2+k+1} := by
  obtain ⟨hl, hd, hs, hb⟩ := cert
  have least := symmetric_least (by decide : Nat.Prime 19) hl hd hs
  have hit (p r c : ℕ) (hp : 0 < p) (hr : r < p) (h : p ∣ r^2+r+1)
      (hc : p ∣ 1 + c*(2*r+1)) : ∃ k < p^e, p^e ∣ k^2+k+1 := by
    cases e with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ i =>
      obtain ⟨k,hk,_,hd'⟩ := roots_exist hp hr h hc i
      exact ⟨k,hk,hd'⟩
  obtain ⟨x,hx,hx'⟩ := hit 7 2 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y,_,hy⟩ := hit 19 7 5 (by decide) (by decide) (by decide) (by decide)
  let S (p : ℕ) : Set ℕ := {k : ℕ | p^e ∣ k^2+k+1}
  have lx : x ∈ S 7 := hx'
  have ly : y ∈ S 19 := hy
  have hr : 19^e ∣ (sInf (S 19))^2 + sInf (S 19) + 1 := Nat.sInf_mem (s := S 19) ⟨y,ly⟩
  exact (Nat.sInf_le lx).trans (hx.le.trans ((Nat.pow_le_pow_right (by decide : 0 < 7) hi).trans
    (hb.trans (least.2 (dvd_trans (pow_dvd_pow 19 lo) hr)))))

end OMA.Lift19

open OMA.Lift19 in
theorem OMA.solution : OMA.R_oeis_a372457_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro e hlo hhi
  by_cases h : e ≤ 1150
  · exact window 813 1150 e hlo h (by decide +kernel)
  · exact window 1151 1624 e (by omega) hhi (by decide +kernel)
