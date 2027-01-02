import OMAStatements.S_oeis_a348032_c2
import Mathlib.Init

open OMA.S_oeis_a348032_c2

private def odds (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => odds m i + if 2 ∣ i+1 then 0 else weight m (i+1)

private theorem oddWeight (n j : Nat) : weight (2*n) (2*j+1) = weight n (2*j+1) := by
  have hc : Nat.Coprime (2*j+1) 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec, show (2*j+1)%2 = 1 by omega, Nat.gcd_one_left]
  unfold weight
  have hh : 2*j+1 ∣ 2*n ↔ 2*j+1 ∣ n :=
    ⟨hc.dvd_of_dvd_mul_left,fun h => Nat.dvd_trans h ⟨2,Nat.mul_comm 2 n⟩⟩
  simp only [hh]

private theorem evenWeight (n j : Nat) : weight (2*n) (2*j) = 2*weight n j := by
  unfold weight
  simp only [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  split <;> simp

private theorem splitParity (n j : Nat) :
    total (2*n) (2*j) = 2*total n j + odds n (2*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ, total, total, total, odds, odds,
      if_pos (by omega : 2 ∣ 2*j+1+1), if_neg (by omega : ¬2 ∣ 2*j+1)]
    rw [oddWeight, show 2*j+1+1 = 2*(j+1) by omega, evenWeight, ih]
    omega

private theorem extended (n r : Nat) (hn : 0 < n) : total n (n+r) = sigma n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hn' : ¬ n+r+1 ∣ n := fun h => by have := Nat.le_of_dvd hn h; omega
    rw [Nat.add_succ,total, ih,weight,if_neg hn',Nat.add_zero]

private theorem strict (n j : Nat) (he : 2 ∣ n) :
    0 < odds n (j+2) ∧ odds n (j+2) < total n (j+2) := by
  induction j with
  | zero => simp [odds,total,weight,he]
  | succ j ih =>
    rw [show j+1+2 = j+2+1 by omega,odds,total]
    split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a348032_c2.main := by
  intro n hn he
  have h := strict n (2*n-2) he
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*n)] at h
  have hx : total n (2*n) = sigma n := by
    rw [show 2*n = n+n by omega,extended n n hn]
  rw [hx] at h
  have heq : sigma (2*n) = 2*sigma n + odds n (2*n) := splitParity n n
  refine ⟨by omega,by omega,?_⟩
  intro hp hd
  rw [hp] at hd
  obtain ⟨k,hk⟩ := hd
  by_cases hk' : k ≤ 2
  · have := Nat.mul_le_mul_left (2*n) hk'
    omega
  · have := Nat.mul_le_mul_left (2*n) (show 3 ≤ k by omega)
    omega
