import OMAReductions.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1
import Mathlib

open OeisA120424 Finset Filter OMA.R_OeisA120424_conjecture1_R1_H2_R1

private theorem advance (b : ℕ → ℕ)
    (step : ∀ i, b (i+2) = f (b i+b (i+1))) (i s : ℕ) (q : ℤ)
    (ho : Odd (b i)) (hd : (b (i+1):ℤ)-b i = 2^s*q) :
    2*b (i+s+1)+b (i+s) = 2*b (i+1)+b i ∧
    (b (i+s+1):ℤ)-b (i+s) = (-1:ℤ)^s*q := by
  induction s generalizing i q with
  | zero => simpa using hd
  | succ s ih =>
    rw [show (2:ℤ)^(s+1)*q=2*(2^s*q) by ring] at hd
    have hodd : Odd (b (i+1)) := by rw [Nat.odd_iff] at ho ⊢; omega
    have hav : 2*b (i+2) = b i+b (i+1) := by
      rw [Nat.odd_iff] at ho hodd
      rw [step,f,if_pos (by omega : (b i + b (i+1))%2=0)]
      omega
    have hn : (b ((i+1)+1):ℤ)-b (i+1) = 2^s*(-q) := by
      change (b (i+2):ℤ)-b (i+1) = _
      rw [mul_neg]
      omega
    obtain ⟨h1,h2⟩ := ih (i+1) (-q) hodd hn
    rw [show i+1+s = i+(s+1) by omega] at h1 h2
    constructor
    · change _ = 2*b (i+2)+b (i+1) at h1
      rw [h1]
      omega
    · rw [h2,pow_succ]
      ring

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA120424_conjecture1_R1_H2_R1_H1_R1.H1
  let b := fun n => f (a n)
  let P := fun n => b n % 2 = 0
  intro pos E O
  have first : pos 0 = 2 := by
    change Nat.nth P 0 = 2
    have hex : ∃ n, P n := ⟨2,by decide⟩
    rw [Nat.nth_zero_of_exists hex]
    apply le_antisymm (Nat.find_min' hex (by decide : P 2))
    by_contra! lt
    have hh := Nat.find_spec hex
    have hn : ∀ n < 2, ¬ P n := by
      intro n h
      interval_cases n <;> decide
    exact hn _ lt hh
  have step (i : ℕ) : b (i+2) = f (b i + b (i+1)) := by unfold b; rw [a, Nat.add_comm]
  have ev (j : ℕ) : P (pos j) := by
    apply Nat.nth_mem_of_ne_zero (p:=P)
    change pos j ≠ 0
    cases j with
    | zero => omega
    | succ j =>
      have hr : pos (j+1) = pos j + padicValNat 2 (b (pos j)) + 2 := return_index j
      omega
  have cop (i : ℕ) : (b i).Coprime (b (i+1)) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change (b (i+1)).Coprime (b (i+2))
      rw [step]
      apply Nat.Coprime.of_dvd_right _ (Nat.coprime_add_self_right.mpr ih.symm)
      unfold f
      split
      · exact ⟨2,by omega⟩
      · exact dvd_rfl
  refine ⟨by unfold E; rw [first]; decide,by unfold O; rw [first]; decide,?_⟩
  intro j
  let i := pos j
  let s := padicValNat 2 (b i)
  let q := Nat.divMaxPow (b i) 2
  have hq : Odd q := Nat.not_even_iff_odd.mp (fun h => Nat.not_dvd_divMaxPow
    (by decide : 1 < 2) (transformed_pos i).ne' (even_iff_two_dvd.mp h))
  have hqz : Odd (q:ℤ) := by obtain ⟨k,hk⟩ := hq; exact ⟨k,by exact_mod_cast hk⟩
  have hev : b i % 2 = 0 := ev j
  have ho : Odd (b (i+1)) := by
    by_contra hn
    have hd := even_iff_two_dvd.mp ((Nat.even_or_odd _).resolve_right hn)
    have := Nat.eq_one_of_dvd_coprimes (cop i) (Nat.dvd_of_mod_eq_zero hev) hd
    omega
  have sum : b (i+2) = b i + b (i+1) := by
    rw [step,f,if_neg]
    rw [Nat.odd_iff] at ho
    omega
  have diff : (b (i+2):ℤ)-b (i+1) = 2^s*(q:ℤ) := by
    rw [sum,Nat.cast_add,add_sub_cancel_right]
    exact_mod_cast (Nat.pow_padicValNat_mul_divMaxPow 2 (b i)).symm
  have ret : pos (j+1) = i+1+s+1 := by
    have h : pos (j+1) = i+s+2 := return_index j
    omega
  obtain ⟨h1,h2⟩ := advance b step (i+1) s q ho diff
  obtain ⟨last,odd⟩ := first_even_after_halvings b step (i:=i+1) ho hqz diff
  have sum' : b (i+1+s+1+1) = b (i+1+s) + b (i+1+s+1) := by
    rw [show i+1+s+1+1 = (i+1+s)+2 by omega,step,f,if_neg]
    have h := odd s le_rfl
    rw [Nat.odd_iff] at h
    rw [show i+1+(s+1) = i+1+s+1 by omega] at last
    omega
  change b (pos (j+1))+b (pos (j+1)+1) = 2*b i+3*b (i+1) ∧
    2*(b (pos (j+1)):ℤ)-b (pos (j+1)+1) = (-1:ℤ)^s*q
  rw [show i+1+1 = i+2 by omega,sum] at h1
  rw [ret,sum']
  constructor <;> omega
