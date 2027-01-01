import OMAReductions.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Reversal of a fixed block across a decimal carry. -/

namespace OMA.P_A069803_carry

def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, x => rev m (x/10) + 10^m * (x%10)

lemma reflect (l : List ℕ) (h : ∀ x ∈ l, x < 10) :
    rev l.length (Nat.ofDigits 10 l) = Nat.ofDigits 10 l.reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    have hd := ih (by intro y hy; exact h y (by simp [hy]))
    rw [List.length_cons,rev,Nat.ofDigits_cons,Nat.ofDigits_reverse_cons]
    rw [show (x + 10 * Nat.ofDigits 10 l) / 10 = Nat.ofDigits 10 l by omega,
        show (x + 10 * Nat.ofDigits 10 l) % 10 = x by omega,hd]

lemma carry (m x : ℕ) (h : x+1 < 10^m) :
    ∃ t b : ℕ, t < m ∧ b%10 ≠ 0 ∧ x+1 = b*10^(m-1-t) ∧
      rev m (x+1) = rev (t+1) b ∧
      rev m (x+1) + 10^m = rev m x + 11*10^t := by
  induction m generalizing x with
  | zero => simp at h
  | succ m ih =>
    rw [pow_succ] at h
    by_cases hs : x%10=9
    · obtain ⟨t,b,ht,hnz,he,hb,hd⟩ := ih (x/10) (by omega)
      refine ⟨t,b,by omega,hnz,?_,?_,?_⟩
      · rw [show m+1-1-t=(m-1-t)+1 by omega,pow_succ,← mul_assoc,← he]
        omega
      · rw [rev,show (x+1)/10=x/10+1 by omega,show (x+1)%10=0 by omega,
          mul_zero,add_zero,hb]
      · rw [rev,rev,hs,show (x+1)/10=x/10+1 by omega,
          show (x+1)%10=0 by omega,mul_zero,pow_succ]
        omega
    · refine ⟨m,x+1,by omega,by omega,by simp,rfl,?_⟩
      rw [rev,rev,show (x+1)/10=x/10 by omega,
        show (x+1)%10=x%10+1 by omega,pow_succ]
      ring

lemma suffix (n m : ℕ) (hp : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (h : (Nat.digits 10 n).length = 2*m+1) :
    n % 10^m = rev m (n / 10^m / 10) := by
  let l := (Nat.digits 10 n).take m
  have hl : l.length = m := by
    unfold l
    rw [List.length_take,h,min_eq_left (by omega)]
  have hi := reflect l.reverse (by
    intro x hx
    exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take (List.mem_reverse.mp hx)))
  rw [List.length_reverse,hl,List.reverse_reverse] at hi
  have hh : n/10^m/10 = Nat.ofDigits 10 l.reverse := by
    rw [Nat.div_div_eq_div_mul,← pow_succ,Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide)]
    unfold l
    rw [List.reverse_take,hp,h,show 2*m+1-m=m+1 by omega]
  rw [hh,hi,Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)]

lemma shape (m p q : ℕ) (hp : (Nat.digits 10 p).reverse = Nat.digits 10 p)
    (hq : (Nat.digits 10 q).reverse = Nat.digits 10 q)
    (hlp : (Nat.digits 10 p).length = 2*m+1)
    (hlq : (Nat.digits 10 q).length = 2*m+1)
    (hbig : p+1000 ≤ q) (hclose : q < p+10^m) :
    ∃ t b : ℕ, 2 ≤ t ∧ t+2 ≤ m ∧ b%10 ≠ 0 ∧ 10^t ≤ b ∧ b < 10^(t+1) ∧
      q = b * 10^(2*m-t) + Nat.ofDigits 10 (Nat.digits 10 b).reverse ∧ q = p+11*10^t := by
  have hm : 0 < m := by
    by_contra! hz
    rw [show m=0 by omega,pow_zero] at hclose
    omega
  have sp := suffix p m hp hlp
  have sq := suffix q m hq hlq
  have dp := Nat.mod_add_div p (10^m)
  have dq := Nat.mod_add_div q (10^m)
  have lp := Nat.mod_lt p (by positivity : 0 < 10^m)
  have lq := Nat.mod_lt q (by positivity : 0 < 10^m)
  have hd : q / 10^m = p / 10^m + 1 := by
    have ha : p/10^m ≤ q/10^m := Nat.div_le_div_right (by omega)
    have hh : q/10^m ≤ p/10^m+1 := by
      have : q/10^m ≤ (p+10^m)/10^m := Nat.div_le_div_right hclose.le
      rwa [Nat.add_div_right _ (by positivity)] at this
    by_contra hn
    have he : q/10^m = p/10^m := by omega
    rw [he,← sp] at sq
    rw [he,sq] at dq
    omega
  let x := p/10^m/10
  have hx : q/10^m/10 = x+1 := by
    by_contra hh
    unfold x at *
    have he : q/10^m/10 = p/10^m/10 := by omega
    rw [he,← sp] at sq
    rw [hd,mul_add,mul_one,sq] at dq
    omega
  have hqdiv : q/10^m = 10*(x+1) := by unfold x at *; omega
  have lo : 10^(m-1) ≤ x+1 := by
    rw [← hx,Nat.div_div_eq_div_mul,← pow_succ,Nat.le_div_iff_mul_le (by positivity),
      ← pow_add,show m-1+(m+1)=2*m by omega]
    apply (Nat.lt_digits_length_iff (by decide : 1 < 10) q).mp
    omega
  have hi : x+1 < 10^m := by
    rw [← hx,Nat.div_div_eq_div_mul,← pow_succ,Nat.div_lt_iff_lt_mul (by positivity),
      ← pow_add,show m+(m+1)=2*m+1 by omega,← hlq]
    exact Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨t,b,ht,hnz,he,hb,hgap⟩ := carry m x hi
  have hlo : 10^t ≤ b := by
    apply le_of_mul_le_mul_right _ (show 0 < 10^(m-1-t) by positivity)
    rw [← he,← pow_add,show t+(m-1-t)=m-1 by omega]
    exact lo
  have hhi : b < 10^(t+1) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (10:ℕ)^(m-1-t) by positivity)
    rw [← he,← pow_add,show t+1+(m-1-t)=m by omega]
    exact hi
  have hg : q = p+11*10^t := by
    change p%10^m = rev m x at sp
    rw [hx] at sq
    rw [hd,mul_add,mul_one] at dq
    omega
  have ht2 : 2 ≤ t := by
    by_contra! hlow
    interval_cases t <;> norm_num at hg <;> omega
  have hsep : t+2 ≤ m := by
    by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (show m ≤ t+1 by omega)
    rw [pow_succ] at this
    omega
  refine ⟨t,b,ht2,hsep,hnz,hlo,hhi,?_,hg⟩
  have len : (Nat.digits 10 b).length = t+1 := by
    have h1 := (Nat.lt_digits_length_iff (by decide : 1 < 10) b).mpr hlo
    have h2 := (Nat.digits_length_le_iff (by decide : 1 < 10) b).mpr hhi
    omega
  have hrev := reflect (Nat.digits 10 b) (fun _ h => Nat.digits_lt_base (by decide) h)
  rw [len,Nat.ofDigits_digits] at hrev
  rw [← dq,sq,hx,hb,hrev,hqdiv,he,show 2*m-t=(m-1-t)+(m+1) by omega,pow_add,pow_succ]
  ring

end OMA.P_A069803_carry

theorem OMA.solution : OMA.R_oeis_a069803_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := OMA.P_A069803_carry.shape

