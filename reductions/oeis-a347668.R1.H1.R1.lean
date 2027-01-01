import OMAReductions.R_oeis_a347668_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 Function

/-!
# Odd records and first visits to a dyadic progression

A potential odd record must enter the progression 5 mod 6 times
2^e from an odd input. Until the first visit it cannot drop below
its starting point. The next explicit even seed bounds the search
interval. H1 asks for a competing path with one extra factor of two,
without reference to the record sequence or the fuelled run statistic.
-/

namespace OMA.R_oeis_a347668_R1_H1_R1

def H1 : Prop :=
  ∀ (e m t u : ℕ), 17 ≤ e → Odd e → 1 < m → Odd m →
    m%32 ∈ ({7,15,27,31} : Set ℕ) → m%3 ≠ 2 → 3*m+1 < 2^(e+1) →
    5 ≤ u → u%6 = 5 → (∃ j, collatz^[j] u = 1) →
    collatz^[t] m = 2^e*u →
    (∀ i < t, m ≤ collatz^[i] m ∧ ¬ 2^e ∣ collatz^[i] m) →
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ m ∧ (∃ j, collatz^[j] y = 1) ∧ ∃ i, 2^(e+1) ∣ collatz^[i] y

/-- Six forbidden heights force the eleventh record to be at least sixteen. -/
def H2 : Prop :=
  ∀ m : ℕ, IsRecord m → L m ∉ ({2,3,7,9,11,13} : Set ℤ)

/-- The record statistic above the terminal cycle measures dyadic visits. -/
def H3 : Prop :=
  ∀ m e : ℕ, 1 ≤ m → 3 ≤ e → (∃ j, collatz^[j] m = 1) →
    ((e:ℤ) ≤ L m ↔ ∃ i, 2^e ∣ collatz^[i] m)

theorem finite_of_high {x e : ℕ} (h : (e:ℤ) ≤ L x) : ∃ j, collatz^[j] x = 1 := by
  classical
  by_contra no
  rw [L,dif_neg no] at h
  omega

theorem positive_next {x : ℕ} (pos : 1 ≤ x) : 1 ≤ collatz x := by
  unfold collatz
  split <;> omega

theorem next_iff (x e : ℕ) (pos : 1 ≤ x) (large : 2 ≤ e) (fin : ∃ j, collatz^[j] x = 1)
    (one : x = 1 → 3 ≤ e) :
    ((e:ℤ) ≤ L x ↔ 2^e ∣ x ∨ (e:ℤ) ≤ L (collatz x)) := by
  have h4 : 4 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0 < 2) large
  by_cases ex : x = 1
  · subst x
    have s := one rfl
    have h := power_height 0
    have j := power_height 2
    change L 1 = 0 at h
    change L 4 = 2 at j
    have nd : ¬ 2^e ∣ 1 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 1) d; omega
    rw [h,show collatz 1 = 4 by rfl,j]
    omega
  obtain ⟨k,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show x ≠ 0 by omega)
  have odd := Nat.odd_iff.mp hu
  have t := term_iter fin k
  rw [scale_iter] at t
  have iffPow : 2^e ∣ 2^k*u ↔ e ≤ k := by
    constructor
    · intro dv
      by_contra! lt
      have h := (Nat.pow_dvd_pow 2 (show k+1 ≤ e by omega)).trans dv
      rw [pow_succ] at h
      have := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h
      omega
    · intro le
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ le) _
  rw [iffPow]
  cases k with
  | zero =>
    simp only [pow_zero,one_mul] at *
    have tn := term_next fin
    rw [collatz,if_neg (by omega)] at tn ⊢
    rw [odd_height (by omega : 1 < u) odd tn]
    omega
  | succ k =>
    have step : collatz (2^(k+1)*u) = 2^k*u := by
      rw [pow_succ',mul_assoc,collatz,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [step,dyadic_height odd t,dyadic_height odd t]
    omega

theorem start_height (skip : H2) (n : ℕ) (hn : 11 ≤ n) : 16 ≤ L (a n) := by
  classical
  let b := fun k => L (Nat.nth IsRecord k)
  have r (k : ℕ) : IsRecord (Nat.nth IsRecord k) :=
    Nat.nth_mem_of_infinite infinite_records k
  have inc : StrictMono b := fun i j lt =>
    (r j).2 _ (r i).1 (Nat.nth_strictMono infinite_records lt)
  have miss (i : ℕ) : b i ≠ 2 ∧ b i ≠ 3 ∧ b i ≠ 7 ∧ b i ≠ 9 ∧ b i ≠ 11 ∧ b i ≠ 13 := by
    simpa [b] using skip _ (r i)
  have b0 : 0 ≤ b 0 := by
    have := power_height 0
    change L 1 = 0 at this
    unfold b
    rcases (r 0).1.eq_or_lt with eq|lt
    · rw [← eq,this]
    · exact this ▸ ((r 0).2 1 le_rfl lt).le
  have b2 : 4 ≤ b 2 := by have := miss 2;have := inc (show 0 < 1 by decide);have := inc (show 1 < 2 by decide);omega
  have b5 : 8 ≤ b 5 := by
    have := miss 5
    have := inc (show 2 < 3 by decide)
    have := inc (show 3 < 4 by decide)
    have := inc (show 4 < 5 by decide)
    omega
  have b6 : 10 ≤ b 6 := by have := miss 6;have := inc (show 5 < 6 by decide);omega
  have b7 : 12 ≤ b 7 := by have := miss 7;have := inc (show 6 < 7 by decide);omega
  have b8 : 14 ≤ b 8 := by have := miss 8;have := inc (show 7 < 8 by decide);omega
  exact le_trans (b := b 10) (by
    have := inc (show 8 < 9 by decide)
    have := inc (show 9 < 10 by decide)
    omega) (inc.monotone (show 10 ≤ n-1 by omega))

theorem enters {e m : ℕ} (oe : Odd e) (he : 17 ≤ e) (mo : Odd m)
    (recM : IsRecord m) (height : L m = (e:ℤ)) (visit : H3) :
    ∃ t u : ℕ, 5 ≤ u ∧ u%6 = 5 ∧ (∃ j, collatz^[j] u = 1) ∧
      collatz^[t] m = 2^e*u ∧
      ∀ i < t, m ≤ collatz^[i] m ∧ ¬ 2^e ∣ collatz^[i] m := by
  classical
  have fin := finite_of_high height.ge
  have hit : ∃ i, 2^e ∣ collatz^[i] m :=
    (visit _ _ recM.1 (by omega) fin).mp height.ge
  let t := Nat.find hit
  obtain ⟨u,eq⟩ := (show 2^e ∣ collatz^[t] m from Nat.find_spec hit)
  have earlier (i : ℕ) (hi : i < t) : ¬ 2^e ∣ collatz^[i] m := Nat.find_min hit hi
  have oddU : u%2 = 1 := by
    by_contra! ev
    have dv : 2^(e+1) ∣ collatz^[t] m := by
      rw [eq,pow_succ]
      exact mul_dvd_mul_left _ (show 2 ∣ u by omega)
    have h := (visit _ (e+1) recM.1 (by omega) fin).mpr ⟨t,dv⟩
    omega
  have nt : 0 < t := by
    by_contra! bad
    rw [show t = 0 by omega,iterate_zero_apply] at eq
    have hm : 2 ∣ m := (Nat.pow_dvd_pow 2 (show 1 ≤ e by omega)).trans
      (show 2^e ∣ m from ⟨u,eq⟩)
    have := Nat.odd_iff.mp mo
    omega
  have pm : 2^e % 3 = 2 := by
    obtain ⟨k,hk⟩ := oe
    rw [hk,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have ru : u%3 = 2 := by
    let y := collatz^[t-1] m
    have step : collatz y = 2^e*u := by
      unfold y
      rw [← iterate_succ_apply' collatz (t-1) m, show (t-1).succ = t by omega]
      exact eq
    unfold collatz at step
    split at step
    · have hy : y = 2*(2^e*u) := by omega
      exact (earlier (t-1) (by omega) (show 2^e ∣ y by rw [hy,mul_left_comm];exact dvd_mul_right _ _)).elim
    · have mod3 := congrArg (fun z : ℕ => z%3) step
      change (3*y+1)%3 = (2^e*u)%3 at mod3
      rw [Nat.mul_mod (2^e),pm] at mod3
      omega
  have finish := term_iter (term_iter fin t) e
  rw [eq,scale_iter] at finish
  refine ⟨t,u,by omega,by omega,finish,eq,?_⟩
  intro i hi
  refine ⟨?_,earlier i hi⟩
  have pos (k : ℕ) : 1 ≤ collatz^[k] m := by
    induction k with
    | zero => exact recM.1
    | succ j ih => rw [iterate_succ_apply']; exact positive_next ih
  have dv : 2^e ∣ collatz^[t-i] (collatz^[i] m) := by
    rw [← iterate_add_apply,Nat.sub_add_cancel hi.le,eq]
    exact dvd_mul_right _ _
  have bound := (visit _ e (pos i) (by omega) (term_iter fin i)).mpr ⟨t-i,dv⟩
  by_contra! low
  have := recM.2 _ (pos i) low
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a347668_R1.H1 := by
  classical
  intro dominate skip visit n hn residues mod3
  let m := a n
  have recM : IsRecord m := Nat.nth_mem_of_infinite infinite_records _
  have high : 16 ≤ L m := start_height skip n hn
  let e := (L m).toNat
  have eq : L m = (e:ℤ) := by unfold e;omega
  change Even (L m)
  rcases Nat.even_or_odd e with even | odd
  · rw [eq,Int.even_coe_nat]
    exact even
  have h17 : 17 ≤ e := by have := Nat.odd_iff.mp odd;omega
  have gt : 1 < m := by
    have h : n-1 ≤ m := (Nat.nth_strictMono infinite_records).id_le _
    omega
  have mo : Odd m := by
    change m%32 ∈ ({7,15,27,31} : Set ℕ) at residues
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at residues
    rw [Nat.odd_iff]
    omega
  have small : 3*m+1 < 2^(e+1) := by
    obtain ⟨pos,_,seed,lev⟩ := exact_even (e+1)
      (by obtain ⟨k,hk⟩ := odd;exact ⟨k+1,by omega⟩) (by omega)
    let s := (2^(e+1)-1)/3
    change 3*s+1 = 2^(e+1) at seed
    change L s = _ at lev
    have lt : m < s := by
      by_contra! le
      rcases le.eq_or_lt with he | he
      · rw [he] at lev
        omega
      · have := recM.2 s (by change 1 < s at pos;omega) he
        omega
    omega
  obtain ⟨t,u,hu,ru,fin,path,before⟩ := enters odd h17 mo recM eq visit
  obtain ⟨y,py,le,doneY,hit⟩ :=
    dominate e m t u h17 odd gt mo residues mod3 small hu ru fin path before
  have h := (visit y (e+1) py (by omega) doneY).mpr hit
  rcases le.eq_or_lt with same|lower
  · rw [same] at h
    omega
  · have := recM.2 y py lower
    omega

end OMA.R_oeis_a347668_R1_H1_R1
