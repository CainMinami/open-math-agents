import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A001157. Valuations at two and three by lifting the exponent. -/

open Finset
namespace SigBridgeB3

def term (t : ℕ → ℕ) (p : ℕ) : ℚ := 1 - 1/(p:ℚ)^(2*t p)

lemma pos {t : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (ht : 2 ≤ t p) : 0 < term t p := by
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have e := one_lt_pow₀ h (by omega : 2*t p ≠ 0)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℚ)^(2*t p))).mpr (by simpa using e))

lemma evalAt (r : ℕ) [Fact r.Prime] {t : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (ht : 2 ≤ t p) :
    padicValRat r (term t p) = (padicValNat r (p^(2*t p)-1) : ℤ) -
      (padicValNat r (p^(2*t p)) : ℤ) := by
  have h := Nat.one_lt_pow (by omega : 2*t p ≠ 0) hp.one_lt
  have hd : (↑(p^(2*t p)) : ℚ) ≠ 0 := by exact_mod_cast (show p^(2*t p) ≠ 0 by omega)
  have hn : (↑(p^(2*t p)-1) : ℚ) ≠ 0 := by exact_mod_cast (show p^(2*t p)-1 ≠ 0 by omega)
  have rep : term t p = (↑(p^(2*t p)-1) : ℚ) / ↑(p^(2*t p)) := by
    rw [Nat.cast_sub h.le,Nat.cast_one,sub_div,div_self hd,Nat.cast_pow]
    rfl
  rw [rep,padicValRat.div hn hd,padicValRat.of_nat,padicValRat.of_nat]

lemma atSelf {r : ℕ} [hr : Fact r.Prime] {t : ℕ → ℕ} (ht : 2 ≤ t r) :
    padicValRat r (term t r) = -2*(t r:ℤ) := by
  have ne : ¬r ∣ r^(2*t r)-1 := by
    have gt := Nat.one_lt_pow (by omega : 2*t r ≠ 0) hr.out.one_lt
    have := dvd_pow (dvd_refl r) (by omega : 2*t r ≠ 0)
    intro bad
    have od := Nat.dvd_sub this bad
    rw [Nat.sub_sub_self gt.le] at od
    exact hr.out.not_dvd_one od
  rw [evalAt r hr.out ht,padicValNat.eq_zero_of_not_dvd ne,padicValNat.pow,
    padicValNat.self hr.out.one_lt]
  push_cast
  ring

lemma atOdd {t : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hn : p ≠ 2) (ht : 2 ≤ t p) :
    padicValRat 2 (term t p) =
      (padicValNat 2 (p+1) : ℤ) + padicValNat 2 (p-1) + padicValNat 2 (t p) := by
  have odd : ¬2 ∣ p := by have := hp.mod_two_eq_one_iff_ne_two.mpr hn; omega
  have h := padicValNat.pow_two_sub_one hp.one_lt odd
    (by omega : 2*t p ≠ 0) (even_two_mul _)
  rw [padicValNat.mul (by decide : 2 ≠ 0) (by omega : t p ≠ 0),
    padicValNat.self (by decide : 1 < 2)] at h
  rw [evalAt 2 hp ht,padicValNat.pow,padicValNat.eq_zero_of_not_dvd odd]
  omega

lemma atOther {t : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hn : p ≠ 3) (ht : 2 ≤ t p) :
    padicValRat 3 (term t p) =
      (padicValNat 3 (p^2-1) : ℤ) + padicValNat 3 (t p) := by
  have nd : ¬3 ∣ p := fun h => hn (((Nat.dvd_prime hp).mp h).resolve_left (by decide)).symm
  have hl := Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt
  have hd : 3 ∣ p^2-1 := by
    have h : p^2 % 3 = 1 := by
      rw [sq,Nat.mul_mod]
      rcases (show p%3=1 ∨ p%3=2 by omega) with e|e <;> rw [e]
    omega
  have hn2 : ¬3 ∣ p^2 := fun e => nd (Nat.prime_three.dvd_of_dvd_pow e)
  have h := padicValNat.pow_sub_pow (by decide : Odd 3) hl hd hn2 (by omega : t p ≠ 0)
  rw [one_pow,← pow_mul] at h
  rw [evalAt 3 hp ht,padicValNat.pow,padicValNat.eq_zero_of_not_dvd nd,h]
  omega

lemma valProd (r : ℕ) [Fact r.Prime] (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (t : ℕ → ℕ)
    (ht : ∀ p ∈ s, 2 ≤ t p) :
    padicValRat r (∏ p ∈ s, term t p) = ∑ p ∈ s, padicValRat r (term t p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs (q) (hq : q ∈ s) := h q (mem_insert_of_mem hq)
    have ht' (q) (hq : q ∈ s) := ht q (mem_insert_of_mem hq)
    have ne := (pos (h p (mem_insert_self _ _)) (ht p (mem_insert_self _ _))).ne'
    have ne' := (Finset.prod_pos (fun q hq => pos (hs q hq) (ht' q hq))).ne'
    rw [prod_insert hp,sum_insert hp,padicValRat.mul ne ne',ih hs ht']

lemma balance (s : Finset ℕ) (h2 : 2 ∈ s) (hs : ∀ p ∈ s, p.Prime)
    (u v : ℕ → ℕ) (hu : ∀ p ∈ s, 2 ≤ u p) (hv : ∀ p ∈ s, 2 ≤ v p)
    (e : (∏ p ∈ s, term u p) = ∏ p ∈ s, term v p) :
    2*u 2 + (∑ p ∈ s.erase 2, padicValNat 2 (v p)) =
      2*v 2 + (∑ p ∈ s.erase 2, padicValNat 2 (u p)) := by
  have h := congrArg (padicValRat 2) e
  rw [valProd 2 s hs u hu,valProd 2 s hs v hv,← add_sum_erase _ _ h2,← add_sum_erase _ (fun p => padicValRat 2 (term v p)) h2,
    atSelf (hu 2 h2),atSelf (hv 2 h2)] at h
  have odd (t : ℕ → ℕ) (ht : ∀ p ∈ s, 2 ≤ t p) :
      (∑ p ∈ s.erase 2, padicValRat 2 (term t p)) =
        (∑ p ∈ s.erase 2, ((padicValNat 2 (p+1) : ℤ) + padicValNat 2 (p-1))) +
        ↑(∑ p ∈ s.erase 2, padicValNat 2 (t p)) := by
    rw [Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    exact atOdd (hs p mem) ne (ht p mem)
  rw [odd u hu,odd v hv] at h
  omega

lemma balance3 (s : Finset ℕ) (h2 : 3 ∈ s) (hs : ∀ p ∈ s, p.Prime)
    (u v : ℕ → ℕ) (hu : ∀ p ∈ s, 2 ≤ u p) (hv : ∀ p ∈ s, 2 ≤ v p)
    (e : (∏ p ∈ s, term u p) = ∏ p ∈ s, term v p) :
    2*u 3 + (∑ p ∈ s.erase 3, padicValNat 3 (v p)) =
      2*v 3 + (∑ p ∈ s.erase 3, padicValNat 3 (u p)) := by
  have h := congrArg (padicValRat 3) e
  rw [valProd 3 s hs u hu,valProd 3 s hs v hv,← add_sum_erase _ _ h2,← add_sum_erase _ (fun p => padicValRat 3 (term v p)) h2,
    atSelf (hu 3 h2),atSelf (hv 3 h2)] at h
  have odd (t : ℕ → ℕ) (ht : ∀ p ∈ s, 2 ≤ t p) :
      (∑ p ∈ s.erase 3, padicValRat 3 (term t p)) =
        (∑ p ∈ s.erase 3, (padicValNat 3 (p^2-1) : ℤ)) +
        ↑(∑ p ∈ s.erase 3, padicValNat 3 (t p)) := by
    rw [Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    exact atOther (hs p mem) ne (ht p mem)
  rw [odd u hu,odd v hv] at h
  omega

theorem verified : OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro s m hs u v hu hv e
  exact ⟨balance s m hs u v hu hv e,fun m3 => balance3 s m3 hs u v hu hv e⟩

end SigBridgeB3

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := SigBridgeB3.verified
