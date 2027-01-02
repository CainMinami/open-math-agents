import OMAReductions.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A001157. A bound for the first compensating prime using a telescoping series. -/

open Finset
namespace SigBridgeB2

def term (t : ℕ → ℕ) (p : ℕ) : ℚ := 1 - 1/(p:ℚ)^(2*t p)

lemma pos {t : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (ht : 2 ≤ t p) : 0 < term t p := by
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have e := one_lt_pow₀ h (by omega : 2*t p ≠ 0)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℚ)^(2*t p))).mpr (by simpa using e))

def wt (p : ℕ) : ℚ := 1 / ((p:ℚ)^2-1)

lemma weight_bound (s : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hp : ∀ p ∈ s, n ≤ p ∧ p % 2 = 1) :
    (∑ p ∈ s, wt p) < 1/(2*((n:ℚ)-1)) := by
  induction s using Finset.induction_on_min generalizing n with
  | empty =>
    have : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    rw [sum_empty]
    exact one_div_pos.mpr (by linarith)
  | insert p s lt ih =>
    obtain ⟨lo,po⟩ := hp p (mem_insert_self _ _)
    have ne : p ∉ s := fun h => lt_irrefl _ (lt p h)
    have ihp := ih (p+2) (by omega) (by
      intro q hq
      have := lt q hq
      have := (hp q (mem_insert_of_mem hq)).2
      omega)
    have p2 : (1:ℚ) < p := by exact_mod_cast (show 1 < p by omega)
    have n2 : (1:ℚ) < n := by exact_mod_cast (show 1 < n by omega)
    have pn : (n:ℚ) ≤ p := by exact_mod_cast lo
    have step : wt p + 1/(2*((↑(p+2:ℕ):ℚ)-1)) = 1/(2*((p:ℚ)-1)) := by
      unfold wt
      push_cast
      have a : 0 < (p:ℚ)^2-1 := by nlinarith
      have b : 0 < (p:ℚ)+2-1 := by linarith
      have c : 0 < (p:ℚ)-1 := by linarith
      field_simp
      ring
    rw [sum_insert ne]
    apply lt_of_lt_of_le (add_lt_add_right ihp (wt p))
    rw [step]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma defect (s : Finset ℕ) (f w : ℕ → ℚ)
    (hw : ∀ p ∈ s, 0 ≤ w p) (hf : ∀ p ∈ s, 0 < f p)
    (hb : ∀ p ∈ s, 1-w p ≤ f p) :
    1-(∑ p ∈ s, w p) ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := ih (fun i hi => hw i (mem_insert_of_mem hi))
      (fun i hi => hf i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have sp : 0 ≤ ∑ i ∈ s, w i := sum_nonneg (fun i hi => hw i (mem_insert_of_mem hi))
    have fp := hf p (mem_insert_self _ _)
    have wp := hw p (mem_insert_self _ _)
    have bp := hb p (mem_insert_self _ _)
    rw [sum_insert hp,prod_insert hp]
    rcases le_total 1 (f p) with l|l
    · have pr : 0 ≤ ∏ i ∈ s, f i :=
        prod_nonneg (fun i hi => (hf i (mem_insert_of_mem hi)).le)
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h fp.le]

lemma drop {u v : ℕ → ℕ} (hu : 2 ≤ u 2) (lt : v 2 < u 2) :
    term v 2 / term u 2 ≤ 1 - (3 / (2:ℚ)^(2*v 2)) * (1/4) := by
  have bound : 4*(2:ℚ)^(2*v 2) ≤ 2^(2*u 2) := by
    rw [show (4:ℚ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hl := one_div_le_one_div_of_le (by positivity) bound
  have h : 1 / (4*(2:ℚ)^(2*v 2)) = (1/4) * (1/(2:ℚ)^(2*v 2)) := by ring
  rw [h] at hl
  have hn : 0 < 1 / (2:ℚ)^(2*u 2) := by positivity
  have hm : 0 < 1 / (2:ℚ)^(2*v 2) := by positivity
  apply (div_le_iff₀ (pos Nat.prime_two hu)).mpr
  unfold term
  push_cast
  rw [show 3/(2:ℚ)^(2*v 2) = 3*(1/(2:ℚ)^(2*v 2)) by ring]
  linarith only [hl,mul_pos hn hm]

lemma compare {u v : ℕ → ℕ} {p : ℕ} (hp : p.Prime) (hv : 2 ≤ v p)
    (hb : u p < v p → 2^(2*v 2)*(p^2-1) ≤ 3*p^(2*u p)) :
    1 - 3 / (2:ℚ)^(2*v 2) * wt p ≤ term u p / term v p := by
  have hl : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p:ℚ)^2-1 := by nlinarith
  have hw : 0 < wt p := one_div_pos.mpr hpos
  apply (le_div_iff₀ (pos hp hv)).mpr
  by_cases h : u p < v p
  · have e : (2:ℚ)^(2*v 2)*((p:ℚ)^2-1) ≤ 3*(p:ℚ)^(2*u p) := by
      have ge : 1 ≤ p^2 := Nat.one_le_pow 2 p hp.pos
      have := (show (↑(2^(2*v 2)*(p^2-1):ℕ):ℚ) ≤ ↑(3*p^(2*u p):ℕ) by exact_mod_cast hb h)
      push_cast [Nat.cast_sub ge] at this
      exact this
    have ub : 1/(p:ℚ)^(2*u p) ≤ (3 / (2:ℚ)^(2*v 2))*wt p := by
      unfold wt
      rw [div_mul_div_comm]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using e)
    apply le_trans _ (show 1 - 3/(2:ℚ)^(2*v 2)*wt p ≤ term u p from sub_le_sub_left ub _)
    apply mul_le_of_le_one_right
    · have l2 : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
      have lm := one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n:=2*v 2)
      unfold wt
      rw [div_mul_div_comm,sub_nonneg,div_le_iff₀ (by positivity)]
      nlinarith
    · unfold term
      exact sub_le_self _ (by positivity)
  · have le : term v p ≤ term u p := by
      unfold term
      exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ hl.le (by omega))) _
    exact le_trans (mul_le_of_le_one_left (pos hp hv).le
      (sub_le_self _ (by positivity))) le

lemma window (s : Finset ℕ) (h2 : 2 ∈ s) (hs : ∀ p ∈ s, p.Prime)
    (u v : ℕ → ℕ) (hu : ∀ p ∈ s, 2 ≤ u p) (hv : ∀ p ∈ s, 2 ≤ v p)
    (e : (∏ p ∈ s, term u p) = ∏ p ∈ s, term v p) (lt : v 2 < u 2) :
    ∃ p ∈ s.erase 2, u p < v p ∧ 3*p^(2*u p) < 2^(2*v 2)*(p^2-1) := by
  by_contra! h
  let c : ℚ := 3 / (2:ℚ)^(2*v 2)
  have hc : 0 < c := by unfold c; positivity
  have sum : (∑ p ∈ s.erase 2, wt p) < 1/4 := by
    have hpp (p) (hp : p ∈ s.erase 2) : 3 ≤ p ∧ p%2 = 1 := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hp
      have hp2 := (hs p mem).two_le
      exact ⟨by omega,(hs p mem).mod_two_eq_one_iff_ne_two.mpr ne⟩
    convert weight_bound (s.erase 2) 3 (by decide) hpp using 1
    norm_num
  have upper : (∑ p ∈ s.erase 2, c*wt p) < c*(1/4) := by
    rw [← Finset.mul_sum]
    exact mul_lt_mul_of_pos_left sum hc
  have hvpos : 0 < ∏ p ∈ s.erase 2, term v p := by
    apply prod_pos
    intro p hp
    exact pos (hs p (mem_of_mem_erase hp)) (hv p (mem_of_mem_erase hp))
  have he : (∏ p ∈ s.erase 2, term u p / term v p) = term v 2 / term u 2 := by
    rw [Finset.prod_div_distrib,div_eq_div_iff hvpos.ne' (pos Nat.prime_two (hu 2 h2)).ne',
      mul_comm (term v 2),prod_erase_mul _ _ h2,prod_erase_mul _ _ h2]
    exact e
  apply (drop (hu 2 h2) lt).not_gt
  rw [← he]
  apply lt_of_lt_of_le (sub_lt_sub_left upper 1)
  apply defect (s.erase 2) (fun p => term u p / term v p) (fun p => c*wt p)
  · intro p hp
    have := (hs p (mem_of_mem_erase hp)).one_lt
    have h' : 1 < (p:ℚ) := by exact_mod_cast this
    exact mul_nonneg hc.le (one_div_nonneg.mpr (by nlinarith))
  · intro p hp
    have mem := mem_of_mem_erase hp
    exact div_pos (pos (hs p mem) (hu p mem)) (pos (hs p mem) (hv p mem))
  · intro p hp
    have mem := mem_of_mem_erase hp
    exact compare (hs p mem) (hv p mem) (h p hp)

lemma small {p a b : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hb : 2 ≤ b)
    (h : 3*p^(2*b) < 2^(2*a)*(p^2-1)) :
    3 ≤ a ∧ (a = 3 → p = 3 ∧ b = 2) := by
  have ht := hp.two_le
  have hp3 : 3 ≤ p := by omega
  have h4 : p^4 ≤ p^(2*b) := Nat.pow_le_pow_right hp.pos (by omega)
  constructor
  · by_contra! e
    have hi : 2^(2*a) ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*a ≤ 4 by omega)
    have le := Nat.mul_le_mul hi (Nat.sub_le (p^2) 1)
    nlinarith only [h4,h,le,show 9 ≤ p^2 by nlinarith]
  · intro e
    rw [e] at h
    change 3*p^(2*b) < 64*(p^2-1) at h
    have h5 : p < 5 := by
      by_contra! m
      apply h.not_ge
      calc
        64*(p^2-1) ≤ 64*p^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ 3*p^2*p^2 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 3*p^4 := by ring
        _ ≤ _ := Nat.mul_le_mul_left 3 h4
    have po := hp.mod_two_eq_one_iff_ne_two.mpr hne
    have ep : p = 3 := by omega
    refine ⟨ep,?_⟩
    by_contra! nb
    rw [ep] at h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ 2*b by omega)
    norm_num at h hh
    omega

theorem verified : OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro s m hs u v hu hv e lt
  obtain ⟨p,mem,le,bd⟩ := window s m hs u v hu hv e lt
  obtain ⟨ne,hp⟩ := mem_erase.mp mem
  obtain ⟨low,case3⟩ := small (hs p hp) ne (hu p hp) bd
  exact ⟨low,p,mem,le,bd,case3⟩

end SigBridgeB2

theorem OMA.solution : OMA.R_OeisA1157_conjecture_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := SigBridgeB2.verified
