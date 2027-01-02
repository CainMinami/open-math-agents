import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Direct proof of both rank-nine cases using the seven component certificates
from AndrewRegnier’s staged Antigravity/Gemini proofs, combined with Codex. -/
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

structure Slot where
  prime : ℕ
  exponent : ℕ
  fixed : Bool

def Slot.Fits (s : Slot) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.prime = x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

def Slot.upper (s : Slot) : ℚ :=
  if s.fixed then index s.prime s.exponent else limitingIndex s.prime

def Slot.minimum (s : Slot) : ℕ × ℕ := (s.prime, s.exponent)

def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

def tailUpper : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r + 1 => limitingIndex p * tailUpper (p + 2) r

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold limitingIndex
  rw [div_le_div_iff₀ (sub_pos.mpr (hp'.trans_le hpq')) (sub_pos.mpr hp')]
  nlinarith

theorem slot_index_le {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) :
    index x.1 x.2 ≤ s.upper := by
  obtain ⟨hp, hs, _, he⟩ := h
  cases hf : s.fixed
  · simpa [Slot.upper, hf, hs] using (index_le_limitingIndex (e := x.2) hp.one_lt)
  · simp [Slot.upper, hf, hs, he hf]

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (sub_nonneg.mpr hp'.le)

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem slot_prod_upper {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ss.map Slot.upper).prod := by
  induction h with
  | nil => simp
  | cons h₁ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    refine mul_le_mul (slot_index_le h₁) ih ?_ ((index_nonneg _ _).trans (slot_index_le h₁))
    exact coordinate_prod_nonneg _

def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

theorem deficient_iff_divisorSum_lt {xs : Coordinates} (hs : PrimeCoordinates xs) :
    (number xs).Deficient ↔ divisorSum xs < 2 * number xs := by
  rw [divisorSum_eq hs, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient
  omega

theorem slot_fits_split {s : Slot} {x : ℕ × ℕ} (h : s.Fits x) (hf : s.fixed = false) :
    ({s with fixed := true} : Slot).Fits x ∨ ({s with exponent := s.exponent + 1} : Slot).Fits x := by
  obtain ⟨hp, hq, he, _⟩ := h
  by_cases eq : s.exponent = x.2
  · exact Or.inl ⟨hp, hq, he, fun _ => eq⟩
  · exact Or.inr ⟨hp, hq, by dsimp; omega, by simp [hf]⟩

theorem minimum_dvd {ss : List Slot} {xs : Coordinates} (h : List.Forall₂ Slot.Fits ss xs) :
    number (ss.map Slot.minimum) ∣ number xs := by
  induction h with
  | nil => exact dvd_rfl
  | @cons s x ss xs hfit _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum, hfit.2.1]
    exact Nat.mul_dvd_mul (pow_dvd_pow _ hfit.2.2.1) ih

theorem exists_fit_of_mem {s : Slot} {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hm : s ∈ ss) : ∃ x ∈ xs, s.Fits x := by
  induction h with
  | nil => simp at hm
  | @cons t x ts xs hfit ht ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨x, by simp, hfit⟩
    · obtain ⟨y, hy, hsy⟩ := ih hm
      exact ⟨y, List.mem_cons_of_mem _ hy, hsy⟩

theorem minimum_valid {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hxs : PrimeCoordinates xs) :
    PrimeCoordinates (ss.map Slot.minimum) := by
  induction h with
  | nil => simp [PrimeCoordinates]
  | @cons s x ss xs hfit ht ih =>
    obtain ⟨hp, hpw⟩ := hxs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hpw
    obtain ⟨htp, htw⟩ := ih ⟨fun y hy => hp y (List.mem_cons_of_mem _ hy), htail⟩
    constructor
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa only [Slot.minimum, hfit.2.1] using hfit.1, htp⟩
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, htw⟩
      intro y hy
      obtain ⟨t, htmem, rfl⟩ := List.mem_map.mp hy
      obtain ⟨z, hzmem, hzfit⟩ := exists_fit_of_mem ht htmem
      simpa only [Slot.minimum, hfit.2.1, hzfit.2.1] using horder z hzmem

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure Box where
  slots : List Slot
  next : ℕ
  remaining : ℕ

def Box.Matches (b : Box) (xs ys : Coordinates) : Prop :=
  List.Forall₂ Slot.Fits b.slots xs ∧ TailFits b.next ys ∧ ys.length = b.remaining

def Box.Closed (b : Box) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

def Box.minimum (b : Box) : Coordinates := b.slots.map Slot.minimum

def Box.upper (b : Box) : ℚ := (b.slots.map Slot.upper).prod * tailUpper b.next b.remaining

def Slot.upperNum (s : Slot) : ℕ :=
  if s.fixed then powerSum s.prime s.exponent else s.prime

def Slot.upperDen (s : Slot) : ℕ :=
  if s.fixed then s.prime ^ s.exponent else s.prime - 1

def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => p * tailNum (p + 2) r

def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r + 1 => (p - 1) * tailDen (p + 2) r

def Box.upperNum (b : Box) : ℕ := (b.slots.map Slot.upperNum).prod * tailNum b.next b.remaining

def Box.upperDen (b : Box) : ℕ := (b.slots.map Slot.upperDen).prod * tailDen b.next b.remaining

theorem Slot.upper_eq (s : Slot) (hp : 1 < s.prime) :
    s.upper = (s.upperNum : ℚ) / (s.upperDen : ℚ) := by
  cases hs : s.fixed
  · have h : 1 ≤ s.prime := by omega
    simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, limitingIndex, Nat.cast_sub h]
  · simp [Slot.upper, Slot.upperNum, Slot.upperDen, hs, index]

theorem slot_upper_eq {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    (ss.map Slot.upper).prod = ((ss.map Slot.upperNum).prod : ℚ) /
      ((ss.map Slot.upperDen).prod : ℚ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [s.upper_eq (h s (by simp)), ih (fun t ht => h t (by simp [ht])), div_mul_div_comm]

theorem Slot.upperDen_pos (s : Slot) (hp : 1 < s.prime) : 0 < s.upperDen := by
  unfold Slot.upperDen
  split
  · exact pow_pos (by omega) _
  · omega

theorem slot_den_pos {ss : List Slot} (h : ∀ s ∈ ss, 1 < s.prime) :
    0 < (ss.map Slot.upperDen).prod := by
  induction ss with
  | nil => decide
  | cons s ss ih =>
    exact Nat.mul_pos (s.upperDen_pos (h s (by simp))) (ih (fun t ht => h t (by simp [ht])))

theorem primeCoordinates_left {xs ys : Coordinates} (h : PrimeCoordinates (xs ++ ys)) :
    PrimeCoordinates xs :=
  ⟨fun x hx => h.1 x (List.mem_append_left _ hx), (List.pairwise_append.mp h.2).1⟩

theorem close_at_nondeficient_minimum {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hpoint : ¬ (number b.minimum).Abundant ∨ (number b.minimum).Pseudoperfect ∨
      ∃ d ∈ (number b.minimum).properDivisors, ¬ d.Deficient) :
    b.Closed := by
  intro xs ys ⟨hfit, _, _⟩ hvalid hw hprimitive
  have hdvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit) _
  have hmin : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  have hnd : ¬ (number b.minimum).Deficient :=
    fun h => (deficient_iff_divisorSum_lt hmin).mp h |>.not_ge hnondef
  obtain hlt | heq := lt_or_eq_of_le (Nat.le_of_dvd hw.1.pos hdvd)
  · exact hnd (hprimitive _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))
  · rw [heq] at hpoint
    rcases hpoint with h | h | ⟨d, hd, h⟩
    · exact h hw.1
    · exact hw.2 h
    · exact h (hprimitive d hd)

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

theorem pseudoperfect_of_excess_list {n : ℕ} {ds : List ℕ}
    (hn : 0 < n) (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ∑ d ∈ n.divisors, d = 2 * n + ds.sum) : n.Pseudoperfect := by
  have hds : ∑ d ∈ ds.toFinset, d = ds.sum := by
    clear hsum hdivs
    induction ds with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd, hnd⟩ := List.nodup_cons.mp hnodup
      have hd' : d ∉ ds.toFinset := by simpa using hd
      rw [List.toFinset_cons, sum_insert hd', List.sum_cons, ih hnd]
  have hsub : ds.toFinset ⊆ n.properDivisors := by
    intro d hd
    exact Nat.mem_properDivisors.mpr (hdivs d (List.mem_toFinset.mp hd))
  refine ⟨hn, n.properDivisors \ ds.toFinset, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun d : ℕ => d) hsub
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

theorem close_minimum_eq_two {b : Box}
    (h : divisorSum b.minimum = 2 * number b.minimum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hp : ¬ (number b.minimum).Abundant := by
    rw [Nat.abundant_iff_sum_divisors, ← divisorSum_eq hv, h]
    exact lt_irrefl _
  exact close_at_nondeficient_minimum h.ge (Or.inl hp) xs ys hmatch hvalid hw hproper

theorem close_minimum_witness {b : Box} {ds : List ℕ}
    (hnodup : ds.Nodup) (hdivs : ∀ d ∈ ds, d ∣ number b.minimum ∧ d < number b.minimum)
    (hsum : divisorSum b.minimum = 2 * number b.minimum + ds.sum) : b.Closed := by
  intro xs ys hmatch hvalid hw hproper
  have hv : PrimeCoordinates b.minimum := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hnondef : 2 * number b.minimum ≤ divisorSum b.minimum := by omega
  have h : (number b.minimum).Pseudoperfect := pseudoperfect_of_excess_list
    (number_pos hv.1) hnodup hdivs (divisorSum_eq hv ▸ hsum)
  exact close_at_nondeficient_minimum hnondef (Or.inr (Or.inl h)) xs ys hmatch hvalid hw hproper

theorem close_minimum_has_nondeficient_divisor {b : Box} {d : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hdvd : d ∣ number b.minimum) (hdlt : d < number b.minimum) (hd : ¬ d.Deficient) :
    b.Closed :=
  close_at_nondeficient_minimum hnondef (Or.inr (Or.inr
    ⟨d, Nat.mem_properDivisors.mpr ⟨hdvd, hdlt⟩, hd⟩))

theorem forall₂_slot_split {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (h : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) (hf : s.fixed = false) :
    List.Forall₂ Slot.Fits (ss.set i {s with fixed := true}) xs ∨
    List.Forall₂ Slot.Fits (ss.set i {s with exponent := s.exponent + 1}) xs := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hfit _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      rcases slot_fits_split hfit hf with h | h
      · exact Or.inl (.cons h (by assumption))
      · exact Or.inr (.cons h (by assumption))
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi
      rcases ih hi with h | h
      · exact Or.inl (.cons hfit h)
      · exact Or.inr (.cons hfit h)

theorem number_gt_one_of_tail {p : ℕ} {ys : Coordinates} (h : TailFits p ys)
    (hne : ys ≠ []) : 1 < number ys := by
  induction ys generalizing p with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, hq, hprime, _, he, ht⟩ := h
    have hpow : 1 < q ^ e := one_lt_pow₀ (by omega) he.ne'
    rw [number_cons]
    change 1 < q ^ e * number ys
    by_cases hnil : ys = []
    · simpa [hnil, number] using hpow
    · exact hpow.trans_le (Nat.le_mul_of_pos_right _ (ih ht hnil).pos)

theorem close_minimum_with_tail {b : Box} (hr : 0 < b.remaining)
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum) : b.Closed := by
  intro xs ys ⟨hfit, htail, hylen⟩ hvalid hw hprimitive
  have hne : ys ≠ [] := by
    rintro rfl
    simp at hylen
    omega
  have hlarge := number_gt_one_of_tail htail hne
  have hxs : 0 < number xs := number_pos (primeCoordinates_left hvalid).1
  have hdvd := minimum_dvd hfit
  have hlt : number b.minimum < number (xs ++ ys) := by
    rw [number_append]
    exact (Nat.le_of_dvd hxs hdvd).trans_lt (by
      simpa using (Nat.mul_lt_mul_of_pos_left hlarge hxs))
  have hmem : number b.minimum ∈ (number (xs ++ ys)).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨by
      rw [number_append]
      exact dvd_mul_of_dvd_left hdvd _, hlt⟩
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit (primeCoordinates_left hvalid)
  exact (deficient_iff_divisorSum_lt hv).mp (hprimitive _ hmem) |>.not_ge hnondef

def decrement : Coordinates → ℕ → Coordinates
  | [], _ => []
  | (p, e) :: xs, 0 => (p, e - 1) :: xs
  | x :: xs, i + 1 => x :: decrement xs i

theorem decrement_primes (xs : Coordinates) (i : ℕ) :
    (decrement xs i).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i => simp [decrement, ih i]

theorem decrement_coordinates {xs : Coordinates} (h : PrimeCoordinates xs) (i : ℕ) :
    PrimeCoordinates (decrement xs i) := by
  have hprime (ls : Coordinates) :
      (∀ x ∈ ls, Nat.Prime x.1) ↔ ∀ p ∈ ls.map Prod.fst, Nat.Prime p := by simp
  have hordered (ls : Coordinates) :
      ls.Pairwise (fun x y => x.1 < y.1) ↔ (ls.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.symm
  rw [PrimeCoordinates, hprime, hordered, decrement_primes]
  exact ⟨(hprime xs).mp h.1, (hordered xs).mp h.2⟩

theorem decrement_dvd (xs : Coordinates) (i : ℕ) :
    number (decrement xs i) ∣ number xs := by
  induction xs generalizing i with
  | nil => simp [decrement]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero =>
      simp only [decrement, number_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p (Nat.sub_le e 1)) dvd_rfl
    | succ i =>
      exact Nat.mul_dvd_mul dvd_rfl (ih i)

theorem close_minimum_decrement {b : Box} {i : ℕ}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (hlt : number (decrement b.minimum i) < number b.minimum)
    (hdec : 2 * number (decrement b.minimum i) ≤ divisorSum (decrement b.minimum i)) :
    b.Closed := by
  intro xs ys hfit hvalid hw hprim
  have hv : PrimeCoordinates b.minimum := minimum_valid hfit.1 (primeCoordinates_left hvalid)
  have hd : ¬ (number (decrement b.minimum i)).Deficient :=
    fun h => (deficient_iff_divisorSum_lt (decrement_coordinates hv i)).mp h |>.not_ge hdec
  exact close_minimum_has_nondeficient_divisor hnondef (decrement_dvd b.minimum i)
    hlt hd xs ys hfit hvalid hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def witnessOk (n s : ℕ) (ds : List ℕ) : Bool :=
  ds.all (fun d => decide (d ∣ n ∧ d < n)) && tightlySorted ds && decide (s = 2 * n + ds.sum)

theorem witnessOk_closes {b : Box} {ds : List ℕ}
    (h : witnessOk (number b.minimum) (divisorSum b.minimum) ds = true) :
    b.Closed := by
  simp only [witnessOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact close_minimum_witness (tightlySorted_nodup h.1.2) (by simpa using h.1.1) h.2

def decrementOk (fs : Coordinates) (i : ℕ) : Bool :=
  let ds := decrement fs i
  decide (number ds < number fs ∧ 2 * number ds ≤ divisorSum ds)

def minimumOk (witness : ℕ → List ℕ) (b : Box) : Bool :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  decide (0 < b.remaining) || decide (s = 2 * n) ||
    (List.range b.slots.length).any (decrementOk b.minimum) || witnessOk n s (witness n)

theorem minimumOk_closes {witness : ℕ → List ℕ} {b : Box}
    (hnondef : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : minimumOk witness b = true) : b.Closed := by
  simp only [minimumOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact close_minimum_with_tail h hnondef
  · exact close_minimum_eq_two h
  · obtain ⟨i, _, hi⟩ := h
    simp only [decrementOk, decide_eq_true_eq] at hi
    exact close_minimum_decrement hnondef hi.1 hi.2
  · exact witnessOk_closes h

def slotEqual (a b : Slot) : Bool :=
  (a.prime == b.prime) && (a.exponent == b.exponent) && (a.fixed == b.fixed)

theorem slotEqual_iff_eq (a b : Slot) : slotEqual a b = true ↔ a = b := by
  cases a; cases b; simp [slotEqual, Slot.mk.injEq, and_assoc]

def slotsEqual : List Slot → List Slot → Bool
  | [], [] => true
  | a :: as, b :: bs => slotEqual a b && slotsEqual as bs
  | _, _ => false

theorem slotsEqual_iff_eq (as bs : List Slot) : slotsEqual as bs = true ↔ as = bs := by
  induction as generalizing bs <;> cases bs <;>
    simp [slotsEqual, slotEqual_iff_eq, *]

def boxEqual (a b : Box) : Bool :=
  (a.next == b.next) && (a.remaining == b.remaining) && slotsEqual a.slots b.slots

theorem boxEqual_iff_eq (a b : Box) : boxEqual a b = true ↔ a = b := by
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc, and_comm, and_left_comm]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def Box.ClosedBelow (b : Box) (B : ℕ) : Prop :=
  ∀ xs ys, b.Matches xs ys → PrimeCoordinates (xs ++ ys) →
    number (xs ++ ys) < B → (number (xs ++ ys)).Weird →
    (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) → False

theorem closedBelow_of_closed {b : Box} (h : b.Closed) (B : ℕ) : b.ClosedBelow B :=
  fun xs ys hm hv _ hw hp => h xs ys hm hv hw hp

theorem closeBelow_split_slot {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false)
    (h₁ : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (h₂ : ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys ⟨hf₂, ht, hr⟩ hp hlt hw hprim
  rcases forall₂_slot_split hf₂ hi hf with h | h
  · exact h₁ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim
  · exact h₂ xs ys ⟨h, ht, hr⟩ hp hlt hw hprim

theorem closeBelow_split_next {ss : List Slot} {B p r : ℕ} (hodd : Odd p)
    (hskip : (⟨ss, p + 2, r + 1⟩ : Box).ClosedBelow B)
    (htake : p.Prime → (⟨ss ++ [⟨p, 1, false⟩], p + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hlt hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    change p ≤ q at hpq
    by_cases heq : q = p
    · subst q
      have hfit : Slot.Fits ⟨p, 1, false⟩ (p, e) := ⟨hq, rfl, he, by simp⟩
      have eq : xs ++ (p, e) :: ys = (xs ++ [(p, e)]) ++ ys := by simp [List.append_assoc]
      rw [eq] at hcoord hlt hw hprim
      exact htake hq (xs ++ [(p, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hlt hw hprim
    · have hqmin : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hqodd
        omega
      exact hskip xs ((q, e) :: ys) ⟨hx, ⟨hqmin, hqlo, hq, hqodd, he, ht⟩, hlen⟩
        hcoord hlt hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def RankFloor : List ℕ → Coordinates → Prop
  | [], _ => True
  | _ :: _, [] => True
  | p :: ps, x :: xs => p ≤ x.1 ∧ RankFloor ps xs

theorem tailFits_weaken {p q : ℕ} {xs : Coordinates} (hp : p ≤ q) (h : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨r, e⟩ := x
    obtain ⟨hlo, hpos, hprime, hodd, he, ht⟩ := h
    exact ⟨hp.trans hlo, hpos, hprime, hodd, he, ht⟩

theorem number_ge_floor_product {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : ps.length ≤ xs.length)
    (hp : ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2) : ps.prod ≤ number xs := by
  induction ps generalizing xs with
  | nil => exact number_pos (fun x hx => (hp x hx).1)
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hle, ht⟩ := hr
      obtain ⟨hq, he⟩ := hp (q, e) (by simp)
      have hpq : p ≤ q ^ e := hle.trans (by
        simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ e by omega))
      exact Nat.mul_le_mul hpq
        (ih ht (by simpa using hlen) (fun y hy => hp y (List.mem_cons_of_mem _ hy)))

theorem one_le_limitingIndex {p : ℕ} (hp : 1 < p) : 1 ≤ limitingIndex p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  unfold limitingIndex
  rw [le_div_iff₀ (sub_pos.mpr hp')]
  linarith

theorem floorIndex_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 1 < p) :
    1 ≤ (ps.map limitingIndex).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (one_le_limitingIndex (hp p (by simp)))
      (ih (fun q hq => hp q (by simp [hq])))

theorem floorIndex_upper {ps : List ℕ} {xs : Coordinates}
    (hr : RankFloor ps xs) (hlen : xs.length ≤ ps.length)
    (hp : ∀ p ∈ ps, 1 < p) :
    (xs.map fun x => index x.1 x.2).prod ≤ (ps.map limitingIndex).prod := by
  induction ps generalizing xs with
  | nil =>
    have hn : xs = [] := by simpa using hlen
    simp [hn]
  | cons p ps ih =>
    cases xs with
    | nil => exact floorIndex_ge_one hp
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hpq, ht⟩ := hr
      have hp' := hp p (by simp)
      have hq : 1 < q := hp'.trans_le hpq
      exact mul_le_mul ((index_le_limitingIndex hq).trans (limitingIndex_antitone hp' hpq))
        (ih ht (by simpa using hlen) (fun r hr => hp r (by simp [hr])))
        (coordinate_prod_nonneg _) (limitingIndex_nonneg hp')

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem squarefreeExcess {m q s : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m) :
    (∑ d ∈ (m * q).divisors, d) + (2 * m - s) * q = 2 * (m * q) + s := by
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hfresh).symm
  have hqsum : (∑ d ∈ q.divisors, d) = 1 + q := by
    rw [hq.divisors]
    simp [hq.ne_one.symm]
  have hadd := congrArg (· * q) (Nat.sub_add_cancel hdef)
  rw [Nat.add_mul, Nat.mul_assoc] at hadd
  rw [hc.sum_divisors_mul, hs, hqsum, Nat.mul_add, Nat.mul_one]
  omega

theorem squarefreePseudoperfectOfSubset {m q s h : ℕ} (hq : q.Prime) (hfresh : ¬ q ∣ m)
    (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) {t : Finset ℕ} (ht : t ⊆ m.divisors)
    (htsum : (∑ d ∈ t, d) + (2 * m - s + h) * q = s) :
    (m * q).Pseudoperfect := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun hm => hfresh (hm ▸ dvd_zero q))
  have hmq : 0 < m * q := Nat.mul_pos hm hq.pos
  have hltmq : m < m * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
  have heq := squarefreeExcess hq hfresh hs hdef
  rw [Nat.add_mul] at htsum
  have hbase : t ⊆ (m * q).properDivisors := by
    intro d hd
    have hdvd := (Nat.mem_divisors.mp (ht hd)).1
    exact Nat.mem_properDivisors.mpr
      ⟨hdvd.trans (dvd_mul_right m q),
        (Nat.le_of_dvd hm hdvd).trans_lt hltmq⟩
  suffices hex : ∃ u ⊆ (m * q).properDivisors, ∑ d ∈ u, d = (∑ d ∈ t, d) + h * q by
    obtain ⟨u, hu, hus⟩ := hex
    refine ⟨hmq, (m * q).properDivisors \ u, Finset.sdiff_subset, ?_⟩
    have hc := Finset.sum_sdiff (f := fun d : ℕ => d) hu
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at heq
    omega
  rcases hh with rfl | hh
  · exact ⟨t, hbase, by simp⟩
  · obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hh
    have hmem : h * q ∈ (m * q).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right hdiv q, Nat.mul_lt_mul_of_pos_right hlt hq.pos⟩
    have hnot : h * q ∉ t := fun htq =>
      hfresh ((dvd_mul_left q h).trans (Nat.mem_divisors.mp (ht htq)).1)
    refine ⟨insert (h * q) t, Finset.insert_subset hmem hbase, ?_⟩
    rw [Finset.sum_insert hnot, Nat.add_comm]

theorem squarefreePseudoperfectOfInterval {m q s h a b : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.divisors, ∑ d ∈ t, d = x)
    (hlo : a + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := hcover (s - (2 * m - s + h) * q) (by omega) (by omega)
  exact squarefreePseudoperfectOfSubset hq hfresh hs hdef hh ht (by omega)

theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

theorem subsetSumIntervalReflect {D : Finset ℕ} {a b : ℕ}
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (hab : a ≤ b) (hb : b ≤ ∑ d ∈ D, d) :
    ∀ x, (∑ d ∈ D, d) - b ≤ x → x ≤ (∑ d ∈ D, d) - a →
      ∃ t ⊆ D, ∑ d ∈ t, d = x := by
  intro x hlow hhigh
  obtain ⟨t, ht, hs⟩ := hcover ((∑ d ∈ D, d) - x) (by omega) (by omega)
  refine ⟨D \ t, Finset.sdiff_subset, ?_⟩
  have htotal := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  omega

theorem squarefreePseudoperfectOfProperInterval {m q s h a b c : ℕ} (hq : q.Prime)
    (hfresh : ¬ q ∣ m) (hs : (∑ d ∈ m.divisors, d) = s) (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ h ∈ m.properDivisors) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q) : (m * q).Pseudoperfect := by
  refine squarefreePseudoperfectOfInterval hq hfresh hs hdef hh ?_ hlo hhi
  intro x hx hy
  have hm : m ≠ 0 := fun hm => hfresh (hm ▸ dvd_zero q)
  obtain ⟨t, ht, hsum⟩ := hcover (x - c) (by omega) (by omega)
  have hbase : t ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp (ht hd)).1, hm⟩
  rcases hc with hz | he
  · subst c
    exact ⟨t, hbase, by simpa using hsum⟩
  · subst c
    have hnot : m ∉ t := fun h => (lt_irrefl m) (Nat.mem_properDivisors.mp (ht h)).2
    refine ⟨insert m t, Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_rfl, hm⟩) hbase, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem close_squarefree_interval
    {ss : List Slot} {q next : ℕ} {m s h a b c : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlo : a + c + (2 * m - s + h) * q ≤ s)
    (hhi : s ≤ b + c + (2 * m - s + h) * q)
    (hnd : (2 * m - s) * q ≤ s) :
    (⟨ss ++ [⟨q, 1, false⟩], next, 0⟩ : Box).Closed := by
  let box : Box := ⟨ss ++ [⟨q, 1, false⟩], next, 0⟩
  intro xs ys hmatch hvalid hw hprim
  have hminimum : PrimeCoordinates box.minimum :=
    minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hcoords : box.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [box, Box.minimum, Slot.minimum]
  rw [hcoords] at hminimum
  have hq : q.Prime := hminimum.1 (q, 1) (by simp)
  have hqcop : q.Coprime m := by
    rw [← hm]
    apply Nat.coprime_list_prod_right_iff.mpr
    intro w hw
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hw
    have hyq := (List.pairwise_append.mp hminimum.2).2.2 y hy (q, 1) (by simp)
    rw [← pow_one q]
    exact Nat.coprime_pow_primes _ _ hq (hminimum.1 y (List.mem_append_left _ hy)) (Ne.symm hyq.ne)
  have hsum : ∑ d ∈ m.divisors, d = s := by
    rw [← hm, ← divisorSum_eq (primeCoordinates_left hminimum), hs]
  have hnot : ¬ q ∣ m := hq.coprime_iff_not_dvd.mp hqcop
  have hpp : (m * q).Pseudoperfect := squarefreePseudoperfectOfProperInterval hq hnot
    hsum hdef (hh.imp_right Nat.mem_properDivisors.mpr) hc hcover hlo hhi
  have hn : number box.minimum = m * q := by
    rw [hcoords, number_append, hm]
    simp [number]
  have hd : 2 * number box.minimum ≤ divisorSum box.minimum := by
    rw [divisorSum_eq (hcoords.symm ▸ hminimum), hn]
    have he := squarefreeExcess hq hnot hsum hdef
    omega
  exact close_at_nondeficient_minimum hd (Or.inr (Or.inl (hn.symm ▸ hpp)))
    xs ys hmatch hvalid hw hprim

theorem close_nondeficient_squarefree_prefix {ss : List Slot} {q next r : ℕ}
    (hr : 0 < r)
    (hnondef : 2 * number (ss.map Slot.minimum) * q ≤
      divisorSum (ss.map Slot.minimum) * (1 + q)) :
    (⟨ss ++ [⟨q, 1, false⟩], next, r⟩ : Box).Closed := by
  apply close_minimum_with_tail (b := ⟨ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)], next, r⟩) hr
  change 2 * number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum) ≤
    divisorSum ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
  rw [List.map_append, number_append, divisorSum_append, ← Nat.mul_assoc]
  simpa [Slot.minimum, number, divisorSum, powerSum] using hnondef

def HeadRangeClosed (ss : List Slot) (r lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → q.Prime → Odd q →
    (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed

theorem headRange_join {ss : List Slot} {r lo mid hi : ℕ}
    (h₁ : HeadRangeClosed ss r lo mid) (h₂ : HeadRangeClosed ss r mid hi) :
    HeadRangeClosed ss r lo hi := by
  intro q hqlo hqhi hp ho
  by_cases h : q < mid
  · exact h₁ q hqlo h hp ho
  · exact h₂ q (Nat.le_of_not_gt h) hqhi hp ho

theorem headRange_single {ss : List Slot} {r q : ℕ}
    (h : q.Prime → Odd q → (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).Closed) :
    HeadRangeClosed ss r q (q + 1) := by
  intro p hlo hhi hp ho
  have e : p = q := by omega
  subst p
  exact h hp ho

theorem headRange_squarefree {ss : List Slot} {m s h a b c lo hi : ℕ}
    (hm : number (ss.map Slot.minimum) = m)
    (hs : divisorSum (ss.map Slot.minimum) = s)
    (hdef : s ≤ 2 * m)
    (hh : h = 0 ∨ (h ∣ m ∧ h < m)) (hc : c = 0 ∨ c = m)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x)
    (hlow : s ≤ b + c + (2 * m - s + h) * lo)
    (hhigh : a + c + (2 * m - s + h) * (hi - 1) ≤ s) :
    HeadRangeClosed ss 0 lo hi := by
  intro q hqlo hqhi _ _
  have hu : q ≤ hi - 1 := by omega
  have ha := Nat.mul_le_mul_left (2 * m - s + h) hu
  have hb := Nat.mul_le_mul_left (2 * m - s + h) hqlo
  have hc' := Nat.mul_le_mul_right q (show 2 * m - s ≤ 2 * m - s + h by omega)
  exact close_squarefree_interval hm hs hdef hh hc hcover (by omega) (by omega) (by omega)

theorem decrement_append_left {xs ys : Coordinates} {i : ℕ} (hi : i < xs.length) :
    decrement (xs ++ ys) i = decrement xs i ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      simp [decrement, ih hi']

theorem product_after_head (ss : List Slot) (q : ℕ) :
    number ((ss ++ [({ prime := q, exponent := 1, fixed := false } : Slot)]).map Slot.minimum)
    = number (ss.map Slot.minimum) * q := by
  rw [List.map_append, number_append]
  simp [number, Slot.minimum]

theorem headRange_decrement_nondeficient {ss : List Slot} {r lo hi i z t : ℕ}
    (hi' : i < ss.length)
    (hz : number (decrement (ss.map Slot.minimum) i) = z)
    (ht : divisorSum (decrement (ss.map Slot.minimum) i) = t)
    (hzlt : z < number (ss.map Slot.minimum))
    (hcut : (2 * z - t) * (hi - 1) ≤ t) :
    HeadRangeClosed ss r lo hi := by
  intro q _ hqhi hq _
  let b : Box := ⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩
  intro xs ys hfit hcoord hw hprim
  have hv : PrimeCoordinates b.minimum :=
    minimum_valid hfit.1 (primeCoordinates_left hcoord)
  have hminimum : b.minimum = ss.map Slot.minimum ++ [(q, 1)] := by
    simp [b, Box.minimum, Slot.minimum]
  have hcut' : 2 * (z * q) ≤ t * (1 + q) := by
    have hq' : q ≤ hi - 1 := by omega
    have h₁ := (Nat.mul_le_mul_left (2 * z - t) hq').trans hcut
    have h₂ := Nat.mul_le_mul_right q (show 2 * z ≤ 2 * z - t + t by omega)
    rw [Nat.add_mul] at h₂
    rw [← Nat.mul_assoc, Nat.mul_add]
    simp only [Nat.mul_one]
    omega
  have hdcoords : decrement b.minimum i = decrement (ss.map Slot.minimum) i ++ [(q, 1)] := by
    rw [hminimum, decrement_append_left (by simpa using hi')]
  have hdn : number (decrement b.minimum i) = z * q := by
    rw [hdcoords, number_append, hz]
    simp [number]
  have hds : divisorSum (decrement b.minimum i) = t * (1 + q) := by
    rw [hdcoords, divisorSum_append, ht]
    simp [divisorSum, powerSum]
  have hdnd : ¬ (number (decrement b.minimum i)).Deficient := by
    rw [deficient_iff_divisorSum_lt (decrement_coordinates hv i), hdn, hds]
    exact hcut'.not_gt
  have hdnlt : number (decrement b.minimum i) < number b.minimum := by
    rw [hdn, show number b.minimum = _ from product_after_head ss q]
    exact Nat.mul_lt_mul_of_pos_right hzlt hq.pos
  have hminDvd : number b.minimum ∣ number (xs ++ ys) := by
    rw [number_append]
    exact dvd_mul_of_dvd_left (minimum_dvd hfit.1) _
  have hdvd := (decrement_dvd b.minimum i).trans hminDvd
  have hlt := hdnlt.trans_le (Nat.le_of_dvd hw.1.pos hminDvd)
  exact hdnd (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_jump_next {ss : List Slot} {B p stop r : ℕ}
    (hskip : (⟨ss, stop, r + 1⟩ : Box).ClosedBelow B)
    (htake : ∀ q, p ≤ q → q < stop → q.Prime → Odd q →
      (⟨ss ++ [⟨q, 1, false⟩], q + 2, r⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B := by
  intro xs ys ⟨hx, hy, hlen⟩ hcoord hsize hw hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, hqlo, hq, hqodd, he, ht⟩ := hy
    by_cases hqcut : q < stop
    · have hfit : Slot.Fits ⟨q, 1, false⟩ (q, e) := ⟨hq, rfl, he, by simp⟩
      have hsplit : xs ++ (q, e) :: ys = (xs ++ [(q, e)]) ++ ys := by simp [List.append_assoc]
      rw [hsplit] at hcoord hsize hw hprim
      exact htake q hpq hqcut hq hqodd (xs ++ [(q, e)]) ys
        ⟨List.rel_append hx (.cons hfit .nil), ht, by simpa using hlen⟩ hcoord hsize hw hprim
    · exact hskip xs ((q, e) :: ys)
        ⟨hx, ⟨Nat.le_of_not_gt hqcut, hqlo, hq, hqodd, he, ht⟩, hlen⟩ hcoord hsize hw hprim

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def hasOddFactor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d = 0 then true
    else hasOddFactor n fuel (d + 2)

theorem hasOddFactor_false_of_prime {n : ℕ} (hp : n.Prime) (fuel d : ℕ)
    (hd : 2 ≤ d) : hasOddFactor n fuel d = false := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    rw [hasOddFactor]
    split
    · rfl
    · next h =>
      have hlt : d < n := by
        have h₂ := Nat.mul_le_mul_right d hd
        omega
      have hmod : n % d ≠ 0 := by
        intro hmod
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h₁ | hn
        · omega
        · omega
      exact (if_neg hmod).trans (ih (d + 2) (by omega))

-- A checked small-prime table for the many short tail scans.
private def primeMask : ℕ := 0x75dd5dd5d55df7575dd7d57d57577575dd75d5d77d575d5577dd55755f75f5d75d57d77dd55d55f7d57d75dd75f55f5dd5577df7575dd7dd7d75df75f5df7dff

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem primeMask_sound :
    ∀ n : Fin 512, hasOddFactor n.val n.val 3 = false → primeMask.testBit n.val = true := by
  decide +kernel

def mayBeOddPrime (n : ℕ) : Bool :=
  if n < 512 then primeMask.testBit n else !hasOddFactor n n 3

theorem mayBeOddPrime_of_prime {n : ℕ} (hp : n.Prime) : mayBeOddPrime n = true := by
  unfold mayBeOddPrime
  split
  · next h => exact primeMask_sound ⟨n,h⟩ (hasOddFactor_false_of_prime hp n 3 (by decide))
  · simp [hasOddFactor_false_of_prime hp]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def firstAllowedOdd (p : ℕ) : ℕ → ℕ
  | 0 => p
  | fuel + 1 => if mayBeOddPrime p then p else firstAllowedOdd (p + 2) fuel

theorem firstAllowedOdd_ge (p fuel : ℕ) : p ≤ firstAllowedOdd p fuel := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · rfl
    · exact (Nat.le_add_right _ _).trans (ih _)

theorem firstAllowedOdd_odd {p : ℕ} (hp : Odd p) (fuel : ℕ) : Odd (firstAllowedOdd p fuel) := by
  induction fuel generalizing p with
  | zero => exact hp
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hp
    · exact ih (by obtain ⟨k, hk⟩ := hp; exact ⟨k + 1, by omega⟩)

theorem firstAllowedOdd_le_prime {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hprime : q.Prime) (hle : p ≤ q) (fuel : ℕ) : firstAllowedOdd p fuel ≤ q := by
  induction fuel generalizing p with
  | zero => exact hle
  | succ fuel ih =>
    rw [firstAllowedOdd]
    split
    · exact hle
    · next h =>
      have hneq : p ≠ q := by
        intro he
        subst q
        exact h (mayBeOddPrime_of_prime hprime)
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ih ⟨a + 1, by omega⟩ (by omega)

def tailPrimeFloor (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 =>
    let q := firstAllowedOdd p 32
    q :: tailPrimeFloor (q + 2) r

theorem tailPrimeFloor_length (p r : ℕ) : (tailPrimeFloor p r).length = r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [tailPrimeFloor, List.length_cons, ih]

theorem tailPrimeFloor_gt_one {p : ℕ} (hp : 1 < p) (r : ℕ) :
    ∀ q ∈ tailPrimeFloor p r, 1 < q := by
  induction r generalizing p with
  | zero => simp [tailPrimeFloor]
  | succ r ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.trans_le (firstAllowedOdd_ge _ _)
    · apply ih (hp.trans_le ((firstAllowedOdd_ge _ _).trans (Nat.le_add_right _ _))) _ hq

theorem tailPrimeFloor_correct {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    (r : ℕ) : RankFloor (tailPrimeFloor p r) xs := by
  induction r generalizing p xs with
  | zero => trivial
  | succ r ih =>
    cases xs with
    | nil => trivial
    | cons x xs =>
      obtain ⟨q, e⟩ := x
      obtain ⟨hlo, _, hprime, hodd, _, ht'⟩ := ht
      have hfirst := firstAllowedOdd_le_prime hp hodd hprime hlo 32
      have hodd' : Odd (firstAllowedOdd p 32 + 2) := by
        obtain ⟨k, hk⟩ := firstAllowedOdd_odd hp 32
        exact ⟨k + 1, by omega⟩
      exact ⟨hfirst, ih hodd' (tailFits_weaken (by omega) ht')⟩

private theorem tailFits_prime_pos {p : ℕ} {xs : Coordinates} (ht : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime ∧ 0 < x.2 := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    obtain ⟨_, _, hq, _, he, htail⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨hq, he⟩
    · exact ih htail y hy

theorem tailPrimeFloor_product_le {p : ℕ} (hp : Odd p) {xs : Coordinates} (ht : TailFits p xs)
    {r : ℕ} (hr : r ≤ xs.length) : (tailPrimeFloor p r).prod ≤ number xs := by
  exact number_ge_floor_product (tailPrimeFloor_correct hp ht _)
    (by simpa only [tailPrimeFloor_length] using hr) (tailFits_prime_pos ht)

theorem closeBelow_of_ranked_minimum_ge {b : Box} {B : ℕ} (hodd : Odd b.next)
    (hB : B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) : b.ClosedBelow B := by
  intro xs ys ⟨hf, ht, hy⟩ hcoord hlt _ _
  have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hcoord).1) (minimum_dvd hf)
  have hy' := tailPrimeFloor_product_le hodd ht hy.ge
  rw [number_append] at hlt
  exact hlt.not_ge (hB.trans (Nat.mul_le_mul hx hy'))

def rankedUpperNum (b : Box) : ℕ :=
  (b.slots.map Slot.upperNum).prod * (tailPrimeFloor b.next b.remaining).prod

def rankedUpperDen (b : Box) : ℕ :=
  (b.slots.map Slot.upperDen).prod * ((tailPrimeFloor b.next b.remaining).map (· - 1)).prod

private theorem ranked_indices_eq {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    (ps.map limitingIndex).prod = (ps.prod : ℚ) / (((ps.map (· - 1)).prod : ℕ) : ℚ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : 1 ≤ p := (h p (by simp)).le.trans (by omega)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [ih (fun q hq => h q (by simp [hq])), ← div_mul_div_comm, limitingIndex, Nat.cast_sub hp]
    simp

private theorem ranked_floor_den_pos {ps : List ℕ} (h : ∀ p ∈ ps, 1 < p) :
    0 < (ps.map (· - 1)).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have hp := h p (by simp)
    exact Nat.mul_pos (by omega : 0 < p - 1) (ih (fun q hq => h q (by simp [hq])))

theorem close_of_ranked_upper {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hbound : rankedUpperNum b ≤ 2 * rankedUpperDen b) : b.Closed := by
  intro xs ys ⟨hslots, htail, hlen⟩ hvalid hw _
  let ps := tailPrimeFloor b.next b.remaining
  have hp : ∀ q ∈ ps, 1 < q := tailPrimeFloor_gt_one hnext _
  have hslot (s : Slot) (hs : s ∈ b.slots) : 1 < s.prime := by
    obtain ⟨x, _, hx⟩ := exists_fit_of_mem hslots hs
    rw [hx.2.1]
    exact hx.1.one_lt
  have hden : 0 < rankedUpperDen b := Nat.mul_pos (slot_den_pos hslot) (ranked_floor_den_pos hp)
  have hupper : (b.slots.map Slot.upper).prod * (ps.map limitingIndex).prod ≤ 2 := by
    rw [slot_upper_eq hslot, ranked_indices_eq hp, div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul]
    change (rankedUpperNum b : ℚ) / (rankedUpperDen b : ℚ) ≤ 2
    rw [div_le_iff₀ (by exact_mod_cast hden)]
    exact_mod_cast hbound
  have hrat := floorIndex_upper (tailPrimeFloor_correct hodd htail b.remaining)
    (by simpa only [tailPrimeFloor_length] using hlen.le) hp
  have hle : ((xs ++ ys).map (fun x => index x.1 x.2)).prod ≤ 2 := by
    rw [List.map_append, List.prod_append]
    exact (mul_le_mul (slot_prod_upper hslots) hrat (coordinate_prod_nonneg _)
      ((coordinate_prod_nonneg _).trans (slot_prod_upper hslots))).trans hupper
  rw [coordinate_index_eq, divisorSum_eq hvalid, ← Nat.abundancyIndex] at hle
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge hle

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem closeBelow_fix_slot_of_size {b : Box} {B i : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hf : s.fixed = false) (hodd : Odd b.next)
    (hB : B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum *
      (tailPrimeFloor b.next b.remaining).prod)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B :=
  closeBelow_split_slot hi hf hfixed (closeBelow_of_ranked_minimum_ge hodd hB)

def sizeFixedSlot (B : ℕ) (b : Box) : Option (ℕ × Slot) :=
  let floor := (tailPrimeFloor b.next b.remaining).prod
  ((List.range b.slots.length).filterMap fun i => b.slots[i]?.map fun s => (i, s)).find?
    fun (i, s) => !s.fixed &&
      decide (B ≤ number ({b with slots := b.slots.set i {s with exponent := s.exponent + 1}} : Box).minimum * floor)

theorem sizeFixedSlot_closes {B i : ℕ} {b : Box} {s : Slot}
    (h : sizeFixedSlot B b = some (i, s)) (hodd : Odd b.next)
    (hfixed : ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  unfold sizeFixedSlot at h
  have hmem := List.find?_some h
  have hprune := List.mem_of_find?_eq_some h
  obtain ⟨j, _, hslot⟩ := List.mem_filterMap.mp hprune
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hslot
  cases he
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hmem
  exact closeBelow_fix_slot_of_size hu hmem.1 hodd hmem.2 hfixed

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def exponentBudget (B : ℕ) (b : Box) : ℕ :=
  (B - 1) / (number b.minimum * (tailPrimeFloor b.next b.remaining).prod)

private def floorSlot (p : ℕ) : Slot := ⟨p, 1, false⟩

def exponentCapSlot (R : ℕ) (s : Slot) : ℕ × ℕ :=
  (s.prime, if s.fixed then s.exponent else s.exponent + Nat.log s.prime R)

def exponentCapSlots (b : Box) : List Slot :=
  b.slots ++ (tailPrimeFloor b.next b.remaining).map floorSlot

def exponentCapCoordinates (B : ℕ) (b : Box) : Coordinates :=
  (exponentCapSlots b).map (exponentCapSlot (exponentBudget B b))

def exponentCapOk (B : ℕ) (b : Box) : Bool :=
  let cs := exponentCapCoordinates B b
  decide (divisorSum cs ≤ 2 * number cs)

private theorem index_succ_of_pos {p e : ℕ} (hp : 0 < p) :
    index p (e + 1) = index p e + 1 / (p : ℚ) ^ (e + 1) := by
  have hsum : powerSum p (e + 1) = p * powerSum p e + 1 := by
    simp only [powerSum_eq_sum]
    exact geom_sum_succ
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold index
  rw [hsum, Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_div, pow_succ',
    mul_div_mul_left _ _ hp0]

private theorem index_mono_exponent {p : ℕ} (hp : 0 < p) : Monotone (index p) := by
  apply monotone_nat_of_le_succ
  intro e
  rw [index_succ_of_pos hp]
  exact le_add_of_nonneg_right (by positivity)

private theorem index_antitone_base {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) (e : ℕ) :
    index q e ≤ index p e := by
  induction e with
  | zero => simp [index, powerSum]
  | succ e ih =>
    rw [index_succ_of_pos hp, index_succ_of_pos (hp.trans_le hpq)]
    have hpR : (0 : ℚ) < p := by exact_mod_cast hp
    have hpqR : (p : ℚ) ≤ q := by exact_mod_cast hpq
    exact add_le_add ih (one_div_le_one_div_of_le (pow_pos hpR _)
      (pow_le_pow_left₀ hpR.le hpqR _))

def NumericalFit (s : Slot) (x : ℕ × ℕ) : Prop :=
  1 < s.prime ∧ s.prime ≤ x.1 ∧ s.exponent ≤ x.2 ∧ (s.fixed = true → s.exponent = x.2)

theorem index_le_of_numericalFit {s : Slot} {x : ℕ × ℕ} {e : ℕ}
    (hx : NumericalFit s x) (he : x.2 ≤ e) : index x.1 x.2 ≤ index s.prime e :=
  have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
  (index_antitone_base hp hx.2.1 _).trans (index_mono_exponent hp he)

private theorem numericalFit_of_slotFits {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) : List.Forall₂ NumericalFit ss xs := by
  apply h.imp
  intro s x hx
  obtain ⟨hp, hq, he, hfix⟩ := hx
  exact ⟨hq ▸ hp.one_lt, hq.le, he, hfix⟩

private theorem numericalFit_of_rankFloor {ps : List ℕ} {xs : Coordinates} {p : ℕ}
    (hr : RankFloor ps xs) (hl : ps.length = xs.length)
    (hps : ∀ q ∈ ps, 1 < q) (ht : TailFits p xs) :
    List.Forall₂ NumericalFit (ps.map floorSlot) xs := by
  induction ps generalizing xs p with
  | nil =>
    have hx : xs = [] := List.length_eq_zero_iff.mp hl.symm
    subst xs
    exact .nil
  | cons q ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨t, e⟩ := x
      obtain ⟨hle, htail⟩ := hr
      obtain ⟨_, _, _, _, he, ht'⟩ := ht
      exact .cons ⟨hps q (by simp), hle, he, by simp [floorSlot]⟩
        (ih htail (by simpa using hl) (fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')) ht')

private theorem numericalFit_pow_le {s : Slot} {x : ℕ × ℕ} (h : NumericalFit s x) :
    s.prime ^ s.exponent ≤ x.1 ^ x.2 :=
  (Nat.pow_le_pow_right (Nat.zero_lt_one.trans h.1) h.2.2.1).trans
    (Nat.pow_le_pow_left h.2.1 _)

private theorem numericalFit_minimum_pos_le {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ number (ss.map Slot.minimum) ≤ number xs := by
  induction h with
  | nil => exact ⟨Nat.one_pos, le_rfl⟩
  | @cons s x ss xs hx _ ih =>
    simp only [List.map_cons, number_cons, Slot.minimum]
    exact ⟨Nat.mul_pos (pow_pos (Nat.zero_lt_one.trans hx.1) _) ih.1,
      Nat.mul_le_mul (numericalFit_pow_le hx) ih.2⟩

private theorem numericalFit_cap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ NumericalFit ss xs)
    (hsize : number xs < number (ss.map Slot.minimum) * (R + 1)) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs := by
  induction h with
  | nil => exact .nil
  | @cons s x ss xs hx ht ih =>
    simp only [List.map_cons, number_cons, Slot.minimum] at hsize
    have htail := numericalFit_minimum_pos_le ht
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hsizeTail : number xs < number (ss.map Slot.minimum) * (R + 1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := s.prime ^ s.exponent)
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (numericalFit_pow_le hx)).trans_lt hsize
    have hpower : s.prime ^ (x.2 - s.exponent) ≤ R := by
      by_contra! hh
      have hmul : (s.prime ^ s.exponent * number (ss.map Slot.minimum)) *
          s.prime ^ (x.2 - s.exponent) ≤ x.1 ^ x.2 * number xs := by
        calc
          _ = s.prime ^ x.2 * number (ss.map Slot.minimum) := by
            rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hx.2.2.1]
          _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) htail.2
      exact hsize.not_ge ((Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hh)).trans hmul)
    have he : x.2 ≤ (exponentCapSlot R s).2 := by
      cases hf : s.fixed
      · have hh := Nat.le_log_of_pow_le hx.1 hpower
        simp only [exponentCapSlot, hf, Bool.false_eq_true, if_false]
        have hle := hx.2.2.1
        omega
      · simp [exponentCapSlot, hf, hx.2.2.2 hf]
    exact .cons ⟨hx, he⟩ (ih hsizeTail)

private theorem indices_le_exponentCap {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (h : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    (xs.map (fun x => index x.1 x.2)).prod ≤
      ((ss.map (exponentCapSlot R)).map (fun x => index x.1 x.2)).prod := by
  induction h with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    have hhead : index x.1 x.2 ≤ index (exponentCapSlot R s).1 (exponentCapSlot R s).2 :=
      index_le_of_numericalFit hx.1 hx.2
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul hhead ih (coordinate_prod_nonneg xs) (index_nonneg _ _)

theorem numericalFit_of_matches {b : Box} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys) :
    List.Forall₂ NumericalFit (exponentCapSlots b) (xs ++ ys) := by
  obtain ⟨hslots, ht, hl⟩ := hmatch
  exact List.rel_append (numericalFit_of_slotFits hslots)
    (numericalFit_of_rankFloor (tailPrimeFloor_correct hodd ht b.remaining)
      ((tailPrimeFloor_length b.next b.remaining).trans hl.symm)
      (tailPrimeFloor_gt_one hnext _) ht)

theorem exponentCapSlots_minimum_eq (b : Box) :
    number ((exponentCapSlots b).map Slot.minimum) =
      number b.minimum * (tailPrimeFloor b.next b.remaining).prod := by
  simp only [exponentCapSlots, Box.minimum, List.map_append, number_append]
  congr 1
  generalize tailPrimeFloor b.next b.remaining = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, number_cons, List.prod_cons, Slot.minimum, floorSlot,
      pow_one, ih]

private theorem match_capped_numericalFit {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hsize : number (xs ++ ys) < B) :
    List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot (exponentBudget B b) s).2)
      (exponentCapSlots b) (xs ++ ys) := by
  let ps := tailPrimeFloor b.next b.remaining
  let ss := exponentCapSlots b
  let A := number b.minimum * ps.prod
  let R := exponentBudget B b
  have hfit : List.Forall₂ NumericalFit ss (xs ++ ys) := numericalFit_of_matches hnext hodd hmatch
  have hAeq : number (ss.map Slot.minimum) = A := exponentCapSlots_minimum_eq b
  have hA : 0 < A := hAeq ▸ (numericalFit_minimum_pos_le hfit).1
  have hnextSize : B - 1 < A * (R + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hA]
    exact Nat.lt_succ_self _
  have hR : number (xs ++ ys) < number (ss.map Slot.minimum) * (R + 1) := by
    rw [hAeq]
    omega
  exact numericalFit_cap hfit hR

theorem abundancyIndex_le_exponentCap_of_matches_below {b : Box} {B : ℕ} {xs ys : Coordinates}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hmatch : b.Matches xs ys)
    (hcoords : PrimeCoordinates (xs ++ ys)) (hsize : number (xs ++ ys) < B) :
    (number (xs ++ ys)).abundancyIndex ≤
      (divisorSum (exponentCapCoordinates B b) : ℚ) / (number (exponentCapCoordinates B b) : ℚ) := by
  have h := indices_le_exponentCap (match_capped_numericalFit hnext hodd hmatch hsize)
  change _ ≤ ((exponentCapCoordinates B b).map (fun x => index x.1 x.2)).prod at h
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at h
  exact h

theorem closeBelow_of_exponentCap {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcap : divisorSum (exponentCapCoordinates B b) ≤ 2 * number (exponentCapCoordinates B b)) :
    b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  have h := abundancyIndex_le_exponentCap_of_matches_below hnext hodd hmatch hcoords hsize
  let z := (number (exponentCapCoordinates B b) : ℚ)
  have hz : 0 ≤ z := by positivity
  have hh : (divisorSum (exponentCapCoordinates B b) : ℚ) ≤ 2 * z := by
    dsimp only [z]
    exact_mod_cast hcap
  have hle : (divisorSum (exponentCapCoordinates B b) : ℚ) / z ≤ 2 := by
    refine (div_le_div_of_nonneg_right hh hz).trans ?_
    by_cases h0 : z = 0
    · simp [h0]
    · simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (h.trans hle)

theorem exponentCapOk_closes {b : Box} {B : ℕ} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : exponentCapOk B b = true) : b.ClosedBelow B :=
  closeBelow_of_exponentCap hnext hodd (of_decide_eq_true h)

private def freezeSlot (R : ℕ) (s : Slot) : Slot :=
  {s with fixed := s.fixed || decide (R < s.prime)}

def freezeSizeSlots (B : ℕ) (b : Box) : Box :=
  {b with slots := b.slots.map (freezeSlot (exponentBudget B b))}

private theorem slots_fit_frozen {ss : List Slot} {xs : Coordinates} {R : ℕ}
    (hf : List.Forall₂ Slot.Fits ss xs)
    (hcap : List.Forall₂ (fun s x => NumericalFit s x ∧ x.2 ≤ (exponentCapSlot R s).2) ss xs) :
    List.Forall₂ Slot.Fits (ss.map (freezeSlot R)) xs := by
  induction hf with
  | nil => exact .nil
  | @cons s x ss xs hs _ ih =>
    cases hcap with
    | cons hc hcs =>
      refine .cons ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩ (ih hcs)
      intro hfix
      change (s.fixed || decide (R < s.prime)) = true at hfix
      obtain hf | hsmall := Bool.or_eq_true_iff.mp hfix
      · exact hs.2.2.2 hf
      · have hlog : Nat.log s.prime R = 0 := Nat.log_of_lt (of_decide_eq_true hsmall)
        apply Nat.le_antisymm hs.2.2.1
        have hre := hc.2
        simp only [exponentCapSlot, hlog, Nat.add_zero, ite_self] at hre
        exact hre

theorem freezeSizeSlots_closes {B : ℕ} {b : Box} (hnext : 1 < b.next) (hodd : Odd b.next)
    (h : (freezeSizeSlots B b).ClosedBelow B) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw hproper
  have hslots := List.forall₂_take b.slots.length
    (match_capped_numericalFit hnext hodd hmatch hsize)
  rw [hmatch.1.length_eq] at hslots
  have hx : (exponentCapSlots b).take xs.length = b.slots := by
    rw [← hmatch.1.length_eq]
    simp [exponentCapSlots]
  rw [hx, List.take_left] at hslots
  exact h xs ys ⟨slots_fit_frozen hmatch.1 hslots, hmatch.2⟩ hcoords hsize hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

theorem cover_of_validated_growth {n a b : ℕ} {ds ws : List ℕ}
    (hd : divisorListOk n (ds ++ ws) = true)
    (hb : bitIntervalOk ds a b = true) (hg : growIntervalOk a b ws = true) :
    Covered n.properDivisors a (b + ws.sum) := by
  obtain ⟨hnodup, hsub⟩ := divisorListOk_sound hd
  exact cover_mono hsub (cover_of_growIntervalOk hnodup
    (cover_of_bitIntervalOk (List.nodup_append.mp hnodup).1 hb) hg)

theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeDivisors fuel xs (y :: ys)
    else y :: mergeDivisors fuel (x :: xs) ys

def sortDivisors : ℕ → List ℕ → List ℕ
  | 0, ds => ds
  | _ + 1, [] => []
  | _ + 1, [d] => [d]
  | fuel + 1, ds =>
    let (lo, hi) := ds.splitAt (ds.length / 2)
    mergeDivisors ds.length (sortDivisors fuel lo) (sortDivisors fuel hi)

private def divisorLayers (p : ℕ) (ds : List ℕ) : ℕ → ℕ → List ℕ
  | 0, w => ds.map (· * w)
  | e + 1, w =>
    let scale := ds.map (· * w)
    let rest := divisorLayers p ds e (w * p)
    mergeDivisors (ds.length * (e + 2)) scale rest

def sortedDivisors : Coordinates → List ℕ
  | [] => [1]
  | (p, e) :: fs => divisorLayers p (sortedDivisors fs) e 1

def smallPrefix : ℕ → List ℕ → List ℕ
  | _, [] => []
  | room, d :: ds => if d ≤ room then d :: smallPrefix (room - d) ds else []

def highestPresent : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | fuel + 1, bits, lo =>
    let mid := lo + 2 ^ fuel
    if bits >>> mid = 0 then highestPresent fuel bits lo
    else highestPresent fuel bits mid

def effectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 10 missing 0 + 1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

structure IntervalSource where
  kind : ℕ
  low : ℕ
  high : ℕ

structure CoreCoverage where
  proper : List ℕ
  small : List ℕ
  growing : List ℕ
  seedLo : ℕ
  seedHi : ℕ
  central : List IntervalSource

def IntervalSource.ok (n : ℕ) (c : CoreCoverage) (t : IntervalSource) : Bool :=
  if t.kind = 0 then
    divisorListOk n (c.small ++ c.growing) &&
      bitIntervalOk c.small c.seedLo c.seedHi &&
      growIntervalOk c.seedLo c.seedHi c.growing &&
      decide (c.seedLo ≤ t.low ∧ t.high ≤ c.seedHi + c.growing.sum)
  else if t.kind = 1 then
    divisorListOk n c.small && bitIntervalOk c.small t.low t.high
  else if t.kind = 2 then
    divisorListOk n c.proper && tightlySorted c.small &&
      decide (c.small = c.proper.take c.small.length) &&
      bitIntervalOk c.small t.low t.high &&
      decide (t.low ≤ t.high ∧ t.high ≤ c.proper.sum)
  else false

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def bestDeletionBound (ss : List Slot) (stop : ℕ) : Option (ℕ × ℕ) :=
  let fs := ss.map Slot.minimum
  (List.range ss.length).foldl (fun best i =>
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    let d := 2 * z - t
    let jump := if d = 0 then stop else min stop (t / d + 1)
    if z < number fs && (best.map Prod.snd).getD 0 < jump then some (i, jump) else best) none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def nextThreshold (b : Box) : ℕ :=
  let n := number b.minimum
  let s := divisorSum b.minimum
  let bound := s / (2 * n - s)
  2 * ((bound + 1) / 2) + 1

theorem nextThreshold_odd (b : Box) : Odd (nextThreshold b) :=
  ⟨_, rfl⟩

theorem threshold_odd_product_le {b : Box} {q : ℕ} (hq : Odd q)
    (hlt : q < nextThreshold b)
    (hdef : divisorSum b.minimum < 2 * number b.minimum) :
    (2 * number b.minimum - divisorSum b.minimum) * q ≤ divisorSum b.minimum := by
  let d := 2 * number b.minimum - divisorSum b.minimum
  have hd : 0 < d := Nat.sub_pos_of_lt hdef
  let k := divisorSum b.minimum / d
  have hqk : q ≤ k := by
    obtain ⟨a, ha⟩ := hq
    change q < 2 * ((k + 1) / 2) + 1 at hlt
    omega
  exact (Nat.mul_le_mul_left d hqk).trans (Nat.mul_div_le _ _)

def chooseWideSlot (b : Box) : Option ℕ :=
  let num := (b.slots.map Slot.upperNum).prod
  let den := (b.slots.map Slot.upperDen).prod
  let limit := if b.remaining = 1 then
      if num < 2 * den && (2 * den - 1) / (2 * den - num) - b.next < 20
      then b.next else 0
    else if b.remaining = 2 && 100 < b.next then b.next * b.next else b.next
  ((b.slots.zipIdx.filter (fun (s, _) => !s.fixed)).foldl
    (fun best (s, i) =>
      let key := s.prime ^ (s.exponent + 1)
      if (limit = 0 || b.remaining = 0 || key < limit) &&
        key < best.1
      then (key, some i) else best)
    (b.slots.foldl (fun n s => max n (s.prime ^ (s.exponent + 1) + 1)) 1, none)).2

end OddWeirdSubproblems

namespace OddWeirdSubproblems

structure LiteralInterval where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ
  multiple : ℕ
  shift : ℕ

def literalIntervalOk (n s first stop : ℕ) (a : LiteralInterval) : Bool :=
  let high := a.seedHigh + a.growth.sum
  let slope := 2 * n - s + a.multiple
  divisorListOk n (a.seed ++ a.growth) &&
  bitIntervalOk a.seed a.low a.seedHigh &&
  growIntervalOk a.low a.seedHigh a.growth &&
  decide (s ≤ 2 * n ∧ (a.multiple = 0 ∨ (a.multiple ∣ n ∧ a.multiple < n)) ∧
    (a.shift = 0 ∨ a.shift = n) ∧
    s ≤ high + a.shift + slope * first ∧ a.low + a.shift + slope * (stop - 1) ≤ s)

theorem literalIntervalOk_closes {ss : List Slot} {first stop : ℕ} {a : LiteralInterval}
    (h : literalIntervalOk (number (ss.map Slot.minimum)) (divisorSum (ss.map Slot.minimum))
      first stop a = true) : HeadRangeClosed ss 0 first stop := by
  simp only [literalIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact headRange_squarefree rfl rfl h.2.1 h.2.2.1 h.2.2.2.1
    (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2) h.2.2.2.2.1 h.2.2.2.2.2

inductive SweepAction where
  | nonprimitive (i stop : ℕ)
  | interval (stop : ℕ) (cert : LiteralInterval)
  | composite (stop : ℕ)
  | point (witness : List ℕ)

def SweepAction.stop (first : ℕ) : SweepAction → ℕ
  | .nonprimitive _ stop | .interval stop _ | .composite stop => stop
  | .point _ => first + 1

def sweepActionOk (ss : List Slot) (first : ℕ) : SweepAction → Bool
  | .nonprimitive i stop =>
    let fs := ss.map Slot.minimum
    let ds := decrement fs i
    let z := number ds
    let t := divisorSum ds
    decide (i < ss.length ∧ z < number fs ∧ (2 * z - t) * (stop - 1) ≤ t)
  | .interval stop cert =>
    let fs := ss.map Slot.minimum
    literalIntervalOk (number fs) (divisorSum fs) first stop cert
  | .composite stop =>
    (List.range (stop - first)).all
      (fun j => decide ((first + j) % 2 = 0) || !mayBeOddPrime (first + j))
  | .point ds =>
    let b : Box := ⟨ss ++ [⟨first, 1, false⟩], first + 2, 0⟩
    decide (2 * number b.minimum ≤ divisorSum b.minimum) &&
      minimumOk (fun _ => ds) b

theorem sweepActionOk_closes {ss : List Slot} {first : ℕ} {a : SweepAction}
    (h : sweepActionOk ss first a = true) : HeadRangeClosed ss 0 first (a.stop first) := by
  cases a with
  | nonprimitive i stop =>
    simp only [sweepActionOk, decide_eq_true_eq] at h
    exact headRange_decrement_nondeficient h.1 rfl rfl h.2.1 h.2.2
  | interval stop cert =>
    exact literalIntervalOk_closes h
  | composite stop =>
    simp only [sweepActionOk, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    intro q hlo hhi hp ho
    change q < stop at hhi
    have hno := h (q - first) (List.mem_range.mpr (by omega))
    rw [show first + (q - first) = q by omega] at hno
    rcases hno with he | hnp
    · obtain ⟨k, hk⟩ := ho
      omega
    · exact (Bool.false_ne_true (hnp.symm.trans (mayBeOddPrime_of_prime hp))).elim
  | point ds =>
    simp only [sweepActionOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact headRange_single (fun _ _ => minimumOk_closes h.1 h.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def divisorsAtMost : Coordinates → ℕ → List ℕ
  | [], B => if 1 ≤ B then [1] else []
  | (p, e) :: fs, B =>
    (List.range (e + 1)).flatMap (fun i =>
      let w := p ^ i
      if w ≤ B then (divisorsAtMost fs (B / w)).map (fun d => d * w)
      else [])

def cappedExponent (p cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if p ^ (e + 1) ≤ cap then e + 1 else cappedExponent p cap e

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def readVarNat : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ | _, [] => none
  | fuel + 1, b :: bs =>
    if b < 128 then some (b, bs)
    else (readVarNat fuel bs).map (fun (n, rest) => (b % 128 + 128 * n, rest))

def readNatList : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, rest => some ([], rest)
  | n + 1, bs => do
    let (value, tail) ← readVarNat 64 bs
    let (values, rest) ← readNatList n tail
    pure (value :: values, rest)

def readLengthPrefixed (bs : List ℕ) : Option (List ℕ × List ℕ) := do
  let (n, rest) ← readVarNat 64 bs
  readNatList n rest

private def readPackedBytes : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, n, v, tail => (List.range n).foldr (fun i acc => ((v >>> (8 * i)) % 256) :: acc) tail
  | fuel + 1, n, v, tail =>
    if n ≤ 8 then readPackedBytes 0 n v tail
    else
      let mid := n / 2
      let bits := 8 * mid
      readPackedBytes fuel mid (v % (1 <<< bits))
        (readPackedBytes fuel (n - mid) (v >>> bits) tail)

def bytesFromNat (n v : ℕ) : List ℕ := readPackedBytes 16 n v []

private def readLittleBytes : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, data => some (0, data)
  | _ + 1, [] => none
  | n + 1, byte :: data => do
    let (value, rest) ← readLittleBytes n data
    pure (byte + (value <<< 8), rest)

private def copyPacked (value size distance count : ℕ) : ℕ :=
  let chunk := value >>> (8 * (size - distance))
  let wholeBytes := count - count % distance
  let whole := chunk * (((1 <<< (8 * wholeBytes)) - 1) / ((1 <<< (8 * distance)) - 1))
  let remainder := chunk % (1 <<< (8 * (count % distance)))
  whole + (remainder <<< (8 * wholeBytes))

def expandPackedTokens : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | _, [], size, value => some (bytesFromNat size value)
  | 0, _ :: _, _, _ => none
  | fuel + 1, token :: data, size, value => do
    let (arg, rest) ← readVarNat 64 data
    if token = 0 then
      let (chunk, rest) ← readLittleBytes arg rest
      expandPackedTokens fuel rest (size + arg) (value + (chunk <<< (8 * size)))
    else if token = 1 && 0 < arg && arg ≤ size then
      let (count, rest) ← readVarNat 64 rest
      let chunk := copyPacked value size arg count
      expandPackedTokens fuel rest (size + count) (value + (chunk <<< (8 * size)))
    else none

def decodeInterval (bs : List ℕ) : Option (LiteralInterval × List ℕ) := do
  let (seed, rest) ← readLengthPrefixed bs
  let (growth, rest) ← readLengthPrefixed rest
  let (lo, rest) ← readVarNat 64 rest
  let (hi, rest) ← readVarNat 64 rest
  let (h, rest) ← readVarNat 64 rest
  let (c, rest) ← readVarNat 64 rest
  pure (⟨seed, growth, lo, hi, h, c⟩, rest)

def decodeSweepAction : List ℕ → Option (SweepAction × List ℕ)
  | [] => none
  | 0 :: rest => do
    let (i, rest) ← readVarNat 64 rest
    let (stop, rest) ← readVarNat 64 rest
    pure (.nonprimitive i stop, rest)
  | 1 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    let (cert, rest) ← decodeInterval rest
    pure (.interval stop cert, rest)
  | 2 :: rest => do
    let (stop, rest) ← readVarNat 64 rest
    pure (.composite stop, rest)
  | 3 :: rest => do
    let (ds, rest) ← readLengthPrefixed rest
    pure (.point ds, rest)
  | _ => none

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def minimumNeedsWitness (b : Box) : Bool := !minimumOk (fun _ => []) b

structure PointReplay where
  verify : Box → List ℕ → Option (List ℕ)
  sound : ∀ {b data tail}, verify b data = some tail → b.Closed

def PointReplay.ofDivisors (read : Box → List ℕ → Option (List ℕ × List ℕ)) : PointReplay where
  verify b data := do
    let (ds, tail) ← read b data
    if witnessOk (number b.minimum) (divisorSum b.minimum) ds then some tail else none
  sound := by
    intro b data tail h
    obtain ⟨⟨ds, tail'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · exact witnessOk_closes ‹_›
    · contradiction

def consumeMinimum (checkPoint : PointReplay) (b : Box) (data : List ℕ) : Option (List ℕ) :=
  if minimumNeedsWitness b then checkPoint.verify b data else some data

theorem consumeMinimum_closes
    {readPoint : PointReplay} {b : Box} {data tail : List ℕ}
    (hnd : 2 * number b.minimum ≤ divisorSum b.minimum)
    (h : consumeMinimum readPoint b data = some tail) : b.Closed := by
  unfold consumeMinimum minimumNeedsWitness at h
  split at h
  · exact readPoint.sound h
  · next hn =>
    have hm : minimumOk (fun _ => []) b = true := by simpa using hn
    exact minimumOk_closes hnd hm

def divisorOfRank (rank : ℕ) (xs : Coordinates) : ℕ :=
  let result := xs.reverse.foldl (fun (r, value) (p, e) =>
    (r / (e + 1), value * p ^ (r % (e + 1)))) (rank, 1)
  result.2

def rankDivisorList (fs : Coordinates) (gaps : List ℕ) : List ℕ :=
  let result := gaps.foldl (fun (previous, ds) gap =>
    let rank := previous + gap
    (rank, divisorOfRank (rank - 1) fs :: ds)) (0, [])
  sortDivisors 20 result.2

def decodeRankDivisors (fs : Coordinates) (bs : List ℕ) :
    Option (List ℕ × List ℕ) := do
  let (ds, rest) ← readLengthPrefixed bs
  pure (rankDivisorList fs ds, rest)

abbrev SweepReader := Box → ℕ → ℕ → List ℕ → Option (SweepAction × List ℕ)

structure SweepVerifier where
  run : Box → ℕ → ℕ → List ℕ → Option (ℕ × List ℕ)
  sound : ∀ {b first top data stop tail}, run b first top data = some (stop, tail) →
    HeadRangeClosed b.slots 0 first stop

def SweepVerifier.ofActions (reader : SweepReader) : SweepVerifier where
  run b first top data := do
    let (a, rest) ← reader b first top data
    if sweepActionOk b.slots first a then some (a.stop first, rest) else none
  sound := by
    intro b first top data stop tail h
    obtain ⟨⟨a, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · have he : a.stop first = stop := by simpa using congrArg (Option.map Prod.fst) h
      exact he ▸ sweepActionOk_closes ‹_›
    · contradiction

def consumeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, first, data => if stop ≤ first then some data else none
  | fuel + 1, first, data =>
    if stop ≤ first then none else do
      let (next, rest) ← readSweep.run b first stop data
      if first < next then
        consumeSweep readSweep b stop fuel next rest
      else none

theorem consumeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop fuel first : ℕ}
    {data tail : List ℕ} (h : consumeSweep readSweep b stop fuel first data = some tail) :
    HeadRangeClosed b.slots 0 first stop := by
  induction fuel generalizing first data with
  | zero =>
    simp only [consumeSweep] at h
    split at h
    · intro q hlo hhi
      omega
    · contradiction
  | succ fuel ih =>
    simp only [consumeSweep] at h
    split at h
    · contradiction
    · next hl =>
      obtain ⟨⟨next, rest⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact headRange_join (readSweep.sound ha) (ih h)
      · contradiction

def consumeWholeSweep (readSweep : SweepVerifier) (b : Box) (stop : ℕ) (data : List ℕ) : Option (List ℕ) := do
  let (count, rest) ← readVarNat 64 data
  match bestDeletionBound b.slots stop with
  | some (i, jump) =>
    if b.next < jump then
      if sweepActionOk b.slots b.next (.nonprimitive i jump) then
        consumeSweep readSweep b stop count jump rest
      else none
    else consumeSweep readSweep b stop count b.next rest
  | none => consumeSweep readSweep b stop count b.next rest

theorem consumeWholeSweep_closes {readSweep : SweepVerifier} {b : Box} {stop : ℕ} {data tail : List ℕ}
    (h : consumeWholeSweep readSweep b stop data = some tail) : HeadRangeClosed b.slots 0 b.next stop := by
  unfold consumeWholeSweep at h
  cases hd : readVarNat 64 data with
  | none => simp [hd] at h
  | some row =>
    obtain ⟨count, rest⟩ := row
    rw [hd] at h
    dsimp only at h
    split at h
    · next i jump heq =>
      split at h
      · split at h
        · exact headRange_join (sweepActionOk_closes (a := .nonprimitive i jump) ‹_›) (consumeSweep_closes h)
        · contradiction
      · exact consumeSweep_closes h
    · exact consumeSweep_closes h

structure BranchPruning where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.Closed

def BranchPruning.none : BranchPruning where
  verify _ data := some (false, data)
  sound := by
    intro _ _ _ h
    simp at h

inductive ClosedCuts : List Box → Prop
  | nil : ClosedCuts []
  | cons {b : Box} {bs : List Box} : b.Closed → ClosedCuts bs → ClosedCuts (b :: bs)

theorem ClosedCuts.closedOfMem {cuts : List Box} (hcuts : ClosedCuts cuts)
    {b : Box} (hb : b ∈ cuts) : b.Closed := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def boundedSweepEnd (B : ℕ) (b : Box) : ℕ :=
  min (nextThreshold b) (2 * (((B - 1) / number b.minimum + 1) / 2) + 1)

private theorem boundedSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier}
    (h : consumeWholeSweep readSweep b (boundedSweepEnd B b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  rcases b with ⟨ss, p, r⟩
  change r = 1 at hr
  subst r
  apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
  intro q hq hqhi hp hodd
  by_cases hcut : q < boundedSweepEnd B ⟨ss, p, 1⟩
  · exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hcut hp hodd) B
  · intro xs ys hm hv hlt _ _
    have hy : ys = [] := List.length_eq_zero_iff.mp hm.2.2
    have hx := Nat.le_of_dvd (number_pos (primeCoordinates_left hv).1) (minimum_dvd hm.1)
    have hmpos : 0 < number (ss.map Slot.minimum) := by
      have hvalid := minimum_valid hm.1 (primeCoordinates_left hv)
      simp only [List.map_append, List.map_cons, List.map_nil] at hvalid
      exact number_pos (primeCoordinates_left hvalid).1
    have hu : (B - 1) / number (ss.map Slot.minimum) < q := by
      unfold boundedSweepEnd at hcut
      change ¬ q < min (nextThreshold ⟨ss, p, 1⟩)
        (2 * (((B - 1) / number (ss.map Slot.minimum) + 1) / 2) + 1) at hcut
      omega
    have hsize := Nat.lt_mul_of_div_lt hu hmpos
    rw [Nat.mul_comm] at hsize
    dsimp only at hx
    rw [List.map_append] at hx
    change number (ss.map Slot.minimum ++ [(q, 1)]) ≤ number xs at hx
    rw [number_append, number_cons] at hx
    simp only [pow_one, show number [] = 1 from rfl, mul_one] at hx
    simp only [hy, List.append_nil] at hlt
    omega

private theorem thresholdSweep_closes {B : ℕ} {b : Box} {data tail : List ℕ}
    {readSweep : SweepVerifier} {limited : Bool}
    (h : consumeWholeSweep readSweep b
      (if limited then boundedSweepEnd B b else nextThreshold b) data = some tail)
    (hrest : ({b with next := nextThreshold b} : Box).ClosedBelow B)
    (hr : b.remaining = 1) : b.ClosedBelow B := by
  cases limited
  · rcases b with ⟨ss, p, r⟩
    change r = 1 at hr
    subst r
    apply closeBelow_jump_next (stop := nextThreshold ⟨ss, p, 1⟩) hrest
    intro q hq hqhi hp hodd
    exact closedBelow_of_closed (consumeWholeSweep_closes h q hq hqhi hp hodd) B
  · exact boundedSweep_closes h hrest hr

private theorem closeBelow_skip_composites {ss : List Slot} {B p r fuel : ℕ}
    (hodd : Odd p) (h : (⟨ss, firstAllowedOdd p fuel, r + 1⟩ : Box).ClosedBelow B) :
    (⟨ss, p, r + 1⟩ : Box).ClosedBelow B :=
  closeBelow_jump_next h fun _ hlo hhi hp hq =>
    (hhi.not_ge (firstAllowedOdd_le_prime hodd hq hp hlo fuel)).elim

private def normalizeSlots (fast : Bool) (B : ℕ) (b : Box) : Box :=
  if fast then freezeSizeSlots B b else b

private theorem normalizeSlots_closedBelow {B : ℕ} {b : Box} (fast : Bool)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : (normalizeSlots fast B b).ClosedBelow B) : b.ClosedBelow B := by
  cases fast
  · exact h
  · exact freezeSizeSlots_closes hlo hodd h

private def raiseAfterOddExclusion (b : Box) (i : ℕ) (s : Slot) : Box :=
  let step := if Even s.exponent then 2 else 1
  {b with slots := b.slots.set i {s with exponent := s.exponent + step}}

structure OddSplitReplay where
  verify : Box → List ℕ → Option (Option (ℕ × Slot) × List ℕ)
  sound : ∀ {b data i s rest B}, verify b data = some (some (i, s), rest) →
    (Even s.exponent → ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B) →
    (raiseAfterOddExclusion b i s).ClosedBelow B → b.ClosedBelow B

def OddSplitReplay.none : OddSplitReplay where
  verify _ data := some (Option.none, data)
  sound := by
    intro _ _ _ _ _ _ h
    simp at h

structure BoundedBranchPruning (B : ℕ) where
  verify : Box → List ℕ → Option (Bool × List ℕ)
  sound : ∀ {b data tail}, verify b data = some (true, tail) → b.ClosedBelow B

def replayWithSizeLimit (limited fast : Bool) (B : ℕ) (readPoint : PointReplay) (readSweep : SweepVerifier)
    (prune : BoundedBranchPruning B) (oddSplit : OddSplitReplay)
    (cut : Box → Bool) : ℕ → Box → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, b, data =>
    if cut b then some data
    else if limited && decide (B ≤ number b.minimum * (tailPrimeFloor b.next b.remaining).prod) then some data
    else if (limited && fast) && exponentCapOk B b then some data
    else
      let b := normalizeSlots (limited && fast) B b
      match (if !limited || fast then none else sizeFixedSlot B b) with
      | some (i, s) =>
        replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
          {b with slots := b.slots.set i {s with fixed := true}} data
      | none =>
        if rankedUpperNum b ≤ 2 * rankedUpperDen b then some data
        else do
          let (closed, data) ← prune.verify b data
          if closed then some data
          else do
            let (split, data) ← oddSplit.verify b data
            match split with
            | some (i, s) => do
              let data ← (if Even s.exponent then
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                else some data)
              replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                (raiseAfterOddExclusion b i s) data
            | none =>
              if 2 * number b.minimum ≤ divisorSum b.minimum then consumeMinimum readPoint b data
              else if 0 < b.remaining && b.next < nextThreshold b then
                (if b.remaining = 1 then consumeWholeSweep readSweep b
                    (if limited then boundedSweepEnd B b else nextThreshold b) data
                  else some data).bind
                  (replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel {b with next := nextThreshold b})
              else match (chooseWideSlot b).bind (fun i => b.slots[i]?.map (fun s => (i, s))) with
              | some (i, s) => do
                if s.fixed then none else
                  let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with fixed := true}} data
                  replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                    {b with slots := b.slots.set i {s with exponent := s.exponent + 1}} data
              | none =>
                match b.remaining with
                | 0 => none
                | r + 1 =>
                  let q := firstAllowedOdd b.next 32
                  if b.next < q then
                    replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel ⟨b.slots, q, r + 1⟩ data
                  else do
                    let data ← replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                      ⟨b.slots, b.next + 2, r + 1⟩ data
                    if mayBeOddPrime b.next then
                      replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel
                        ⟨b.slots ++ [⟨b.next, 1, false⟩], b.next + 2, r⟩ data
                    else some data

theorem replayWithSizeLimit_closes
    {limited fast : Bool} {B : ℕ} {readPoint : PointReplay} {readSweep : SweepVerifier}
    {prune : BoundedBranchPruning B}
    {oddSplit : OddSplitReplay} {cut : Box → Bool} {fuel : ℕ} {b : Box} {data tail : List ℕ}
    (hcut : ∀ box, cut box = true → box.ClosedBelow B)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : replayWithSizeLimit limited fast B readPoint readSweep prune oddSplit cut fuel b data = some tail) :
    b.ClosedBelow B := by
  induction fuel generalizing b data tail with
  | zero => contradiction
  | succ fuel ih =>
    rw [replayWithSizeLimit] at h
    split at h
    · exact hcut b ‹_›
    split at h
    · exact closeBelow_of_ranked_minimum_ge hodd (of_decide_eq_true (Bool.and_eq_true_iff.mp ‹_›).2)
    split at h
    · exact exponentCapOk_closes hlo hodd ((Bool.and_eq_true_iff.mp ‹_›).2)
    apply normalizeSlots_closedBelow (limited && fast) hlo hodd
    have hlo' : 1 < (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hlo
    have hodd' : Odd (normalizeSlots (limited && fast) B b).next := by
      cases limited <;> cases fast <;> simpa [normalizeSlots, freezeSizeSlots] using hodd
    dsimp only at h
    generalize hbox : normalizeSlots (limited && fast) B b = normalized at h ⊢
    rw [hbox] at hlo' hodd'
    clear hlo hodd
    rename_i h_cut h_min h_cap
    clear h_cut h_min h_cap hbox b
    have hlo := hlo'
    have hodd := hodd'
    clear hlo' hodd'
    split at h
    · next i s hsize =>
      have hsize' : sizeFixedSlot B normalized = some (i, s) := by cases limited <;> cases fast <;> simp_all
      exact sizeFixedSlot_closes hsize' hodd (ih hlo hodd h)
    · split at h
      · exact closedBelow_of_closed (close_of_ranked_upper hlo hodd ‹_›) B
      obtain ⟨⟨closed, input⟩, hprune, h⟩ := Option.bind_eq_some_iff.mp h
      cases closed
      · simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨⟨split, rest⟩, hsplit, h⟩ := Option.bind_eq_some_iff.mp h
        cases split with
        | some row =>
          obtain ⟨i, s⟩ := row
          dsimp only at h
          obtain ⟨mid, hfixed, hraise⟩ := Option.bind_eq_some_iff.mp h
          apply oddSplit.sound hsplit _ (ih hlo hodd hraise)
          intro heven
          rw [if_pos heven] at hfixed
          exact ih hlo hodd hfixed
        | none =>
          dsimp only at h
          split at h
          · exact closedBelow_of_closed (consumeMinimum_closes ‹_› h) B
          next hnondef =>
            split at h
            next hguard =>
              obtain ⟨hr, hnext⟩ : 0 < normalized.remaining ∧ normalized.next < nextThreshold normalized := by simpa using hguard
              obtain ⟨mid, hmid, hend⟩ := Option.bind_eq_some_iff.mp h
              have hskip := ih (hlo.trans hnext) (nextThreshold_odd _) hend
              rcases normalized with ⟨ss, p, r⟩
              cases r with
              | zero => exact (Nat.lt_irrefl 0 hr).elim
              | succ r =>
                cases r with
                | zero => exact thresholdSweep_closes (limited := limited) (by simpa using hmid) hskip rfl
                | succ r =>
                  apply closeBelow_jump_next hskip
                  intro q _ hq _ ho
                  apply closedBelow_of_closed _ B
                  apply close_nondeficient_squarefree_prefix (by omega)
                  have hnd : divisorSum (ss.map Slot.minimum) <
                      2 * number (ss.map Slot.minimum) := Nat.lt_of_not_ge hnondef
                  have hu := threshold_odd_product_le ho hq hnd
                  have hbase := Nat.mul_le_mul_right q
                    (show 2 * number (ss.map Slot.minimum) ≤
                      2 * number (ss.map Slot.minimum) - divisorSum (ss.map Slot.minimum) +
                        divisorSum (ss.map Slot.minimum) by omega)
                  rw [Nat.add_mul] at hbase
                  rw [Nat.mul_add, Nat.mul_one]
                  exact le_trans hbase (Nat.add_le_add_right hu _)
            next =>
              split at h
              next i s hs =>
                have hi : normalized.slots[i]? = some s := by
                  obtain ⟨j, _, hj⟩ := Option.bind_eq_some_iff.mp hs
                  cases hg : normalized.slots[j]? <;> simp_all
                split at h
                · contradiction
                · have hf : s.fixed = false := by simp_all
                  obtain ⟨mid, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
                  exact closeBelow_split_slot hi hf (ih hlo hodd h₁) (ih hlo hodd h₂)
              next =>
                rcases normalized with ⟨ss, p, r⟩
                cases r with
                | zero => contradiction
                | succ r =>
                  dsimp only at h
                  split at h
                  · exact closeBelow_skip_composites hodd
                      (ih (hlo.trans_le (firstAllowedOdd_ge _ _)) (firstAllowedOdd_odd hodd _) h)
                  · obtain ⟨mid, hskip, htake⟩ := Option.bind_eq_some_iff.mp h
                    have hodd' : Odd (p + 2) := by
                      obtain ⟨k, hk⟩ := hodd
                      exact ⟨k + 1, by dsimp at hk; omega⟩
                    have hlo' : 1 < p + 2 := by dsimp at hlo; omega
                    apply closeBelow_split_next hodd (ih hlo' hodd' hskip)
                    intro hp
                    exact ih hlo' hodd' (by simpa only [if_pos (mayBeOddPrime_of_prime hp)] using htake)
      · exact prune.sound hprune

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

instance (n g : ℕ) : Decidable (GapUpTo n g) := by
  unfold GapUpTo
  infer_instance

private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

def lowModulusOk (ds : List ℕ) (C M : ℕ) : Bool :=
  let bits := subsetBits ds
  (List.range C).all (fun i => !(decide (M ∣ i)) || bits.testBit i)

theorem lowModulusOk_sound {ds : List ℕ} {C M : ℕ} (hn : ds.Nodup)
    (h : lowModulusOk ds C M = true) : ∀ i < C, M ∣ i → HasSubsetSum ds.toFinset i := by
  intro i hi hd
  simp only [lowModulusOk, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact testBit_subsetBits hn ((h i hi).resolve_left fun hno => hno hd)

theorem pseudoperfect_of_central_and_modulus {n C M : ℕ}
    (hA : n.Abundant) (hc : C ≤ n)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hsmall : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x)
    (hm : M ∣ 2 * n) (hs : M ∣ ∑ d ∈ n.divisors, d) : n.Pseudoperfect := by
  let T := ∑ d ∈ n.properDivisors, d
  let excess := T - n
  have ha : n < T := hA
  have heq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  change (∑ d ∈ n.divisors, d) = T + n at heq
  have hdvd : M ∣ excess := by
    have hd := Nat.dvd_sub hs hm
    rwa [heq, show T + n - 2 * n = excess by dsimp [excess]; omega] at hd
  have hwitness : HasSubsetSum n.properDivisors excess := by
    by_cases h : excess < C
    · exact hsmall excess h hdvd
    · exact hcover excess (by omega) (by dsimp [excess]; omega : excess ≤ T - C)
  obtain ⟨t, ht, hsum⟩ := hwitness
  refine ⟨hA.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ v ∈ n.properDivisors \ t, v) + (∑ v ∈ t, v) = T at hdiff
  dsimp [excess] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

theorem cover_mul_existing_prime_factors {u k C G : ℕ} (hu : 0 < u) (hk : 0 < k)
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hcovered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hlow : DenseLowSums u.properDivisors C G)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ k →
      q ∣ u ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] u).divisors, d) + 1) :
    Covered (u * k).properDivisors C ((∑ d ∈ (u * k).properDivisors, d) - C) := by
  revert hk hprimes
  induction k using induction_on_primes with
  | zero => omega
  | one =>
    intro _ _
    simpa using hcovered
  | prime_mul q k hq ih =>
    intro hkq hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hkq
    have hcov := ih hk (fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q))
    let n := u * k
    have hn : 0 < n := Nat.mul_pos hu hk
    have hun : u ∣ n := dvd_mul_right u k
    have hsub := properDivisorSubsetOfDvd hn hun
    have hgap : GapUpTo n G :=
      gapUpTo_of_central_and_low hG (hC.trans (Finset.sum_le_sum_of_subset hsub))
        hcov (hlow.mono hsub)
    obtain ⟨hqu, hbound⟩ := hprimes q hq (dvd_mul_right q k)
    let v := ordCompl[q] n
    have hv : 0 < v := Nat.ordCompl_pos q hn.ne'
    have hqv : ¬ q ∣ v := hq.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hq hn.ne')
    have hqn : q ∣ n := dvd_mul_of_dvd_left hqu k
    have ha : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.ne' hqn
    have hvn : v * q ^ n.factorization q = n :=
      (mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self n q)
    have hsubv : (ordCompl[q] u).divisors ⊆ v.divisors :=
      Nat.divisors_subset_of_dvd hv.ne' (Nat.ordCompl_dvd_ordCompl_of_dvd hun q)
    have hbudget : q * G + 2 * C ≤ (∑ d ∈ v.divisors, d) + 1 :=
      hbound.trans (Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsubv) 1)
    have hlift := cover_raise_existing_prime (C := C) (G := G) hv hq hqv ha
      (by simpa only [hvn] using hgap) (by simpa only [hvn] using hcov) hbudget
    simpa only [hvn, n, Nat.mul_assoc, mul_comm k q] using hlift

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem freshPrime_deficiency_lt {u s t r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hs : s ≤ 2 * u)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u := by
  have huq : (0 : ℚ) < u := by exact_mod_cast hu
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have htq0 : (0 : ℚ) < t := zero_lt_one.trans htq
  have hz : (0 : ℚ) < ((t : ℚ) - 1) / t := div_pos (sub_pos.mpr htq) htq0
  have hrecip : ((t : ℚ) / ((t : ℚ) - 1)) ^ r =
      ((((t : ℚ) - 1) / t) ^ r)⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hrecip, ← div_eq_mul_inv, lt_div_iff₀ (pow_pos hz r)] at hratio
  have hzsub : ((t : ℚ) - 1) / t - 1 = -(1 / (t : ℚ)) := by
    rw [sub_div, div_self htq0.ne', sub_sub_cancel_left]
  have hbern := one_add_mul_sub_le_pow ((by norm_num : (-1 : ℚ) ≤ 0).trans hz.le) r
  rw [hzsub, mul_neg, ← sub_eq_add_neg, mul_one_div] at hbern
  have hmul := mul_lt_mul_of_pos_right
    ((lt_div_iff₀ huq).mp ((mul_le_mul_of_nonneg_left hbern (by norm_num : (0 : ℚ) ≤ 2)).trans_lt
      hratio)) htq0
  have hclear : 2 * (1 - (r : ℚ) / t) * (u : ℚ) * (t : ℚ) =
      2 * (u : ℚ) * (t : ℚ) - 2 * (r : ℚ) * (u : ℚ) := by
    calc
      _ = 2 * (u : ℚ) * ((1 - (r : ℚ) / t) * (t : ℚ)) := by ring
      _ = _ := by rw [sub_mul, one_mul, div_mul_cancel₀ _ htq0.ne']; ring
  rw [hclear] at hmul
  have hq : (2 * (u : ℚ) - s) * (t : ℚ) < 2 * (r : ℚ) * (u : ℚ) := by
    nlinarith only [hmul]
  exact_mod_cast (show (((2 * u - s : ℕ) : ℚ) * (t : ℚ)) < 2 * (r : ℚ) * (u : ℚ) by
    simpa only [Nat.cast_sub hs, Nat.cast_mul, Nat.cast_ofNat] using hq)

theorem freshPrimeBudget_of_ratio {u s t P r : ℕ} (hu : 0 < u) (ht : 1 < t)
    (hus : u ≤ s) (hs : s ≤ 2 * u) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < ((s : ℚ) / u) * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - s) * t < 2 * r * u ∧ (P - 2 * r) * u < P * (s - u) := by
  have htbudget := freshPrime_deficiency_lt hu ht hs hratio
  have hPbudget := (Nat.mul_le_mul_left (2 * u - s) hPt).trans_lt htbudget
  have hsum : 2 * u - s + (s - u) = u := by omega
  have h₁ := congrArg (fun n : ℕ => P * n) hsum
  have h₂ := congrArg (fun n : ℕ => n * u) (Nat.sub_add_cancel hP)
  simp only [Nat.mul_add, Nat.add_mul] at h₁ h₂
  rw [Nat.mul_comm (2 * u - s) P] at hPbudget
  exact ⟨htbudget, by omega⟩

theorem freshPrimeBudget {u t P r : ℕ} (hu : 0 < u) (hdef : u.Deficient)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hratio : 2 < u.abundancyIndex * ((t : ℚ) / ((t : ℚ) - 1)) ^ r) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hsum : (∑ d ∈ u.divisors, d) = (∑ d ∈ u.properDivisors, d) + u :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hus : u ≤ ∑ d ∈ u.divisors, d := by omega
  have hs : (∑ d ∈ u.divisors, d) ≤ 2 * u := by
    unfold Nat.Deficient at hdef
    omega
  have h := freshPrimeBudget_of_ratio hu ht hus hs hP hPt hratio
  simpa only [hsum, Nat.add_sub_cancel_right] using h

theorem abundancyIndex_le_pow_of_fresh_primes {v t r : ℕ} (hv : 0 < v) (ht : 1 < t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    v.abundancyIndex ≤ ((t : ℚ) / ((t : ℚ) - 1)) ^ r := by
  let localIndex (p : ℕ) : ℚ :=
    (∑ i ∈ Finset.range (v.factorization p + 1), (p : ℚ) ^ i) /
      (p : ℚ) ^ v.factorization p
  have hindex : v.abundancyIndex = ∏ p ∈ v.primeFactors, localIndex p := by
    have hsigma := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
      (k := 1) hv.ne'
    rw [ArithmeticFunction.sigma_one_apply] at hsigma
    simp only [mul_one] at hsigma
    rw [Nat.abundancyIndex, hsigma]
    conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hv.ne']
    simp only [localIndex, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]
  have htq : (1 : ℚ) < t := by exact_mod_cast ht
  have hone : (1 : ℚ) ≤ (t : ℚ) / ((t : ℚ) - 1) := by
    exact (one_le_div (sub_pos.mpr htq)).mpr (by linarith)
  rw [hindex]
  refine (Finset.prod_le_prod (g := fun _ => (t : ℚ) / ((t : ℚ) - 1))
    (fun p _ => ?_) (fun p hp => ?_)).trans ?_
  · unfold localIndex
    exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Nat.cast_nonneg p) _)
      (pow_nonneg (Nat.cast_nonneg p) _)
  · have hpq : (t : ℚ) ≤ p := by exact_mod_cast hmin p hp
    have hpq1 := htq.trans_le hpq
    calc
      localIndex p ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        unfold localIndex
        rw [div_le_div_iff₀ (pow_pos (show (0 : ℚ) < p by linarith) _) (sub_pos.mpr hpq1),
          geom_sum_mul, pow_succ]
        linarith
      _ ≤ (t : ℚ) / ((t : ℚ) - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr hpq1) (sub_pos.mpr htq)]
        nlinarith
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ hone hcard

theorem freshPrimeBudget_of_coprime_completion {u v t P r : ℕ}
    (hdef : u.Deficient) (hcop : u.Coprime v) (habund : (u * v).Abundant)
    (ht : 1 < t) (hP : 2 * r ≤ P) (hPt : P ≤ t)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ p ∈ v.primeFactors, t ≤ p) :
    (2 * u - ∑ d ∈ u.divisors, d) * t < 2 * r * u ∧
      (P - 2 * r) * u < P * (∑ d ∈ u.properDivisors, d) := by
  have hu := Nat.pos_of_mul_pos_right habund.pos
  have hv := Nat.pos_of_mul_pos_left habund.pos
  have hidx := Nat.abundant_iff_two_lt_abundancyIndex.mp habund
  have hmul : (u * v).abundancyIndex = u.abundancyIndex * v.abundancyIndex := by
    simp only [Nat.abundancyIndex, hcop.sum_divisors_mul, Nat.cast_mul, div_mul_div_comm]
  rw [hmul] at hidx
  have huindex : 0 ≤ u.abundancyIndex := by unfold Nat.abundancyIndex; positivity
  exact freshPrimeBudget hu hdef ht hP hPt
    (hidx.trans_le (mul_le_mul_of_nonneg_left
      (abundancyIndex_le_pow_of_fresh_primes hv ht hcard hmin) huindex))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem coprime_coordinateProduct {p : ℕ} {xs : Coordinates} (hp : p.Prime)
    (hv : ∀ x ∈ xs, x.1.Prime) (hf : ∀ x ∈ xs, p ≠ x.1) : p.Coprime (number xs) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  rw [← pow_one p]
  exact Nat.coprime_pow_primes _ _ hp (hv x hx) (hf x hx)

theorem erase_coordinate {fs : Coordinates} {p e : ℕ}
    (hv : PrimeCoordinates fs) (hm : (p, e) ∈ fs) :
    let rest := fs.erase (p, e)
    PrimeCoordinates rest ∧ p.Prime ∧ ¬p ∣ number rest ∧ number fs = number rest * p ^ e := by
  intro rest
  have hrest : PrimeCoordinates rest :=
    ⟨fun x hx => hv.1 x (List.erase_subset hx), hv.2.erase (p, e)⟩
  have hp := hv.1 (p, e) hm
  have hpw : (fs.map Prod.fst).Pairwise (· ≠ ·) :=
    List.pairwise_map.mpr (hv.2.imp fun h => Nat.ne_of_lt h)
  have hperm := List.perm_cons_erase hm
  have hn : p ∉ rest.map Prod.fst := by
    have hd := (hperm.map Prod.fst).nodup_iff.mp hpw
    exact (List.nodup_cons.mp hd).1
  have hfresh (x : ℕ × ℕ) (hx : x ∈ rest) : p ≠ x.1 := by
    intro he
    apply hn
    rw [he]
    exact List.mem_map_of_mem hx
  refine ⟨hrest, hp, hp.coprime_iff_not_dvd.mp (coprime_coordinateProduct hp hrest.1 hfresh), ?_⟩
  have hnum := (hperm.map (fun x => x.1 ^ x.2)).prod_nat
  simpa [number, Nat.mul_comm] using hnum

theorem cover_proper_central {n lo hi : ℕ}
    (h : Covered n.properDivisors lo hi) (hlo : lo ≤ hi)
    (hhi : hi ≤ ∑ d ∈ n.properDivisors, d)
    (hmid : (∑ d ∈ n.properDivisors, d) / 2 ≤ hi) :
    Covered n.properDivisors lo ((∑ d ∈ n.properDivisors, d) - lo) := by
  intro x hx hy
  by_cases hx' : x ≤ hi
  · exact h x hx hx'
  · exact subsetSumIntervalReflect h hlo hhi x (by omega) hy

structure CentralCoverData where
  seed : List ℕ
  growth : List ℕ
  low : ℕ
  seedHigh : ℕ

def CentralCoverData.ok (data : CentralCoverData) (n total : ℕ) : Bool :=
  let high := data.seedHigh + data.growth.sum
  divisorListOk n (data.seed ++ data.growth) &&
    bitIntervalOk data.seed data.low data.seedHigh &&
    growIntervalOk data.low data.seedHigh data.growth &&
    decide (data.low ≤ high ∧ high ≤ total ∧ total / 2 ≤ high)

theorem CentralCoverData.sound {data : CentralCoverData} {n total : ℕ}
    (hsum : ∑ d ∈ n.properDivisors, d = total) (h : data.ok n total = true) :
    Covered n.properDivisors data.low (total - data.low) := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [← hsum]
  exact cover_proper_central (cover_of_validated_growth h.1.1.1 h.1.1.2 h.1.2)
    h.2.1 (hsum.symm ▸ h.2.2.1) (hsum.symm ▸ h.2.2.2)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem affine_mul_bound_of_le {base u a b c : ℕ}
    (hbase : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hbase).mp (le_trans (Nat.le_add_right _ _) h)
  have hd := Nat.mul_le_mul_left (b - a) hu
  have hb := Nat.sub_add_cancel hab
  have hb₁ := congrArg (· * base) hb
  have hb₂ := congrArg (· * u) hb
  rw [Nat.add_mul] at hb₁ hb₂
  omega

def FreshIntervalBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * G * Z + M * K ≤ M * R ∧ Z + K ≤ (P + 1) * R

instance (base P r C G M : ℕ) : Decidable (FreshIntervalBudget base P r C G M) := by
  unfold FreshIntervalBudget
  infer_instance

theorem FreshIntervalBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshIntervalBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  let delta := 2 * u - ∑ d ∈ u.divisors, d
  let k := 2 * C - 1
  have hu := hbase.trans_le hle
  have hp0 : 0 < P := Nat.zero_le _ |>.trans_lt hP
  have hT : T < u := hdef
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
  have hdelta : 0 < delta := by dsimp [delta, T] at *; omega
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle := Nat.le_of_dvd hdelta hM
  have ⟨hpbound, hTbound⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  change delta * p < 2 * r * u at hpbound
  change (P - 2 * r) * u < P * T at hTbound
  have ha₁ : (2 * r * G * P) * u + M * (k * P) ≤ (M * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.1
  have hb₁ : p * G + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hM0 hp0)).mp
    calc
      (p * G + k) * (M * P) ≤ (2 * r * G * P) * u + M * (k * P) := by
        have hm := Nat.mul_le_mul_right (G * P)
          ((Nat.mul_le_mul_right p hMle).trans hpbound.le)
        rw [Nat.add_mul]
        apply Nat.add_le_add
        · simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hm
        · exact le_of_eq (by ac_rfl)
      _ ≤ (M * (P - 2 * r)) * u := ha₁
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left M hTbound.le
  have ha₂ : P * u + k * P ≤ ((P + 1) * (P - 2 * r)) * u := by
    apply affine_mul_bound_of_le hbase hle
    simpa only [FreshIntervalBudget, k, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbudget.2
  have hb₂ : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hp0).mp
    calc
      (u + k) * P = P * u + k * P := by rw [Nat.add_mul, mul_comm u P]
      _ ≤ ((P + 1) * (P - 2 * r)) * u := ha₂
      _ ≤ ((P + 1) * T) * P := by
        simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
          Nat.mul_le_mul_left (P + 1) hTbound.le
      _ ≤ ((p + 1) * T) * P := by
        exact Nat.mul_le_mul_right P (Nat.mul_le_mul_right T (Nat.succ_le_succ hPt))
  have ha := cover_raise_coprime_prime_power_add (a := 0) hu hp hpu hC
    (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
  simp only [pow_zero, mul_one, zero_add, pow_one] at ha
  refine ha hcover (by dsimp [k] at hb₁; omega) ?_ a
  change u + 2 * C ≤ T + p * T + 1
  rw [Nat.add_mul, Nat.one_mul] at hb₂
  dsimp [k] at hb₂
  omega

theorem coordinatePrime_dvd_exists {p : ℕ} {ys : Coordinates} (hp : p.Prime)
    (hvalid : ∀ x ∈ ys, x.1.Prime) (hd : p ∣ number ys) : ∃ x ∈ ys, x.1 = p := by
  induction ys with
  | nil =>
    have h := Nat.dvd_one.mp (show p ∣ 1 by simpa [number] using hd)
    exact (hp.ne_one h).elim
  | cons y ys ih =>
    rw [number_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime (hvalid y (by simp))).mp (hp.dvd_of_dvd_pow h) with h | h
      · exact (hp.ne_one h).elim
      · exact ⟨y, by simp, h.symm⟩
    · obtain ⟨q, hq, he⟩ := ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) h
      exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

theorem primeFactors_card_number_le {ys : Coordinates} (hv : ∀ x ∈ ys, x.1.Prime) :
    (number ys).primeFactors.card ≤ ys.length := by
  have hsub : (number ys).primeFactors ⊆ (ys.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨x, hx, he⟩ := coordinatePrime_dvd_exists
      (Nat.prime_of_mem_primeFactors hp) hv (Nat.dvd_of_mem_primeFactors hp)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, he⟩)
  exact (card_le_card hsub).trans (by simpa using List.toFinset_card_le (ys.map Prod.fst))

theorem properDivisors_subset_of_dvd {u v : ℕ} (hv : 0 < v) (huv : u ∣ v) :
    u.properDivisors ⊆ v.properDivisors := by
  intro d h
  obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp h
  exact Nat.mem_properDivisors.mpr ⟨hd.trans huv, hlt.trans_le (Nat.le_of_dvd hv huv)⟩

private theorem tailFits_mono_start {xs : Coordinates} {p q : ℕ} (hle : p ≤ q)
    (h : TailFits q xs) : TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    obtain ⟨u, e⟩ := x
    exact ⟨hle.trans h.1, h.2⟩

theorem cover_fresh_tail_with_lift {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hG : 0 < G)
    (lift : ∀ {x v p a}, base ≤ x → P ≤ p → p.Prime → ¬ p ∣ x → x.Deficient →
      x.Coprime v → (x * v).Abundant → v.primeFactors.card ≤ r →
      (∀ q ∈ v.primeFactors, p ≤ q) → M ∣ (2 * x - ∑ d ∈ x.divisors, d) →
      GapUpTo x G →
      Covered x.properDivisors C ((∑ d ∈ x.properDivisors, d) - C) →
      Covered (x * p ^ a).properDivisors C ((∑ d ∈ (x * p ^ a).properDivisors, d) - C))
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
  induction ys generalizing u with
  | nil => simpa [number] using hcover
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    obtain ⟨hPt, _, hp, _, he, htail'⟩ := htail
    have hu : 0 < u := hbase.trans_le hbu
    have hv' : PrimeCoordinates ys :=
      ⟨fun x hx => hv.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp hv.2).2⟩
    have he' : 1 ≤ e := by omega
    have hnum : 1 < number ((p, e) :: ys) := by
      rw [number_cons]
      have hw : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos he'
      exact (hp.one_lt.trans_le hw).trans_le (Nat.le_mul_of_pos_right _ (number_pos hv'.1))
    have hdef : u.Deficient := hprim u (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hnum hu⟩)
    have hM := Nat.dvd_sub h2u hsigma
    have hpmin (q : ℕ) (hq : q ∈ (number ((p, e) :: ys)).primeFactors) : p ≤ q := by
      obtain ⟨x, hx, hxe⟩ := coordinatePrime_dvd_exists (Nat.prime_of_mem_primeFactors hq)
        hv.1 (Nat.dvd_of_mem_primeFactors hq)
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hxe.symm ▸ le_rfl
      · exact hxe ▸ ((List.pairwise_cons.mp hv.2).1 x hx).le
    have hpu : u.Coprime p := by
      apply hcop.of_dvd_right
      rw [number_cons]
      exact (dvd_pow_self p (by omega : e ≠ 0)).trans (dvd_mul_right _ _)
    have hc : Covered (u * p ^ e).properDivisors C
        ((∑ d ∈ (u * p ^ e).properDivisors, d) - C) :=
      lift hbu hPt hp (hp.coprime_iff_not_dvd.mp hpu.symm) hdef
        hcop hA ((primeFactors_card_number_le hv.1).trans hr) hpmin hM
        (gapUpTo_of_central_and_low hG hCT hcover hlow) hcover
    let u' := u * p ^ e
    have hu' : 0 < u' := Nat.mul_pos hu (pow_pos hp.pos _)
    have hdiv : u ∣ u' := dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd hu' hdiv
    have heq : u * number ((p, e) :: ys) = u' * number ys := by
      rw [number_cons, Nat.mul_assoc]
    rw [heq] at hA hprim ⊢
    apply ih (hbu.trans (Nat.le_of_dvd hu' hdiv)) hv' _ _ _ hA hprim _ _
      (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub) hc
    · exact tailFits_mono_start (show P ≤ p + 2 by omega) htail'
    · exact (Nat.le_succ _).trans hr
    · apply Nat.Coprime.mul_left
      · apply hcop.of_dvd_right
        rw [number_cons]
        exact dvd_mul_left _ _
      · apply Nat.Coprime.pow_left
        exact coprime_coordinateProduct hp hv'.1
          (fun x hx => ((List.pairwise_cons.mp hv.2).1 x hx).ne)
    · change M ∣ ∑ d ∈ (u * p ^ e).divisors, d
      rw [(hpu.pow_right e).sum_divisors_mul]
      exact hsigma.trans (dvd_mul_right _ _)
    · exact h2u.trans (by dsimp [u']; rw [← Nat.mul_assoc]; exact dvd_mul_right _ _)

theorem cover_fresh_tail {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshIntervalBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private def properSum (n : ℕ) : ℕ := ∑ d ∈ n.properDivisors, d

private theorem sumDivisors_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    (∑ d ∈ (u * q ^ a).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1), q ^ j := by
  rw [((hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right a).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hq]

private theorem properSum_fresh_pow_step {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) :
    properSum (u * q ^ (a + 1)) = properSum (u * q ^ a) + q ^ (a + 1) * properSum u +
      u * q ^ a := by
  have h := calc
    (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
        (∑ d ∈ u.divisors, d) * ∑ j ∈ range (a + 1 + 1), q ^ j :=
      sumDivisors_fresh_pow hq hqu (a + 1)
    _ = (∑ d ∈ (u * q ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * q ^ (a + 1) := by
      rw [sum_range_succ, Nat.mul_add, sumDivisors_fresh_pow hq hqu a]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  unfold properSum
  omega

private theorem properSum_scale_le_fresh_pow {u q : ℕ} (hq : q.Prime) (hqu : ¬ q ∣ u)
    (a : ℕ) : q * properSum (u * q ^ a) ≤ properSum (u * q ^ (a + 1)) := by
  have h : (∑ d ∈ (u * q ^ (a + 1)).divisors, d) =
      q * (∑ d ∈ (u * q ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_fresh_pow hq hqu (a + 1), sumDivisors_fresh_pow hq hqu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hscale : u * q ^ (a + 1) = q * (u * q ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * q ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hscale]
  unfold properSum
  omega

private theorem cover_raise_fresh_pow_alternate {u q a C G : ℕ} {ds : List ℕ}
    (hu : 1 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors.erase 1) (hgap : PrefixGapBound (G + 1) ds) :
    let m := u * q ^ a
    let v := q ^ (a + 1)
    let T := properSum m
    Covered m.properDivisors C (T - C) →
      v + 2 * C ≤ T + 1 →
      m + 2 * C ≤ T + v + 1 →
      v * G + 2 * C ≤ T + m + 1 →
      Covered (u * q ^ (a + 1)).properDivisors C (properSum (u * q ^ (a + 1)) - C) := by
  intro m v T hcover hfirst hsecond hthird
  let n := u * q ^ (a + 1)
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hq.pos _
  have hm : 0 < m := Nat.mul_pos (Nat.zero_lt_one.trans hu) (pow_pos hq.pos _)
  have hn : n = m * q := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro h
    apply hqu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm q, mul_comm u] using h
  have hvm : v ≠ m := fun he => hvnot (he ▸ dvd_rfl)
  have hvfresh : v ∉ m.properDivisors := fun h => hvnot (Nat.mem_properDivisors.mp h).1
  have hmfresh : m ∉ insert v m.properDivisors := by
    intro h
    rcases Finset.mem_insert.mp h with he | hm'
    · exact hvm he.symm
    · exact Nat.self_notMem_properDivisors hm'
  have hcover₁ := subsetSumIntervalInsert hvfresh hcover (by omega : C + v ≤ T - C + 1)
  have hcover₂ := subsetSumIntervalInsert hmfresh hcover₁ (by omega : C + m ≤ T - C + v + 1)
  have hinterval : Covered (insert m (insert v m.properDivisors)) C (T + v + m - C) := by
    rwa [show T + v + m - C = T - C + v + m by omega]
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, e ≠ 1 ∧ d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hei := Finset.mem_erase.mp (hds ▸ List.mem_toFinset.mpr he)
    exact ⟨e, hei.2, hei.1, heq.symm⟩
  have hdisjoint : Disjoint (insert m (insert v m.properDivisors)) ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, he, rfl⟩ := hval hd'
    rcases Finset.mem_insert.mp hd with hm' | hd
    · exact hvnot ⟨e, hm'.symm⟩
    rcases Finset.mem_insert.mp hd with hv' | hd
    · apply he
      apply mul_left_cancel₀ hv.ne'
      simpa only [mul_one] using hv'
    · exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hwidth : v * (G + 1) + 2 * C ≤ T + v + m + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfinal := cover_of_fresh_prefixGapBound hinterval hws hdisjoint (hgap.scale v) hwidth
  have hsub : insert m (insert v m.properDivisors) ∪ ws.toFinset ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m q
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · refine Nat.mem_properDivisors.mpr ⟨dvd_mul_left v u, ?_⟩
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hu hv
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hdvd.trans hmdvd, hlt.trans hmlt⟩
    · obtain ⟨e, he, _, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu⟩
  have hsum : ds.sum + 1 = properSum u := by
    rw [← sum_toFinset_of_nodup hnd, hds]
    exact Finset.sum_erase_add _ (fun d => d) hone
  have hscaled : ws.sum = v * ds.sum := by
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have htotal : properSum n = T + v + m + ws.sum := by
    rw [show properSum n = T + v * properSum u + m from properSum_fresh_pow_step hq hqu a,
      ← hsum, hscaled, Nat.mul_add, Nat.mul_one]
    ac_rfl
  change Covered n.properDivisors C (properSum n - C)
  rw [htotal]
  exact cover_mono hsub hfinal

theorem cover_coprime_prime_power_alternate {u q C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (hC : 0 < C)
    (hgap : GapUpTo u G) :
    let T := ∑ d ∈ u.properDivisors, d
    Covered u.properDivisors C (T - C) →
    q + 2 * C ≤ T + 1 →
    u + 2 * C ≤ T + q + 1 →
    q * G + 2 * C ≤ T + u + 1 →
    ∀ a : ℕ, Covered (u * q ^ a).properDivisors C ((∑ d ∈ (u * q ^ a).properDivisors, d) - C) := by
  intro T hcover hfirst hsecond hthird
  have hu' : 1 < u := by
    by_contra! h
    have he : u = 1 := by omega
    have hT : T = 0 := by simp [T, he]
    have hp := hq.one_lt
    omega
  let ds := (u.properDivisors.erase 1).sort
  have hone : 1 ∈ u.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, hu'⟩
  have hs : u.properDivisors.sort = 1 :: ds := by
    calc
      _ = (insert 1 (u.properDivisors.erase 1)).sort := by rw [Finset.insert_erase hone]
      _ = _ := by
        apply Finset.sort_insert (· ≤ ·)
        · intro d hd
          have hdiv := (Nat.mem_properDivisors.mp ((Finset.mem_erase.mp hd).2)).1
          exact Nat.pos_of_dvd_of_pos hdiv hu
        · simp
  have hds : ds.toFinset = u.properDivisors.erase 1 := Finset.sort_toFinset _ _
  have hrest : PrefixGapBound (G + 1) ds := by
    have hg := hgap.prefixGapBound_sort
    rw [hs] at hg
    exact hg.2
  let M (a : ℕ) := u * q ^ a
  let V (a : ℕ) := q ^ (a + 1)
  let S (a : ℕ) := properSum (M a)
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) : q * x + 2 * C ≤ q * y + 1 := by
    have hm := Nat.mul_le_mul_left q (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hq.pos
    omega
  have hall (a : ℕ) : Covered (M a).properDivisors C (S a - C) ∧
      V a + 2 * C ≤ S a + 1 ∧ M a + 2 * C ≤ S a + V a + 1 ∧
      V a * G + 2 * C ≤ S a + M a + 1 := by
    induction a with
    | zero => simpa [M, V, S, properSum, T] using ⟨hcover, hfirst, hsecond, hthird⟩
    | succ a ih =>
      obtain ⟨hc, h₁, h₂, h₃⟩ := ih
      have hm : M (a + 1) = q * M a := by unfold M; rw [pow_succ]; ac_rfl
      have hv : V (a + 1) = q * V a := by simp only [V, pow_succ']
      have hs : q * S a ≤ S (a + 1) := properSum_scale_le_fresh_pow hq hqu a
      refine ⟨cover_raise_fresh_pow_alternate (a := a) hu' hq hqu
          (Finset.sort_nodup _ _) hds hrest hc h₁ h₂ h₃, ?_, ?_, ?_⟩
      · rw [hv]
        exact (hpush h₁).trans (Nat.add_le_add_right hs 1)
      · rw [hm, hv]
        have hh := hpush h₂
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
      · rw [hv, mul_assoc, hm]
        have hh := hpush h₃
        rw [Nat.mul_add] at hh
        exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hs _) 1)
  intro a
  exact (hall a).1

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def FreshTwoCaseBudget (base P r C G M : ℕ) : Prop :=
  let R := base * (P - 2 * r)
  let Z := base * P
  let K := (2 * C - 1) * P
  2 * r * Z + M * K ≤ M * R ∧
    Z + K ≤ (P + 1) * R ∧
    2 * r * G * Z + M * K ≤ M * (R + Z) ∧
    2 * r * G * base + (G + 1) * K ≤ R

instance (base P r C G M : ℕ) : Decidable (FreshTwoCaseBudget base P r C G M) := by
  unfold FreshTwoCaseBudget
  infer_instance

private theorem affine_mul_mono {base u a b c : ℕ}
    (hb : 0 < base) (hu : base ≤ u) (h : a * base + c ≤ b * base) :
    a * u + c ≤ b * u := by
  have hab : a ≤ b := (Nat.mul_le_mul_right_iff hb).mp (le_trans (Nat.le_add_right _ _) h)
  have hbase : c ≤ (b - a) * base := by
    have he := congrArg (· * base) (Nat.sub_add_cancel hab)
    rw [Nat.add_mul] at he
    omega
  have hnew := hbase.trans (Nat.mul_le_mul_left _ hu)
  have he := congrArg (· * u) (Nat.sub_add_cancel hab)
  rw [Nat.add_mul] at he
  omega

theorem FreshTwoCaseBudget.alternatives {base u T P r C G M p : ℕ}
    (h : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPp : P ≤ p) (hT : T < u)
    (hM : M ∣ u - T) (hprime : (u - T) * p < 2 * r * u)
    (hratio : (P - 2 * r) * u < P * T) :
    (p * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (p + 1) * T + 1) ∨
    (p + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ T + p + 1 ∧
      p * G + 2 * C ≤ T + u + 1) := by
  let k := 2 * C - 1
  let R := (P - 2 * r) * u
  have hPpos : 0 < P := by omega
  have hdelta : 0 < u - T := by omega
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hdelta
  have hMle : M ≤ u - T := Nat.le_of_dvd hdelta hM
  have hMp : M * p ≤ 2 * r * u := ((Nat.mul_le_mul_right p hMle).trans_lt hprime).le
  have hk₂ : k + 1 = 2 * C := by dsimp [k]; omega
  change 2 * r * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r)) ∧
    base * P + k * P ≤ (P + 1) * (base * (P - 2 * r)) ∧
    2 * r * G * (base * P) + M * (k * P) ≤ M * (base * (P - 2 * r) + base * P) ∧
    2 * r * G * base + (G + 1) * (k * P) ≤ base * (P - 2 * r) at h
  have ha : 2 * r * (u * P) + M * (k * P) ≤ M * R := by
    have hx : (2 * r * P) * base + M * (k * P) ≤ (M * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hb : u * P + k * P ≤ (P + 1) * R := by
    have hx : P * base + k * P ≤ ((P + 1) * (P - 2 * r)) * base :=
      by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.1
    simpa only [R, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using affine_mul_mono hbase hle hx
  have hc : 2 * r * G * (u * P) + M * (k * P) ≤ M * (R + P * u) := by
    have hx : (2 * r * G * P) * base + M * (k * P) ≤
        (M * (P - 2 * r + P)) * base := by
      simp only [Nat.mul_add, Nat.add_mul]
      simpa only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h.2.2.1
    have hv := affine_mul_mono hbase hle hx
    simpa only [R, Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hv
  have hd : 2 * r * G * u + (G + 1) * (k * P) ≤ R := by
    apply affine_mul_mono hbase hle
    simpa only [Nat.mul_comm (P - 2 * r) base] using h.2.2.2
  have hR : R ≤ P * T := hratio.le
  have hqk : p + k ≤ T := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
    calc
      (p + k) * (M * P) = (M * p) * P + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
      _ ≤ 2 * r * (u * P) + M * (k * P) := by
        simpa only [Nat.mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right P hMp) _
      _ ≤ M * R := ha
      _ ≤ T * (M * P) := by
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left M hR
  have hlast : u + k ≤ (p + 1) * T := by
    apply (Nat.mul_le_mul_right_iff hPpos).mp
    rw [Nat.add_mul]
    calc
      _ ≤ (P + 1) * R := hb
      _ ≤ (P + 1) * (P * T) := Nat.mul_le_mul_left _ hR
      _ ≤ (p + 1) * T * P := by
        have hm := Nat.mul_le_mul_right (P * T) (Nat.succ_le_succ hPp)
        simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hm
  by_cases hsmall : p * G + k ≤ T
  · left
    omega
  · right
    have hscaled : p * G + k ≤ T + u := by
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hMpos hPpos)).mp
      calc
        (p * G + k) * (M * P) = (M * p) * (G * P) + M * (k * P) := by rw [Nat.add_mul]; ac_rfl
        _ ≤ 2 * r * G * (u * P) + M * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right (Nat.mul_le_mul_right (G * P) hMp) _
        _ ≤ M * (R + P * u) := hc
        _ ≤ (T + u) * (M * P) := by
          simpa only [Nat.mul_add, Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.mul_le_mul_left M (Nat.add_le_add_right hR (P * u))
    have hmiss : G * (u - T + k) + k ≤ T := by
      apply (Nat.mul_le_mul_right_iff hPpos).mp
      have huT : (u - T) * P + T * P = u * P := by rw [← Nat.add_mul, Nat.sub_add_cancel hT.le]
      have hd₀ : P * u - T * P ≤ 2 * r * u := by
        have hsum : R + 2 * r * u = P * u := by
          unfold R
          rw [← Nat.add_mul, Nat.sub_add_cancel hP.le]
        have hRT : R ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
        exact Nat.sub_le_iff_le_add.mpr (by
          rw [← hsum, Nat.add_comm]
          exact Nat.add_le_add_left hRT _)
      have he := Nat.mul_le_mul_left G hd₀
      have hd₁ : (u - T) * P = P * u - T * P := by
        rw [Nat.mul_comm P u]
        omega
      rw [← hd₁] at he
      calc
        _ = G * ((u - T) * P) + (G + 1) * (k * P) := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
          ac_rfl
        _ ≤ 2 * r * G * u + (G + 1) * (k * P) := by
          simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
            Nat.add_le_add_right he ((G + 1) * (k * P))
        _ ≤ R := hd
        _ ≤ T * P := by simpa only [Nat.mul_comm T P] using hR
    have hwide : u - T + k < p := by
      by_contra! hm
      have hx := Nat.mul_le_mul_right G hm
      rw [Nat.mul_comm (u - T + k) G] at hx
      omega
    exact ⟨by omega, by omega, by omega⟩

open Finset

theorem FreshTwoCaseBudget.lift {base P r C G M u v p a : ℕ}
    (hbudget : FreshTwoCaseBudget base P r C G M) (hbase : 0 < base) (hle : base ≤ u)
    (hC : 0 < C) (hP : 2 * r < P) (hPt : P ≤ p)
    (hp : p.Prime) (hpu : ¬ p ∣ u) (hdef : u.Deficient)
    (hcop : u.Coprime v) (hA : (u * v).Abundant)
    (hcard : v.primeFactors.card ≤ r) (hmin : ∀ q ∈ v.primeFactors, p ≤ q)
    (hM : M ∣ 2 * u - ∑ d ∈ u.divisors, d) (hgap : GapUpTo u G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * p ^ a).properDivisors C ((∑ d ∈ (u * p ^ a).properDivisors, d) - C) := by
  let T := ∑ d ∈ u.properDivisors, d
  have hsum : (∑ d ∈ u.divisors, d) = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hdeficiency : 2 * u - (∑ d ∈ u.divisors, d) = u - T := by rw [hsum]; omega
  obtain ⟨hprime, hratio⟩ :=
    freshPrimeBudget_of_coprime_completion hdef hcop hA hp.one_lt hP.le hPt hcard hmin
  rw [hdeficiency] at hprime hM
  obtain ⟨hw, hlast⟩ | ⟨hfirst, hsecond, hthird⟩ :=
    hbudget.alternatives hbase hle hC hP hPt hdef hM hprime hratio
  · have hstep := cover_raise_coprime_prime_power_add (a := 0) (hbase.trans_le hle) hp hpu hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) hgap.prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hstep
    apply hstep hcover hw _ a
    change u + 2 * C ≤ T + p * T + 1
    calc
      _ ≤ (p + 1) * T + 1 := hlast
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]; ac_rfl
  · exact cover_coprime_prime_power_alternate (hbase.trans_le hle) hp hpu hC hgap
      hcover hfirst hsecond hthird a

theorem cover_fresh_tail_of_twoCaseBudget {base P r C G M u : ℕ} {ys : Coordinates}
    (hbase : 0 < base) (hbu : base ≤ u) (hC : 0 < C) (hG : 0 < G)
    (hP : 2 * r < P) (hbudget : FreshTwoCaseBudget base P r C G M)
    (hv : PrimeCoordinates ys) (htail : TailFits P ys) (hr : ys.length ≤ r)
    (hcop : u.Coprime (number ys))
    (hA : (u * number ys).Abundant)
    (hprim : ∀ d ∈ (u * number ys).properDivisors, d.Deficient)
    (hsigma : M ∣ ∑ d ∈ u.divisors, d) (h2u : M ∣ 2 * u)
    (hCT : 2 * C ≤ ∑ d ∈ u.properDivisors, d)
    (hlow : DenseLowSums u.properDivisors C G)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)) :
    Covered (u * number ys).properDivisors C ((∑ d ∈ (u * number ys).properDivisors, d) - C) :=
  cover_fresh_tail_with_lift hbase hbu hG (fun hx => hbudget.lift hbase hx hC hP)
    hv htail hr hcop hA hprim hsigma h2u hCT hlow hcover

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def CentralCoverData.growUntil (low target : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | high, d :: ds =>
    if high < target && low + d ≤ high + 1 then
      d :: CentralCoverData.growUntil low target (high + d) ds
    else []

def buildCentralCover (fs : Coordinates) : CentralCoverData :=
  if number fs = 3675 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245], [525, 735], 18, 890⟩ else
  if number fs = 25725 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245], [343, 525, 735, 1029, 1225, 1715, 3675, 5145], 18, 890⟩ else
  if number fs = 180075 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245], [343, 525, 735, 1029, 1225, 1715, 2401, 3675, 5145, 7203, 8575, 12005, 25725, 36015], 18, 890⟩ else
  if number fs = 1260525 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245], [343, 525, 735, 1029, 1225, 1715, 2401, 3675, 5145, 7203, 8575, 12005, 16807, 25725, 36015, 50421, 60025, 84035, 180075, 252105], 18, 890⟩ else
  if number fs = 8823675 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245], [343, 525, 735, 1029, 1225, 1715, 2401, 3675, 5145, 7203, 8575, 12005, 16807, 25725, 36015, 50421, 60025, 84035, 117649, 180075, 252105, 352947, 420175, 588245, 1260525, 1764735], 18, 890⟩ else
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 1024 ds
  let low := effectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

theorem headRange_of_valid_core {ss : List Slot} {first stop : ℕ}
    (h : PrimeCoordinates (ss.map Slot.minimum) → HeadRangeClosed ss 0 first stop) :
    HeadRangeClosed ss 0 first stop := by
  intro q hlo hhi hp ho xs ys hmatch hvalid hw hproper
  have hc := minimum_valid hmatch.1 (primeCoordinates_left hvalid)
  have hpref : PrimeCoordinates (ss.map Slot.minimum) := by
    change PrimeCoordinates ((ss ++ [(⟨q, 1, false⟩ : Slot)]).map Slot.minimum) at hc
    rw [List.map_append] at hc
    exact primeCoordinates_left hc
  exact h hpref q hlo hhi hp ho xs ys hmatch hvalid hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def paletteModulus (b : Box) : ℕ :=
  Nat.gcd (2 * number b.minimum)
    ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

theorem fixedPowerSum_prod_dvd {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) :
    ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod ∣ divisorSum xs := by
  induction hfit with
  | nil => simp [divisorSum]
  | @cons s x ss xs hs _ ih =>
    cases hf : s.fixed
    · simpa [List.filter_cons, hf, divisorSum] using
        dvd_mul_of_dvd_right ih (powerSum x.1 x.2)
    · have hsum : powerSum s.prime s.exponent = powerSum x.1 x.2 := by
        rw [hs.2.1, hs.2.2.2 hf]
      simpa [List.filter_cons, hf, hsum, divisorSum] using
        Nat.mul_dvd_mul (dvd_rfl : powerSum x.1 x.2 ∣ powerSum x.1 x.2) ih

theorem paletteModulus_dvd_append {b : Box} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits b.slots xs) (tail : Coordinates) :
    paletteModulus b ∣ 2 * number (xs ++ tail) ∧
      paletteModulus b ∣ divisorSum (xs ++ tail) := by
  constructor
  · have hmin : number b.minimum ∣ number xs := minimum_dvd hfit
    have hg : paletteModulus b ∣ 2 * number b.minimum := Nat.gcd_dvd_left _ _
    rw [number_append]
    exact hg.trans (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left hmin _))
  · have hg : paletteModulus b ∣
        ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod :=
      Nat.gcd_dvd_right _ _
    rw [divisorSum_append]
    exact dvd_mul_of_dvd_left (hg.trans (fixedPowerSum_prod_dvd hfit)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem coprime_coordinate_concat {xs ys : Coordinates} (hv : PrimeCoordinates (xs ++ ys)) :
    (number xs).Coprime (number ys) := by
  apply Nat.coprime_list_prod_right_iff.mpr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have hy' := hv.1 y (List.mem_append_right _ hy)
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  exact coprime_coordinateProduct hy'
    (primeCoordinates_left hv).1 (fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx y hy).ne.symm)

theorem properSum_of_validCoordinates {fs : Coordinates} (hv : PrimeCoordinates fs) :
    ∑ d ∈ (number fs).properDivisors, d = divisorSum fs - number fs := by
  have hs := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number fs)
  rw [← divisorSum_eq hv] at hs
  omega

def paletteBudgetsOkAt (useAlternate : Bool) (b : Box) (M G : ℕ) (data : CentralCoverData) : Bool :=
  let fs := b.minimum
  let n := number fs
  let T := divisorSum fs - n
  let C := data.low
  lowDensityOk data.seed C G && lowModulusOk data.seed C M &&
    decide (0 < C ∧ 0 < G ∧ C ≤ n ∧ 2 * C ≤ T) &&
    b.slots.all (fun s => s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * C ≤ divisorSum (fs.erase s.minimum) + 1)) &&
    decide (b.remaining = 0 ∨ (2 * b.remaining < b.next ∧
      (FreshIntervalBudget n b.next b.remaining C G M ∨
        (useAlternate = true ∧ FreshTwoCaseBudget n b.next b.remaining C G M))))

def paletteBudgetsOkWith (useAlternate : Bool) (b : Box) (G : ℕ)
    (data : CentralCoverData) : Bool :=
  paletteBudgetsOkAt useAlternate b (paletteModulus b) G data

theorem paletteBudgetsOkAt_excludes {useAlternate : Bool} {b : Box} {M G : ℕ}
    {data : CentralCoverData} {Q : Coordinates → Prop}
    (hM : ∀ {xs}, List.Forall₂ Slot.Fits b.slots xs → Q xs → ∀ ys,
      M ∣ 2 * number (xs ++ ys) ∧ M ∣ divisorSum (xs ++ ys))
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkAt useAlternate b M G data = true) :
    ∀ xs ys, b.Matches xs ys → Q xs → PrimeCoordinates (xs ++ ys) →
      (number (xs ++ ys)).Weird → (∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) →
      False := by
  intro xs ys hmatch hQ hv hw hprim
  have hxs := primeCoordinates_left hv
  have hys : PrimeCoordinates ys :=
    ⟨fun y hy => hv.1 y (List.mem_append_right _ hy), (List.pairwise_append.mp hv.2).2.1⟩
  have hbase := minimum_valid hmatch.1 hxs
  let n := number b.minimum
  let C := data.low
  let u := number xs
  simp only [paletteBudgetsOkAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hlow, hmod⟩, hc, hg, hcn, hcT⟩, hslots⟩, htail⟩ := hok
  obtain ⟨hcert, hsnd, hseedsub⟩ := hdata hbase
  have hbaseT := properSum_of_validCoordinates hbase
  have hfixedLow : DenseLowSums n.properDivisors C G := (lowDensityOk_sound hsnd hlow).mono hseedsub
  have hfixedMod : ∀ x < C, M ∣ x → HasSubsetSum n.properDivisors x := by
    intro x hx hdx
    obtain ⟨t, ht, hs⟩ := lowModulusOk_sound hsnd hmod x hx hdx
    exact ⟨t, ht.trans hseedsub, hs⟩
  have hn : 0 < n := number_pos hbase.1
  have hu : 0 < u := number_pos hxs.1
  obtain ⟨k, hk, heq, hprimes⟩ := number_of_fits_mul hmatch.1
  have heq' : u = n * k := heq
  have hnU : n ∣ u := ⟨k, heq'⟩
  have hNle : n ≤ u := Nat.le_of_dvd hu hnU
  have hsub := properDivisors_subset_of_dvd hu hnU
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ k) :
      q ∣ n ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hbase hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    have hnumber' : n = number rest * q ^ s.exponent := hnumber
    have hc : ordCompl[q] n = number rest := by
      rw [hnumber', Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · have hdvd : q ^ s.exponent ∣ n := by
        rw [hnumber']
        exact dvd_mul_left _ _
      exact (dvd_pow_self q he.ne').trans hdvd
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hpreCover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [heq']
    exact cover_mul_existing_prime_factors hn hk hg (hbaseT.symm ▸ hcT)
      (hbaseT.symm ▸ hcert) hfixedLow hcofactor
  rw [number_append] at hw hprim
  have hfull : Covered (u * number ys).properDivisors C
      ((∑ d ∈ (u * number ys).properDivisors, d) - C) := by
    rcases htail with hzero | ⟨hf, hb⟩
    · have he : ys = [] := List.length_eq_zero_iff.mp (hmatch.2.2.trans hzero)
      simpa [he, number] using hpreCover
    · have hmd := hM hmatch.1 hQ []
      simp only [List.append_nil] at hmd
      have hsigma : M ∣ ∑ d ∈ u.divisors, d := by rw [← divisorSum_eq hxs]; exact hmd.2
      have hct := (hbaseT.symm ▸ hcT).trans (sum_le_sum_of_subset hsub)
      rcases hb with hb | ⟨_, hb⟩
      · exact cover_fresh_tail hn hNle hc hg hf hb hys hmatch.2.1 hmatch.2.2.le
          (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1 hct (hfixedLow.mono hsub) hpreCover
      · exact cover_fresh_tail_of_twoCaseBudget hn hNle hc hg hf hb hys hmatch.2.1
          hmatch.2.2.le (coprime_coordinate_concat hv) hw.1 hprim hsigma hmd.1
          hct (hfixedLow.mono hsub) hpreCover
  have hmul : n ∣ u * number ys := hnU.trans (dvd_mul_right _ _)
  have hfullSub := properDivisors_subset_of_dvd hw.1.pos hmul
  have hs : divisorSum (xs ++ ys) = ∑ d ∈ (u * number ys).divisors, d := by
    rw [divisorSum_eq hv, number_append]
  have hm := hM hmatch.1 hQ ys
  rw [number_append, hs] at hm
  apply hw.2
  apply pseudoperfect_of_central_and_modulus hw.1
    (hcn.trans (Nat.le_of_dvd hw.1.pos hmul)) hfull _ hm.1 hm.2
  intro x hx hdx
  obtain ⟨t, ht, hs⟩ := hfixedMod x hx hdx
  exact ⟨t, ht.trans hfullSub, hs⟩

theorem paletteBudgetsOkWith_closes {useAlternate : Bool} {b : Box} {G : ℕ} {data : CentralCoverData}
    (hdata : PrimeCoordinates b.minimum →
      Covered (number b.minimum).properDivisors data.low
        (divisorSum b.minimum - number b.minimum - data.low) ∧
      data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors)
    (hok : paletteBudgetsOkWith useAlternate b G data = true) : b.Closed := by
  intro xs ys hm hv hw hp
  exact paletteBudgetsOkAt_excludes (Q := fun _ => True)
    (fun hfit _ ys => paletteModulus_dvd_append hfit ys) hdata hok xs ys hm trivial hv hw hp

theorem CentralCoverData.seed_sound {data : CentralCoverData} {n T : ℕ}
    (hok : data.ok n T = true) : data.seed.Nodup ∧ data.seed.toFinset ⊆ n.properDivisors := by
  simp only [CentralCoverData.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hnodup, hseed⟩ := divisorListOk_sound hok.1.1.1
  refine ⟨(List.nodup_append.mp hnodup).1, ?_⟩
  intro x hx
  exact hseed (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx)))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def knownTailLiftOk (C G : ℕ) (pre : Coordinates) : Coordinates → Bool
  | [] => true
  | (p, e) :: ys =>
    let m := number pre
    let T := divisorSum pre - m
    decide (p * G + 2 * C ≤ T + 1 ∧ m + 2 * C ≤ (p + 1) * T + 1) &&
      knownTailLiftOk C G (pre ++ [(p, e)]) ys

theorem knownTailLiftOk_sound {pre ys : Coordinates} {C G : ℕ}
    (hv : PrimeCoordinates (pre ++ ys)) (hC : 0 < C) (hG : 0 < G)
    (hCT : 2 * C ≤ ∑ d ∈ (number pre).properDivisors, d)
    (hlow : DenseLowSums (number pre).properDivisors C G)
    (hcovered : Covered (number pre).properDivisors C
      ((∑ d ∈ (number pre).properDivisors, d) - C))
    (hok : knownTailLiftOk C G pre ys = true) :
    Covered (number (pre ++ ys)).properDivisors C
      ((∑ d ∈ (number (pre ++ ys)).properDivisors, d) - C) := by
  induction ys generalizing pre with
  | nil => simpa only [List.append_nil] using hcovered
  | cons y ys ih =>
    obtain ⟨p, e⟩ := y
    let m := number pre
    let T := ∑ d ∈ m.properDivisors, d
    let new := pre ++ [(p, e)]
    have hpre := primeCoordinates_left hv
    have hm : 0 < m := number_pos hpre.1
    have hp : p.Prime := hv.1 (p, e) (List.mem_append_right _ (by simp))
    have hnot : ¬ p ∣ m := by
      apply hp.coprime_iff_not_dvd.mp
      exact coprime_coordinateProduct hp hpre.1 fun x hx =>
        ((List.pairwise_append.mp hv.2).2.2 x hx (p, e) (by simp)).ne.symm
    have hT : T = divisorSum pre - m := properSum_of_validCoordinates hpre
    simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hlift := cover_raise_coprime_prime_power_add (a := 0) hm hp hnot hC
      (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _)
      (gapUpTo_of_central_and_low hG hCT hcovered hlow).prefixGapBound_sort
    simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
    have hs : p * G + 2 * C ≤ T + 1 := by rw [hT]; exact hok.1.1
    have hl : m + 2 * C ≤ T + p * T + 1 := by
      rw [hT]
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * _)] using hok.1.2
    have heq : number new = m * p ^ e := by
      rw [number_append, number_cons, show number [] = 1 from rfl, Nat.mul_one]
    have hv' : PrimeCoordinates (new ++ ys) := by
      simpa only [new, List.append_assoc, List.singleton_append] using hv
    have hm' : 0 < number new := number_pos (primeCoordinates_left hv').1
    have hsub := properDivisors_subset_of_dvd hm' (heq.symm ▸ dvd_mul_right m (p ^ e))
    have hnew := ih hv' (hCT.trans (sum_le_sum_of_subset hsub)) (hlow.mono hsub)
      (heq.symm ▸ hlift hcovered hs hl e) hok.2
    simpa only [new, List.append_assoc, List.singleton_append] using hnew

def prefixPaletteOkWith (useAlternate : Bool) (b : Box) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
  decide (2 * data.low ≤ divisorSum pre - number pre) &&
  knownTailLiftOk data.low G pre (b.minimum.drop k) &&
  paletteBudgetsOkWith useAlternate b G data

theorem prefixCoverFromData {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

theorem prefixPaletteOkWith_closes {useAlternate : Bool} {b : Box} {G k : ℕ}
    (hok : prefixPaletteOkWith useAlternate b G k = true) : b.Closed := by
  simp only [prefixPaletteOkWith, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkWith_closes _ hbudget
  intro hv
  have hstats := hbudget
  simp only [paletteBudgetsOkWith, paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
  exact prefixCoverFromData hv hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1 hstats.1.1.1.1 htail

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def prefixSweepOk (b : Box) (first stop G k h shift : ℕ) : Bool :=
  let fs := b.minimum
  let pre := fs.take k
  let data := buildCentralCover pre
  let n := number fs
  let s := divisorSum fs
  let slope := 2 * n - s + h
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    knownTailLiftOk data.low G pre (fs.drop k) &&
    decide (2 * data.low ≤ divisorSum pre - number pre ∧ 0 < data.low ∧ 0 < G ∧
      s ≤ 2 * n ∧ (h = 0 ∨ (h ∣ n ∧ h < n)) ∧ (shift = 0 ∨ shift = n) ∧
      s ≤ s - n - data.low + shift + slope * first ∧
      data.low + shift + slope * (stop - 1) ≤ s)

theorem prefixSweepOk_closes {b : Box} {first stop G k h shift : ℕ}
    (hok : prefixSweepOk b first stop G k h shift = true) : HeadRangeClosed b.slots 0 first stop := by
  simp only [prefixSweepOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hdense⟩, htail⟩, hwidth, hC, hG, hs, hh, hshift, hfirst, hstop⟩ := hok
  apply headRange_of_valid_core
  intro hv
  have hcover := (prefixCoverFromData hv hdata hwidth hC hG hdense htail).1
  exact headRange_squarefree rfl rfl hs hh hshift hcover hfirst hstop

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def pointBitsOk (n s : ℕ) (seed picks : List ℕ) (shift : ℕ) : Bool :=
  let used := 2 * n + picks.sum + shift
  divisorListOk n (seed ++ picks) &&
    (decide (shift = 0) ||
      (decide (shift ∣ n ∧ shift < n) && !(seed ++ picks).contains shift)) &&
    decide (used ≤ s) && (subsetBits seed).testBit (s - used)

theorem pointBitsOk_closes {b : Box} {seed picks : List ℕ} {shift : ℕ}
    (h : pointBitsOk (number b.minimum) (divisorSum b.minimum) seed picks shift = true) :
    b.Closed := by
  simp only [pointBitsOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hdiv, hshift⟩, hbudget⟩, hbits⟩ := h
  obtain ⟨hnd, hsub⟩ := divisorListOk_sound hdiv
  obtain ⟨hseed, hpicks, hd⟩ := List.nodup_append.mp hnd
  obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hseed hbits
  have htdiv : t ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (ht hdmem))))
  have hpdiv : picks.toFinset ⊆ (number b.minimum).properDivisors := by
    intro d hdmem
    exact hsub (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hdmem)))
  have hdisj : Disjoint t picks.toFinset := by
    refine Finset.disjoint_left.mpr (fun d hdt hdp => ?_)
    exact hd d (List.mem_toFinset.mp (ht hdt)) d (List.mem_toFinset.mp hdp) rfl
  let u := t ∪ picks.toFinset
  have hudiv : u ⊆ (number b.minimum).properDivisors := union_subset htdiv hpdiv
  have husum : ∑ d ∈ u, d = (∑ d ∈ t, d) + picks.sum := by
    dsimp [u]
    rw [sum_union hdisj, sum_toFinset_of_nodup hpicks]
  have close (v : Finset ℕ) (hv : v ⊆ (number b.minimum).properDivisors)
      (hs : divisorSum b.minimum = 2 * number b.minimum + ∑ d ∈ v, d) : b.Closed := by
    apply close_minimum_witness (ds := v.toList) (Finset.nodup_toList v)
    · intro d hm
      exact Nat.mem_properDivisors.mp (hv (Finset.mem_toList.mp hm))
    · simpa only [Finset.sum_toList] using hs
  rcases hshift with rfl | ⟨hproper, hnot⟩
  · apply close u hudiv
    omega
  · have hnot' : shift ∉ u := by
      intro hm
      have havoid : shift ∉ seed ++ picks := by simpa using hnot
      rcases Finset.mem_union.mp hm with htm | hpm
      · exact havoid (List.mem_append_left _ (List.mem_toFinset.mp (ht htm)))
      · exact havoid (List.mem_append_right _ (List.mem_toFinset.mp hpm))
    apply close (insert shift u) (insert_subset (Nat.mem_properDivisors.mpr hproper) hudiv)
    rw [sum_insert hnot']
    omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def pivotPosition (xs : Coordinates) : ℕ :=
  ((xs.zipIdx).foldl (fun (largest, best) ((_, e), i) =>
    if largest < e then (e, i) else (largest, best)) (0, 0)).2

def reconstructLargePicks (fs : Coordinates) (p e : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ × ℕ
  | [], _, target => ([], target)
  | rank :: ranks, cap, target =>
    let base := divisorOfRank rank fs
    let exponent := cappedExponent p (min cap target / base) e
    let d := base * p ^ exponent
    let (ds, remainder) := reconstructLargePicks fs p e ranks (d - 1) (target - d)
    (d :: ds, remainder)

def guidedBitPointOk (b : Box) (slot h : ℕ) (ranks : List ℕ) : Bool :=
  let fs := b.minimum
  let rest := fs.eraseIdx slot
  let k := pivotPosition rest
  let (p, e) := rest[k]?.getD (1, 0)
  let shift := (fs[slot]?.map Prod.fst).getD 0 * h
  let target := divisorSum fs - 2 * number fs - shift
  let (ds, _) := reconstructLargePicks (rest.eraseIdx k) p e ranks (number rest) target
  let seed := smallPrefix 1024 (sortDivisors 20 (divisorsAtMost rest 1024))
  pointBitsOk (number fs) (divisorSum fs) seed ds.reverse shift

def verifyGuidedBitPoint (b : Box) (data : List ℕ) : Option (List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  let i := tag / 8
  let j := tag % 8
  let fs := b.minimum
  let h := if j < 2 then j else ((fs.eraseIdx i)[j - 2]?.map Prod.fst).getD 0
  let (ranks, rest) ← readLengthPrefixed rest
  if guidedBitPointOk b i h ranks then some rest else none

def guidedBitPoint : PointReplay where
  verify := verifyGuidedBitPoint
  sound := by
    intro b data tail h
    unfold verifyGuidedBitPoint at h
    obtain ⟨⟨tag, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨⟨ranks, rest'⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    generalize hok : guidedBitPointOk b (tag / 8) _ ranks = ok at h
    cases ok
    · contradiction
    · exact pointBitsOk_closes (by simpa only [guidedBitPointOk] using hok)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def rankedBoundedPoint : PointReplay :=
  PointReplay.ofDivisors fun b data => do
    let (count, tail) ← readVarNat 64 data
    if count = 0 then decodeRankDivisors b.minimum tail else readNatList count tail

private def verifyBoundedPoint (b : Box) (data : List ℕ) : Option (List ℕ) :=
  match data with
  | 0 :: 0 :: rest => guidedBitPoint.verify b rest
  | _ => rankedBoundedPoint.verify b data

def boundedPoint : PointReplay where
  verify := verifyBoundedPoint
  sound := by
    intro b data tail h
    unfold verifyBoundedPoint at h
    split at h
    · exact guidedBitPoint.sound h
    · exact rankedBoundedPoint.sound h

private def decodeBoundedSweepAction : SweepReader := fun b first _ data =>
  match data with
  | 5 :: tail => do
    let (ds, rest) ← decodeRankDivisors (b.minimum ++ [(first, 1)]) tail
    pure (.point ds, rest)
  | _ => decodeSweepAction data

private def literalBoundedSweep : SweepVerifier :=
  SweepVerifier.ofActions decodeBoundedSweepAction

private def sweepCoreShift (b : Box) (tag : ℕ) : ℕ :=
  if tag = 1 then number b.minimum else 0

private def verifyPrefixSweep (b : Box) (first : ℕ) (data : List ℕ) :
    Option (ℕ × List ℕ) := do
  let (params, rest) ← readNatList 5 data
  let [stop, G, k, h, j] := params | none
  if prefixSweepOk b first stop G k h (sweepCoreShift b j) then some (stop, rest) else none

private theorem verifyPrefixSweep_sound {b : Box} {first stop : ℕ} {data tail : List ℕ}
    (h : verifyPrefixSweep b first data = some (stop, tail)) : HeadRangeClosed b.slots 0 first stop := by
  unfold verifyPrefixSweep at h
  obtain ⟨⟨params, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · split at h
    · have he := congrArg Prod.fst (Option.some.inj h)
      dsimp only at he
      subst stop
      exact prefixSweepOk_closes ‹_›
    · contradiction
  · contradiction

def boundedSweep : SweepVerifier where
  run b first top data :=
    if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
    else literalBoundedSweep.run b first top data
  sound := by
    intro b first top data stop tail h
    change (if data.head? = some 4 then verifyPrefixSweep b first (data.drop 1)
      else literalBoundedSweep.run b first top data) = some (stop, tail) at h
    split at h
    · exact verifyPrefixSweep_sound h
    · exact literalBoundedSweep.sound h

def boundedPalettePruningWith (useAlternate : Bool) : BranchPruning where
  verify b data := do
    let (G, rest) ← readVarNat 64 data
    if G = 0 then some (false, rest)
    else do
      let (k, rest) ← readVarNat 64 rest
      if prefixPaletteOkWith useAlternate b G k then some (true, rest) else none
  sound := by
    intro b data tail h
    obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨⟨k, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact prefixPaletteOkWith_closes ‹_›
      · contradiction

inductive ClosedBelowCuts (B : ℕ) : List Box → Prop
  | nil : ClosedBelowCuts B []
  | cons {b : Box} {bs : List Box} :
      b.ClosedBelow B → ClosedBelowCuts B bs → ClosedBelowCuts B (b :: bs)

theorem ClosedBelowCuts.closedOfMem {B : ℕ} {cuts : List Box} (hcuts : ClosedBelowCuts B cuts)
    {b : Box} (hb : b ∈ cuts) : b.ClosedBelow B := by
  induction hcuts with
  | nil => simp at hb
  | cons hd _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hd
    · exact ih hb

def checkBoundedBlockWithPruning (oddSplit : OddSplitReplay) (fast : Bool) (B : ℕ)
    (prune : BoundedBranchPruning B) (fuel : ℕ) (b : Box) (cuts : List Box) (count value : ℕ) : Bool :=
  match expandPackedTokens count (bytesFromNat count value) 0 0 with
  | none => false
  | some data =>
    match replayWithSizeLimit true fast B boundedPoint boundedSweep prune oddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data with
    | some [] => true
    | _ => false

theorem checkBoundedBlockWithPruning_closes {oddSplit : OddSplitReplay} {fast : Bool} {B : ℕ}
    {prune : BoundedBranchPruning B} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (h : checkBoundedBlockWithPruning oddSplit fast B prune fuel b cuts count value = true) :
    b.ClosedBelow B := by
  unfold checkBoundedBlockWithPruning at h
  split at h
  · contradiction
  · split at h
    · apply replayWithSizeLimit_closes _ hlo hodd ‹_›
      intro q hq
      obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
      exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc
    · contradiction

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem primeSucc_dvd_powerSum_of_odd (p : ℕ) {e : ℕ} (he : Odd e) :
    p + 1 ∣ powerSum p e := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero => simp [powerSum, Nat.add_comm]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, powerSum, powerSum]
    rw [Nat.add_assoc]
    apply Nat.dvd_add ih
    have heq : 2 * k + 2 + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [heq, pow_succ p (2 * k + 1 + 1)]
    have hs : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1) * p =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hs]
    exact dvd_mul_left _ _

private def fixedSigma (ss : List Slot) : ℕ :=
  ((ss.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

private theorem oddSlot_product_dvd {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits ss xs)
    (hi : ss[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2) :
    fixedSigma ss * (s.prime + 1) ∣ divisorSum xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t y ts ys ht _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hx
      subst t
      subst y
      have hd : s.prime + 1 ∣ powerSum x.1 x.2 := by
        rw [ht.2.1]
        exact primeSucc_dvd_powerSum_of_odd x.1 he
      have htail : fixedSigma ts ∣ divisorSum ys := fixedPowerSum_prod_dvd ‹_›
      simpa only [fixedSigma, List.filter_cons, hopen, Bool.false_eq_true, if_false, divisorSum,
        List.map_cons, List.prod_cons, Nat.mul_comm] using Nat.mul_dvd_mul hd htail
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi hx
      have hd := ih hi hx
      cases htFixed : t.fixed
      · simpa only [fixedSigma, List.filter_cons, htFixed, Bool.false_eq_true, if_false, divisorSum,
          List.map_cons, List.prod_cons] using dvd_mul_of_dvd_right hd (powerSum y.1 y.2)
      · have heq : powerSum t.prime t.exponent = powerSum y.1 y.2 := by
          rw [ht.2.1, ht.2.2.2 htFixed]
        simpa only [fixedSigma, List.filter_cons, htFixed, if_true, divisorSum, List.map_cons,
          List.prod_cons, heq, Nat.mul_assoc] using
          Nat.mul_dvd_mul_left (powerSum y.1 y.2) hd

def oddSlotModulus (b : Box) (s : Slot) : ℕ :=
  Nat.gcd (2 * number b.minimum) (fixedSigma b.slots * (s.prime + 1))

theorem oddSlotModulus_dvd_append {b : Box} {xs : Coordinates} {i : ℕ} {s : Slot}
    {x : ℕ × ℕ} (hfit : List.Forall₂ Slot.Fits b.slots xs)
    (hi : b.slots[i]? = some s) (hx : xs[i]? = some x) (hopen : s.fixed = false) (he : Odd x.2)
    (tail : Coordinates) :
    oddSlotModulus b s ∣ 2 * number (xs ++ tail) ∧ oddSlotModulus b s ∣ divisorSum (xs ++ tail) := by
  constructor
  · rw [number_append]
    exact (Nat.gcd_dvd_left _ _).trans
      (Nat.mul_dvd_mul_left 2 (dvd_mul_of_dvd_left (minimum_dvd hfit) _))
  · rw [divisorSum_append]
    exact dvd_mul_of_dvd_left
      ((Nat.gcd_dvd_right _ _).trans (oddSlot_product_dvd hfit hi hx hopen he)) _

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def oddPrefixPaletteOk (b : Box) (s : Slot) (G k : ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCentralCover pre
  data.ok (number pre) (divisorSum pre - number pre) &&
    decide (2 * data.low ≤ divisorSum pre - number pre) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    paletteBudgetsOkAt true b (oddSlotModulus b s) G data

theorem oddPrefixPaletteOk_excludes {b : Box} {i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false) (hok : oddPrefixPaletteOk b s G k = true)
    {xs ys : Coordinates} {x : ℕ × ℕ}
    (hmatch : b.Matches xs ys) (hx : xs[i]? = some x) (he : Odd x.2)
    (hv : PrimeCoordinates (xs ++ ys)) (hw : (number (xs ++ ys)).Weird)
    (hproper : ∀ d ∈ (number (xs ++ ys)).properDivisors, d.Deficient) : False := by
  simp only [oddPrefixPaletteOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hdata, hCT⟩, htail⟩, hbudget⟩ := hok
  apply paletteBudgetsOkAt_excludes
    (Q := fun cs => ∃ x, cs[i]? = some x ∧ Odd x.2) _ _ hbudget xs ys hmatch ⟨x, hx, he⟩
    hv hw hproper
  · rintro cs hfit ⟨y, hy, hyodd⟩ ts
    exact oddSlotModulus_dvd_append hfit hi hy hopen hyodd ts
  · intro hvalid
    have hstats := hbudget
    simp only [paletteBudgetsOkAt, Bool.and_eq_true, decide_eq_true_eq] at hstats
    exact prefixCoverFromData hvalid hdata hCT hstats.1.1.2.1 hstats.1.1.2.2.1
      hstats.1.1.1.1 htail

private theorem forall₂_slot_at {ss : List Slot} {xs : Coordinates} {i : ℕ} {s : Slot}
    (hfit : List.Forall₂ Slot.Fits ss xs) (hi : ss[i]? = some s) :
    ∃ x, xs[i]? = some x ∧ s.Fits x ∧
      ∀ t : Slot, t.Fits x → List.Forall₂ Slot.Fits (ss.set i t) xs := by
  induction hfit generalizing i with
  | nil => simp at hi
  | @cons t x ss xs hf rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      exact ⟨x, rfl, hf, fun v hv => .cons hv rest⟩
    | succ i =>
      obtain ⟨y, hy, hfy, hreplace⟩ := ih hi
      exact ⟨y, hy, hfy, fun v hv => .cons hf (hreplace v hv)⟩

theorem closeBelow_of_oddSlotSplit {b : Box} {B i G k : ℕ} {s : Slot}
    (hi : b.slots[i]? = some s) (hopen : s.fixed = false)
    (hok : oddPrefixPaletteOk b s G k = true)
    (hfixed : Even s.exponent →
      ({b with slots := b.slots.set i {s with fixed := true}} : Box).ClosedBelow B)
    (hraise : let step := if Even s.exponent then 2 else 1
      ({b with slots := b.slots.set i {s with exponent := s.exponent + step}} : Box).ClosedBelow B) :
    b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw hproper
  obtain ⟨x, hx, hfit, hreplace⟩ := forall₂_slot_at hmatch.1 hi
  obtain heven | hodd := Nat.even_or_odd x.2
  · have hmin := hfit.2.2.1
    by_cases hs : Even s.exponent
    · by_cases heq : s.exponent = x.2
      · exact hfixed hs xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, hmin, fun _ => heq⟩, hmatch.2⟩ hv hsize hw hproper
      · have hstep : s.exponent + 2 ≤ x.2 := by
          obtain ⟨a, ha⟩ := hs
          obtain ⟨c, hc⟩ := heven
          omega
        exact hraise xs ys
          ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
            hmatch.2⟩ hv hsize hw hproper
    · have hstep : s.exponent + 1 ≤ x.2 := by
        have hne : s.exponent ≠ x.2 := fun heq => hs (heq.symm ▸ heven)
        omega
      exact hraise xs ys
        ⟨hreplace _ ⟨hfit.1, hfit.2.1, by simp [hs, hstep], by simp [hopen]⟩,
          hmatch.2⟩ hv hsize hw hproper
  · exact oddPrefixPaletteOk_excludes hi hopen hok hmatch hx hodd hv hw hproper

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readOddSplit (b : Box) (data : List ℕ) : Option (Option (ℕ × Slot) × List ℕ) := do
  let (tag, rest) ← readVarNat 64 data
  if tag = 0 then some (none, rest)
  else do
    let s ← b.slots[tag - 1]?
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if !s.fixed && oddPrefixPaletteOk b s G k then some (some (tag - 1, s), rest)
    else none

def fangOddSplit : OddSplitReplay where
  verify := readOddSplit
  sound := by
    intro b data i s rest B h
    unfold readOddSplit at h
    obtain ⟨⟨tag, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · simp at h
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, input⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · have hgood : (!s'.fixed && oddPrefixPaletteOk b s' G k) = true := by assumption
        have ⟨he, htail⟩ := Prod.mk.inj (Option.some.inj h)
        have ⟨hi, hval⟩ := Prod.mk.inj (Option.some.inj he)
        subst i
        subst s
        obtain ⟨hopen, hcheck⟩ := Bool.and_eq_true_iff.mp hgood
        exact closeBelow_of_oddSlotSplit hs (by simpa using hopen) hcheck
      · contradiction

end OddWeirdSubproblems

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

open Finset ArithmeticFunction

namespace OddWeirdFinalPrime

theorem final_prime_alternatives {P D q L g E : ℤ}
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hD : 2 ≤ D) (hq : 3 ≤ q)
    (big : (2*g+1)*(2*L+8*g+8) ≤ P)
    (excess : E = 2*P-D*(q-1)) (low : L ≤ E) :
    (g*q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q*P) ∨
    (q ≤ P-2*L+1 ∧ D+2*L-1 ≤ q ∧ E ≤ 2*P+D+q-L) ∨
    (L ≤ E ∧ E ≤ P-L) := by
  have gL : 0 ≤ g*L := mul_nonneg (by omega) (by omega)
  have gg : 0 ≤ g*g := mul_self_nonneg g
  have g1L : 0 ≤ (g-1)*L := mul_nonneg (by omega) (by omega)
  have pbound : 5*L ≤ P := by nlinarith only [big,hg,hL,gg,g1L]
  have dpos : 0 ≤ D := by omega
  have dlt : D < P := by nlinarith only [excess,low,hL,mul_nonneg (show 0 ≤ q-3 by omega) dpos]
  by_cases small : g*q ≤ P-2*L+1
  · left
    refine ⟨small,?_⟩
    have t := mul_le_mul_of_nonneg_right hq (show 0 ≤ P by omega)
    nlinarith only [t,dlt,pbound,hL]
  · have dcap : D < 8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ q-1 by omega)
      have w := mul_nonneg (show 0 ≤ g by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [small,k,w,excess,low,pbound,hL]
    have bigq : 2*L+8*g+8 < q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0 ≤ g by omega)
      nlinarith only [k,small,big,gg,gL,hg]
    by_cases overlap : q ≤ P-2*L+1
    · right; left
      have h := mul_nonneg dpos (show 0 ≤ q-1 by omega)
      exact ⟨overlap,by omega,by linarith only [excess,h,hD,bigq,hg,hL]⟩
    · right; right
      have k := mul_le_mul_of_nonneg_left hD (show 0 ≤ q-1 by omega)
      exact ⟨low,by nlinarith only [k,excess,overlap,pbound]⟩

theorem four_interval_join {P D q L A : ℤ} (w : q ≤ P-2*L+1) (v : D+2*L-1 ≤ q)
    (lo : L ≤ A) (hi : A ≤ 2*P+D+q-L) :
    (L ≤ A ∧ A ≤ P-L) ∨ (L ≤ A-q ∧ A-q ≤ P-L) ∨
    (L ≤ A-(P+D) ∧ A-(P+D) ≤ P-L) ∨
    (L ≤ A-(P+D+q) ∧ A-(P+D+q) ≤ P-L) := by omega

end OddWeirdFinalPrime

namespace OddWeirdRepeatedFinal

theorem repeated_bounds {P D q L : ℤ} (hD : 0<D) (hq : 3≤q)
    (large : 6*L≤P) (low : D*(q-2)<2*P) (high : 2*P<D*(q-1))
    (divone : ¬ D ∣ 2*P) :
    3≤D ∧ q≤P-2*L+1 := by
  have three : 3≤D := by
    by_contra! bad
    interval_cases D <;> simp at divone
  refine ⟨three,?_⟩
  have a := mul_le_mul_of_nonneg_right three (show 0≤q-2 by omega)
  omega

theorem nondivisor {P D q : ℤ} (hD : 0<D)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) : ¬D ∣ 2*P := by
  rintro ⟨x,h⟩
  rw [h] at low high
  have a := (mul_lt_mul_iff_right₀ hD).mp low
  have b := (mul_lt_mul_iff_right₀ hD).mp high
  omega

theorem repeated_alternatives {P D q L g E : ℤ} (hg : 1≤g) (hL : 1≤L)
    (hD : 0<D) (hq : 3≤q) (big : (2*g+1)*(2*L+8*g+8)≤P)
    (low : D*(q-2)<2*P) (high : 2*P<D*(q-1)) (excess : E≤2*P+D-q) :
    (g*q≤P-2*L+1 ∧ D+2*L-1≤q*P ∧ E≤2*P+D+q*P-L) ∨
    (q≤P-2*L+1 ∧ D+2*L-1≤q ∧ E≤2*P+D+q-L) := by
  have gL := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
  have gg := mul_self_nonneg g
  have pl : 6*L≤P := by nlinarith only [big,hg,gL,gg]
  have pd : D<2*P := by nlinarith only [low,mul_nonneg (show 0≤D by omega) (show 0≤q-3 by omega)]
  obtain ⟨_,qw⟩ := repeated_bounds hD hq pl low high (nondivisor hD low high)
  by_cases small : g*q≤P-2*L+1
  · left
    have covers := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
    exact ⟨small, by omega, by omega⟩
  · right
    have largeQ : 2*L+8*g+8<q := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_left h (show 0≤g by omega)
      nlinarith only [k,small,big,gg,gL,hg,hL]
    have dcap : D<8*g := by
      by_contra! h
      have k := mul_le_mul_of_nonneg_right h (show 0≤q-2 by omega)
      have w := mul_nonneg (show 0≤g by omega) (show 0≤q-4 by omega)
      nlinarith only [k,low,small,pl,hL,w]
    exact ⟨qw,by omega,by omega⟩

theorem repeat_from_excess {P D q : ℤ} (hq : 0 < q-1) (hs : 0 < 2*P+D)
    (E : ℕ → ℤ) (base : E 0 = -D)
    (next : ∀ j, E (j+1) = q*E j+(2*P+D))
    (j : ℕ) (firstDef : E 1 < 0) (previousDef : E j < 0) (abundant : 0 < E (j+1)) :
    D*(q-2)<2*P ∧ 2*P<D*(q-1) ∧ E (j+1)≤2*P+D-q := by
  have closed (t : ℕ) : (q-1)*E t = q^t*(2*P-D*(q-2))-(2*P+D) := by
    induction t with
    | zero => rw [base,pow_zero]; ring
    | succ t ih =>
      rw [next,pow_succ]
      calc
        _ = q*((q-1)*E t)+(q-1)*(2*P+D) := by ring
        _ = _ := by rw [ih]; ring
  have c := closed (j+1)
  have prodPos := mul_pos hq abundant
  have pos : 0 < 2*P-D*(q-2) := by
    by_contra! h
    have x := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (show 0 ≤ q by omega) (j+1)) h
    omega
  have one := next 0
  rw [base] at one
  have qNonneg : 0≤q := by omega
  have neg := mul_le_mul_of_nonneg_left (show E j ≤ -1 by omega) qNonneg
  refine ⟨by omega,?_,?_⟩
  · nlinarith only [firstDef,one]
  · rw [next]; linarith only [neg]

end OddWeirdRepeatedFinal

namespace OddWeirdPowerLayers

theorem index_for_translate {A : Set ℤ} {T L H g r x : ℤ}
    (hr : 0<r) (wide : r*g≤H-L+1) (last : T∈A)
    (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (lo : L≤x) (hi : x≤H+r*T) :
    ∃ i ∈ A,  L≤x-r*i ∧ x-r*i≤H := by
  by_cases finished : L+r*T≤x
  · exact ⟨T,last,by omega,by omega⟩
  let k := (x-L)/r
  have kp : k<T := Int.ediv_lt_of_lt_mul hr (by rw [mul_comm T r]; omega)
  obtain ⟨i,mem,lower,upper⟩ := gap k (Int.ediv_nonneg (by omega) (by omega)) kp
  have decomp := Int.emod_add_mul_ediv (x-L) r
  change (x-L)%r + r*k = x-L at decomp
  have remLo := Int.emod_nonneg (x-L) (by omega : r≠0)
  have remHi := Int.emod_lt_of_pos (x-L) hr
  have left := mul_le_mul_of_nonneg_left upper (le_of_lt hr)
  have right := mul_le_mul_of_nonneg_left (show k-g+1 ≤ i by omega) (le_of_lt hr)
  rw [mul_add,mul_sub,mul_one] at right
  exact ⟨i,mem,by omega,by omega⟩

theorem middle_next {A B C : Set ℤ} {T P b L g r : ℤ}
    (hr : 0<r) (wide : r*g≤P-2*L+1) (overlap : b+2*L≤P+r*T+1)
    (endA : T∈A) (gap : ∀ k : ℤ,0≤k → k<T → ∃ i ∈ A, k - g < i ∧ i ≤ k)
    (central : ∀ y : ℤ,L≤y → y≤P-L → y∈B)
    (layers : ∀ i ∈ A, ∀ y∈B,y+r*i∈C ∧ b+y+r*i∈C) :
    ∀ x : ℤ,L≤x → x≤b+P+r*T-L → x∈C := by
  intro x low high
  by_cases first : x≤P-L+r*T
  · obtain ⟨i,hi,h,k⟩ := index_for_translate hr (show r*g≤(P-L)-L+1 by omega) endA gap low first
    have represented := (layers i hi _ (central _ h k)).1
    convert represented using 1
    ring
  · obtain ⟨i,hi,h,k⟩ := index_for_translate (x:=x-b) hr (show r*g≤(P-L)-L+1 by omega) endA gap
      (show L≤x-b by omega) (show x-b≤(P-L)+r*T by omega)
    have represented := (layers i hi _ (central _ h k)).2
    convert represented using 1
    ring

end OddWeirdPowerLayers

theorem pseudoperfect_of_excess {m : ℕ} (pos : 0 < m) {s : Finset ℕ}
    (subset : s ⊆ m.properDivisors)
    (sum : (∑ d ∈ s, (d : ℤ)) = (sigma 1 m : ℤ) - 2 * (m : ℤ)) : m.Pseudoperfect := by
  classical
  have total : (sigma 1 m : ℤ) = (∑ d ∈ m.properDivisors, (d : ℤ)) + m := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp
  have rest := sum_sdiff subset (f := fun x : ℕ => (x : ℤ))
  refine ⟨pos, m.properDivisors \ s, sdiff_subset, Int.ofNat_inj.mp ?_⟩
  push_cast
  linarith only [sum,total,rest]

set_option maxHeartbeats 2400000 in

theorem certified_prime_power {b q j : ℕ} (bpos : 1 < b) (hq : q.Prime)
    (coprime : b.Coprime q) (q3 : 3 ≤ q)
    (primitive : ∀ d ∈ (b*q^(j+1)).properDivisors, d.Deficient)
    (L g : ℤ) (lpos : 1 ≤ L) (gpos : 1 ≤ g)
    (high : L ≤ (sigma 1 (b*q^(j+1)) : ℤ) - 2 * (b*q^(j+1) : ℕ)) :
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    (2*g+1)*(2*L+8*g+8) ≤ P → (j = 0 → 2 ≤ (b : ℤ) - P) →
    (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
    (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
    ¬(b*q^(j+1)).Weird := by
  classical
  let represented (n : ℕ) (x : ℤ) : Prop :=
    ∃ s : Finset ℕ, s ⊆ n.properDivisors ∧ (∑ d ∈ s, (d : ℤ)) = x
  let properTotal (n : ℕ) : ℤ := ∑ d ∈ n.properDivisors, (d : ℤ)
  let excess (n : ℕ) : ℤ := (sigma 1 n : ℕ) - 2*(n : ℤ)

  have combine {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1 < q) {s t : Finset ℕ} (hs : s ⊆ b.divisors) (ht : t ⊆ m.properDivisors) :
      represented (q*m) ((∑ d ∈ s, (d : ℤ)) + q * ∑ d ∈ t, (d : ℤ)) := by
    let f (x : ℕ) := q*x
    have positive : 0 < q := by omega
    have inj : Function.Injective f := fun x y eq => Nat.eq_of_mul_eq_mul_left positive eq
    have subset : s ⊆ (q*m).properDivisors := by
      intro x hx
      have d := Nat.dvd_of_mem_divisors (hs hx)
      have dm := d.trans bm
      refine Nat.mem_properDivisors.mpr ⟨dm.trans (dvd_mul_left _ _),?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd hm dm) (by simpa using Nat.mul_lt_mul_of_pos_right hq hm)
    have scaled : t.image f ⊆ (q*m).properDivisors := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨div,lt⟩ := Nat.mem_properDivisors.mp (ht hz)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left q div,Nat.mul_lt_mul_of_pos_left lt positive⟩
    have separate : Disjoint s (t.image f) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
      exact hn ((dvd_mul_right q z).trans (Nat.dvd_of_mem_divisors (hs hx)))
    refine ⟨s ∪ t.image f,Finset.union_subset subset scaled,?_⟩
    rw [sum_union separate,sum_image (fun x _ y _ eq => inj eq),Finset.mul_sum]
    simp [f]

  have layers {b m q : ℕ} (hm : 0 < m) (bm : b ∣ m) (hn : ¬q ∣ b)
      (hq : 1<q) {i y : ℤ} (hi : represented m i) (hy : represented b y) :
      represented (q*m) (y+q*i) ∧ represented (q*m) (b+y+q*i) := by
    obtain ⟨s,hs,rfl⟩ := hy
    obtain ⟨t,ht,rfl⟩ := hi
    have hb : b≠0 := by
      intro z
      subst b
      exact hm.ne' (by simpa using bm)
    have full : insert b s ⊆ b.divisors := by
      rw [←Nat.insert_self_properDivisors hb]
      exact Finset.insert_subset_insert _ hs
    constructor
    · exact combine hm bm hn hq (hs.trans Nat.properDivisors_subset_divisors) ht
    · have nb : b ∉ s := fun h => Nat.self_notMem_properDivisors (hs h)
      simpa [sum_insert nb] using combine hm bm hn hq full ht
  have complement {n : ℕ} (hn : 0<n) {e : ℤ} (rep : represented n e)
      (total : (∑ x ∈ n.properDivisors, (x : ℤ)) = n+e) : ¬n.Weird := by
    obtain ⟨s,hs,h⟩ := rep
    rintro ⟨_,no⟩
    apply no (pseudoperfect_of_excess hn hs ?_)
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    linarith only [h,total]
  have sigma_split (n : ℕ) : (sigma 1 n : ℤ) = properTotal n + n := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    simp [properTotal]

  have excess_step {b q : ℕ} (prime : q.Prime) (cop : b.Coprime q) (j : ℕ) :
      excess (b*q^(j+1)) = q*excess (b*q^j)+(sigma 1 b : ℕ) := by
    have recurEq : sigma 1 (b*q^(j+1)) = q*sigma 1 (b*q^j)+sigma 1 b := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right (j+1)),
          isMultiplicative_sigma.map_mul_of_coprime (cop.pow_right j),
          sigma_one_apply_prime_pow prime,sigma_one_apply_prime_pow prime,geom_sum_succ]
      ring
    dsimp [excess]
    rw [recurEq]
    push_cast
    ring

  have not_weird_repeated_final {b q j : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : properTotal b < b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (firstDef : excess (b*q)<0) (prevDef : excess (b*q^j)<0)
      (high : L≤excess (b*q^(j+1))) : ¬(b*q^(j+1)).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E (t : ℕ) := excess (b*q^t)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have sig : (sigma 1 b : ℤ)=2*P+D := by rw [sigma_split]; dsimp [P,D]; ring
    have sPos : 0<2*P+D := by rw [←sig]; exact_mod_cast (sigma_pos_iff.mpr bpos : 0<sigma 1 b)
    have dPos : 0<D := by dsimp [D,P]; omega
    have recurEq (t : ℕ) : E (t+1)=(q : ℤ)*E t+(2*P+D) := by rw [←sig]; exact excess_step prime cop t
    have e0 : E 0 = -D := by simp only [E,pow_zero,mul_one,excess,sig]; dsimp [D]; ring
    have one : E 1<0 := by simpa [E] using firstDef
    obtain ⟨l,h,e⟩ := OddWeirdRepeatedFinal.repeat_from_excess (q:=(q:ℤ)) (by omega) sPos
      E e0 recurEq j one prevDef (lt_of_lt_of_le (by omega : 0<L) high)
    have alt := OddWeirdRepeatedFinal.repeated_alternatives (P:=P) (D:=D) (E:=E (j+1)) gpos lpos dPos hq large l h e
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q^(j+1)) (y+q*i) ∧ represented (b*q^(j+1)) (b+y+q*i) := by
      have divis : b ∣ b*q^j := dvd_mul_right _ _
      have pos : 0<b*q^j := by positivity
      obtain ⟨t,sub,ht⟩ := hi
      have inclusion : represented (b*q^j) i := by
        refine ⟨t,fun d hd => ?_,ht⟩
        obtain ⟨dvd,lt⟩ := Nat.mem_properDivisors.mp (sub hd)
        exact Nat.mem_properDivisors.mpr ⟨dvd.trans divis,lt_of_lt_of_le lt (Nat.le_of_dvd pos divis)⟩
      have holds := layers pos divis (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt inclusion hy
      convert holds using 2 <;> ring
    have can : represented (b*q^(j+1)) (E (j+1)) := by
      rcases alt with ⟨wide,join,cap⟩|⟨wide,join,cap⟩
      · exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q^(j+1)) z) (P:=P) (T:=P) (b:=(b:ℤ))
          (by omega : (0:ℤ)<q) (by simpa only [mul_comm (q:ℤ) g] using wide) (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by change E (j+1) ≤ 2*P+((b:ℤ)-P)+q*P-L at cap; omega)
      · have bEq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [bEq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [bEq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
    apply complement (by positivity) can
    change properTotal (b*q^(j+1)) = _ + excess (b*q^(j+1))
    dsimp only [excess]
    rw [sigma_split]
    ring

  have not_weird_simple_final {b q : ℕ} (basePos : 1 < b) (prime : q.Prime)
      (cop : b.Coprime q) (q3 : 3≤q) (L g : ℤ) (gpos : 1≤g) (lpos : 1≤L)
      (deficient : 2 ≤ (b:ℤ) - properTotal b)
      (large : (2*g+1)*(2*L+8*g+8)≤properTotal b)
      (middle : ∀ y : ℤ,L≤y → y≤properTotal b-L → represented b y)
      (gap : ∀ k : ℤ,0≤k → k<properTotal b → ∃ i : ℤ, represented b i ∧ k-g < i ∧ i ≤ k)
      (high : L≤excess (b*q)) : ¬(b*q).Weird := by
    let P := properTotal b
    let D : ℤ := b-P
    let E := excess (b*q)
    have bpos : 0<b := by omega
    have qpos : 0<q := prime.pos
    have hq : (3 : ℤ)≤q := by exact_mod_cast q3
    have formula : E=2*P-D*(q-1) := by
      have first := excess_step prime cop 0
      simp only [pow_zero,pow_one,mul_one,zero_add] at first
      dsimp only [E,P,D]
      rw [first]
      unfold excess
      rw [sigma_split b]
      ring
    have cases' := OddWeirdFinalPrime.final_prime_alternatives gpos lpos deficient hq large formula high
    have total : represented b P := ⟨_,fun _ h => h,rfl⟩
    have zero : represented b 0 := ⟨∅,by simp,by simp⟩
    have unit : represented b 1 := ⟨{1},by simpa using Nat.one_mem_properDivisors_iff_one_lt.mpr basePos,by simp⟩
    have translate (i y : ℤ) (hi : represented b i) (hy : represented b y) :
        represented (b*q) (y+q*i) ∧ represented (b*q) (b+y+q*i) := by
      simpa only [mul_comm q b] using layers bpos (dvd_refl _) (prime.coprime_iff_not_dvd.mp cop.symm) prime.one_lt hi hy
    have can : represented (b*q) E := by
      rcases cases' with ⟨wide,join⟩|⟨wide,join,cap⟩|basic
      · have gb := mul_nonneg (show 0≤g-1 by omega) (show 0≤L by omega)
        have gg := mul_self_nonneg g
        have pL : L≤P := by change _≤P at large; nlinarith only [large,gpos,lpos,gb,gg]
        have qP := mul_le_mul_of_nonneg_right hq (show 0≤P by omega)
        have prod := mul_nonneg (show 0≤D by exact le_trans (by decide : (0:ℤ)≤2) deficient) (show 0≤(q:ℤ)-1 by omega)
        exact OddWeirdPowerLayers.middle_next (A:=fun i => represented b i) (B:=fun y => represented b y)
          (C:=fun z => represented (b*q) z) (P:=P) (T:=P) (b:=(b:ℤ)) (by omega : (0:ℤ)<q)
          (by simpa only [mul_comm (q:ℤ) g] using wide)
          (by change (b:ℤ)-P+2*L-1 ≤ q*P at join; omega) total gap middle (fun i hi y hy => translate i y hi hy)
          _ high (by dsimp only [D] at formula prod; omega)
      · have eq : P+D=(b:ℤ) := by dsimp [D]; ring
        rcases OddWeirdFinalPrime.four_interval_join wide join high cap with h|h|h|h
        · simpa using (translate 0 _ zero (middle _ h.1 h.2)).1
        · simpa using (translate 1 _ unit (middle _ h.1 h.2)).1
        · rw [eq] at h
          simpa using (translate 0 _ zero (middle _ h.1 h.2)).2
        · rw [eq] at h
          convert (translate 1 _ unit (middle _ h.1 h.2)).2 using 1
          ring
      · simpa using (translate 0 _ zero (middle _ basic.1 basic.2)).1
    apply complement (by positivity) can
    change properTotal (b*q) = _ + excess (b*q)
    dsimp only [excess]
    rw [sigma_split]
    ring

  intro P R large simple middle gap weird
  change (2*g+1)*(2*L+8*g+8) ≤ properTotal b at large
  change L ≤ excess (b*q^(j+1)) at high
  by_cases zero : j = 0
  · subst j
    simp only [zero_add, pow_one] at weird high
    exact not_weird_simple_final bpos hq coprime q3 L g gpos lpos
      (simple rfl) large middle gap high weird
  · have earlier (k : ℕ) (hk : k < j+1) : properTotal (b*q^k) < (b*q^k : ℕ) := by
      have mem : b*q^k ∈ (b*q^(j+1)).properDivisors := Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_left b (pow_dvd_pow q hk.le),
         Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hq.one_lt hk) (by omega)⟩
      have defic := primitive _ mem
      change ∑ d ∈ (b*q^k).properDivisors, d < b*q^k at defic
      dsimp only [properTotal]
      rw [← Nat.cast_sum]
      exact_mod_cast defic
    have earlierEx (k : ℕ) (hk : k < j+1) : excess (b*q^k) < 0 := by
      dsimp only [excess]
      rw [sigma_split]
      linarith only [earlier k hk]
    have defBase : properTotal b < b := by simpa using earlier 0 (by omega)
    have defFirst : excess (b*q) < 0 := by simpa using earlierEx 1 (by omega)
    exact not_weird_repeated_final bpos hq coprime q3 L g gpos lpos defBase
      large middle gap defFirst (earlierEx j (by omega)) high weird

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

namespace OddWeird

theorem primePowerCompletionIdentity {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (2 * (m : ℤ) - (2 * m - s) * q) * (q : ℤ) ^ a = s + e * (q - 1 : ℤ) := by
  rw [(hc.pow_right a).sum_divisors_mul, hs, Nat.sum_divisors_prime_pow hq] at he
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  push_cast at h
  have hg := geom_sum_mul (q : ℤ) (a + 1)
  rw [pow_succ] at hg
  linear_combination (q - 1 : ℤ) * h - (s : ℤ) * hg

theorem primePowerCompletionWindow {m q a e s : ℕ} (hq : q.Prime) (hc : m.Coprime q)
    (hs : (∑ d ∈ m.divisors, d) = s) (ha : 2 ≤ a) (helt : e < s)
    (he : (∑ d ∈ (m * q ^ a).divisors, d) = 2 * (m * q ^ a) + e) :
    (s : ℤ) < (2 * m - s : ℤ) * q ∧ (2 * m - s : ℤ) * q < 2 * m := by
  have hi := primePowerCompletionIdentity hq hc hs he
  let Q : ℤ := q
  let S : ℤ := s
  let D : ℤ := 2 * m - S
  let H : ℤ := 2 * m - D * Q
  change H * Q ^ a = S + e * (Q - 1) at hi
  have hQ : 1 < Q := by dsimp [Q]; exact_mod_cast hq.one_lt
  have hE : (e : ℤ) < S := by dsimp [S]; exact_mod_cast helt
  have hS : 0 < S := by have := Int.natCast_nonneg e; omega
  have hH : 0 < H := by
    by_contra! h
    have ht := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg (by omega : 0 ≤ Q) a)
    have hh := mul_nonneg (Int.natCast_nonneg e) (by omega : 0 ≤ Q-1)
    omega
  have hpow : Q ^ 2 ≤ Q ^ a := pow_le_pow_right₀ (by omega) ha
  have hupper := mul_le_mul_of_nonneg_left hpow hH.le
  have heq := mul_lt_mul_of_pos_right hE (by omega : 0 < Q-1)
  have hl : H * Q * Q < S * Q := by nlinarith [hi, hupper, heq]
  have hl' : H * Q < S := lt_of_mul_lt_mul_right hl (by omega : 0 ≤ Q)
  change S < D * Q ∧ D * Q < 2 * m
  refine ⟨?_, by dsimp [H] at hH; omega⟩
  by_contra! h
  have hmul := mul_nonneg (sub_nonneg.mpr h) (by omega : 0 ≤ Q-1)
  dsimp [H, D] at hl' hmul
  nlinarith

end OddWeird

namespace OddWeirdSubproblems

open Finset

private theorem attained_below_of_prefixGap {ds : List ℕ} {G : ℕ}
    (hgap : PrefixGapBound G ds) (hG : 0 < G) (hnd : ds.Nodup) :
    ∀ k ≤ ds.sum, ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i := by
  induction ds using List.reverseRecOn with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact ⟨0, by omega, le_rfl, ∅, by simp, by simp⟩
  | append_singleton ds d ih =>
    rw [List.nodup_append] at hnd
    have split {ws : List ℕ} {R : ℕ} (h : PrefixGapBound R (ws ++ [d])) :
        PrefixGapBound R ws ∧ d ≤ R + ws.sum := by
      induction ws generalizing R with
      | nil => exact ⟨trivial, by simpa [PrefixGapBound] using h.1⟩
      | cons a as ih =>
        obtain ⟨ha, hh⟩ := h
        obtain ⟨hg, hd⟩ := ih hh
        exact ⟨⟨ha, hg⟩, by simp only [List.sum_cons]; omega⟩
    obtain ⟨hp, hd⟩ := split hgap
    have old_subset : ds.toFinset ⊆ (ds ++ [d]).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))
    intro k hk
    simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero] at hk
    by_cases hsmall : k ≤ ds.sum
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 k hsmall
      exact ⟨i, hg, hi, t, ht.trans old_subset, hs⟩
    by_cases hbefore : k < d
    · exact ⟨ds.sum, by omega, by omega, ds.toFinset, old_subset,
        sum_toFinset_of_nodup hnd.1⟩
    · obtain ⟨i, hg, hi, t, ht, hs⟩ := ih hp hnd.1 (k - d) (by omega)
      have hnot : d ∉ t := by
        intro h
        exact hnd.2.2 d (List.mem_toFinset.mp (ht h)) d (by simp) rfl
      refine ⟨d + i, by omega, by omega, insert d t, ?_, ?_⟩
      · exact insert_subset (by simp) (ht.trans old_subset)
      · rw [sum_insert hnot, hs]

theorem attained_below_of_gapUpTo {n G k : ℕ}
    (hgap : GapUpTo n G) (hG : 0 < G) (hk : k ≤ ∑ d ∈ n.properDivisors, d) :
    ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum n.properDivisors i := by
  let ds := n.properDivisors.sort
  have hnd : ds.Nodup := Finset.sort_nodup _ _
  have hset : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  have hsum := sum_toFinset_of_nodup hnd
  rw [hset] at hsum
  have h : ∃ i, k < i + G ∧ i ≤ k ∧ HasSubsetSum ds.toFinset i :=
    attained_below_of_prefixGap hgap.prefixGapBound_sort hG hnd k (hsum ▸ hk)
  rwa [hset] at h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem lastPrime_dvd_of_excess {u p E : ℕ} (hp : p.Prime) (hc : u.Coprime p)
    (he : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    D * p = s - E := by
  dsimp only
  have primeSum : (∑ d ∈ p.divisors, d) = p + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
  rw [hc.sum_divisors_mul, primeSum, Nat.mul_add, Nat.mul_one] at he
  have hmul := Nat.sub_mul (2 * u) (∑ d ∈ u.divisors, d) p
  rw [Nat.mul_assoc] at hmul
  omega

theorem lastPrime_forced_of_small_excess {u p a E : ℕ} (hp : p.Prime)
    (hc : u.Coprime p) (ha : 2 ≤ a) (hdef : u.Deficient)
    (hE : E < ∑ d ∈ u.divisors, d)
    (he : (∑ d ∈ (u * p ^ a).divisors, d) = 2 * (u * p ^ a) + E) :
    let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    p = (2 * u - 1) / D ∧
      (2 * u - D * p) * p ^ a = s + E * (p - 1) := by
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change p = (2 * u - 1) / D ∧ (2 * u - D * p) * p ^ a = s + E * (p - 1)
  have hss : s < 2 * u := by
    change (∑ d ∈ u.divisors, d) < 2 * u
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hdef
    omega
  have hd : (D : ℤ) = 2 * (u : ℤ) - s := by
    dsimp [D]
    push_cast [Nat.cast_sub hss.le]
    rfl
  obtain ⟨hl, hh⟩ := OddWeird.primePowerCompletionWindow hp hc (s := s) rfl ha hE he
  rw [← hd] at hl hh
  have hl' : s < D * p := by exact_mod_cast hl
  have hh' : D * p < 2 * u := by exact_mod_cast hh
  have hd' : D + s = 2 * u := Nat.sub_add_cancel hss.le
  constructor
  · symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
      omega
  have iden := OddWeird.primePowerCompletionIdentity hp hc (s := s) rfl he
  rw [← hd] at iden
  have hmul : D * p ≤ 2 * u := hh'.le
  have hpre : 1 ≤ p := hp.one_lt.le
  exact_mod_cast (show ((2 * u - D * p : ℕ) : ℤ) * (p : ℤ)^a =
      (s : ℤ) + (E : ℤ) * ((p - 1 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hmul, Nat.cast_sub hpre]
    exact iden)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1

theorem lastPrime_not_weird_of_small_excess_check {B u p a C G : ℕ}
    (hu : 1 < u) (hp : p.Prime) (hp3 : 3 ≤ p) (hc : u.Coprime p) (ha : 0 < a)
    (hbound : u * p ^ a < B)
    (hprim : ∀ d ∈ (u * p ^ a).properDivisors, d.Deficient)
    (hC : 0 < C) (hG : 0 < G)
    (hwidth : (2 * G + 1) * (2 * C + 8 * G + 8) ≤ ∑ d ∈ u.properDivisors, d)
    (hdef : 2 ≤ u - ∑ d ∈ u.properDivisors, d)
    (hcover : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C))
    (hdense : DenseLowSums u.properDivisors C G)
    (hsmall : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let q := (2 * u - 1) / D
      ∀ E, 0 < E → E < C →
        HasSubsetSum u.properDivisors E ∨
          ((s - E) % D ≠ 0 ∧ (p ≠ q ∨ B ≤ u * q ^ 2 ∨
            s + E * (q - 1) < (2 * u - D * q) * q ^ 2))) :
    ¬ (u * p ^ a).Weird := by
  intro hw
  let n := u * p ^ a
  let T := ∑ d ∈ u.properDivisors, d
  let E := (∑ d ∈ n.properDivisors, d) - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  have hs : s = T + u := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hT : 2 * C ≤ T := by
    have h := (Nat.le_mul_of_pos_left (2 * C + 8 * G + 8) (by omega : 0 < 2 * G + 1)).trans hwidth
    omega
  have hdefT : 2 ≤ u - T := hdef
  have hsC : C ≤ s := by omega
  have he0 : 0 < E := Nat.sub_pos_of_lt hw.1
  have he : (∑ d ∈ n.divisors, d) = 2 * n + E := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have hab : n < ∑ d ∈ n.properDivisors, d := hw.1
    dsimp [E]
    omega
  have hcastE : ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) - 2 * (n : ℤ) = E := by
    rw [ArithmeticFunction.sigma_one_apply, he]
    push_cast
    ring
  by_cases hlow : E < C
  · rcases hsmall E he0 hlow with ⟨t, ht, hsum⟩ | ⟨hrem, hpower⟩
    · have hsub := properDivisors_subset_of_dvd hw.1.pos (dvd_mul_right u (p ^ a))
      have hcast : (∑ d ∈ t, (d : ℤ)) = (E : ℤ) := by rw [← Nat.cast_sum, hsum]
      exact hw.2 (pseudoperfect_of_excess hw.1.pos (ht.trans hsub) (hcast.trans hcastE.symm))
    by_cases hfirst : a = 1
    · have hfirstE : (∑ d ∈ (u * p).divisors, d) = 2 * (u * p) + E := by
        simpa [n, hfirst] using he
      have hmul : D * p = s - E := lastPrime_dvd_of_excess hp hc hfirstE
      exact hrem (Nat.mod_eq_zero_of_dvd ⟨p, hmul.symm⟩)
    · have ha2 : 2 ≤ a := by omega
      have hdefu : u.Deficient := by change T < u; omega
      obtain ⟨hforced, hid⟩ :=
        lastPrime_forced_of_small_excess hp hc ha2 hdefu (hlow.trans_le hsC) he
      have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha2
      rcases hpower with h | h | h
      · exact h hforced
      · rw [← hforced] at h
        exact hbound.not_ge (h.trans (Nat.mul_le_mul_left u hpow))
      · rw [← hforced] at h
        exact (h.not_ge ((Nat.mul_le_mul_left (2 * u - D * p) hpow).trans_eq hid))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have high : (C : ℤ) ≤ (ArithmeticFunction.sigma 1 (u * p ^ (j + 1)) : ℤ) -
        2 * ((u * p ^ (j + 1) : ℕ) : ℤ) := by
      change (C : ℤ) ≤ _ - 2 * (n : ℤ)
      rw [hcastE]
      exact_mod_cast Nat.le_of_not_lt hlow
    have hTZ : (∑ d ∈ u.properDivisors, (d : ℤ)) = (T : ℤ) := by simp [T]
    have hbig : (2 * (G : ℤ) + 1) * (2 * (C : ℤ) + 8 * (G : ℤ) + 8) ≤
        ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      exact_mod_cast hwidth
    have hdefZ : (2 : ℤ) ≤ (u : ℤ) - ∑ d ∈ u.properDivisors, (d : ℤ) := by
      rw [hTZ]
      omega
    refine certified_prime_power hu hp hc hp3 hprim (C : ℤ) (G : ℤ)
      (by omega) (by omega) high hbig (fun _ => hdefZ) ?_ ?_ hw
    · intro y hy hy'
      rw [hTZ] at hy'
      have hyn : y = (y.toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      obtain ⟨t, ht, hs'⟩ := hcover y.toNat (by omega) (by omega)
      refine ⟨t, ht, ?_⟩
      rw [hyn, ← Nat.cast_sum, hs']
    · intro k hk hk'
      rw [hTZ] at hk'
      have hkn : k = (k.toNat : ℤ) := (Int.toNat_of_nonneg hk).symm
      obtain ⟨i, hi, hik, t, ht, hs'⟩ := attained_below_of_gapUpTo
        (gapUpTo_of_central_and_low hG hT hcover hdense) hG (k := k.toNat) (by omega)
      refine ⟨(i : ℤ), ⟨t, ht, ?_⟩, by omega, by omega⟩
      rw [← Nat.cast_sum, hs']

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def lastPrimeBoxOk (B : ℕ) (b : Box) (G k : ℕ) : Bool :=
  let fs := b.minimum
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  let D := 2 * u - s
  let q := (2 * u - 1) / D
  let pre := fs.take k
  let data := buildCentralCover pre
  let C := data.low
  let bits := subsetBits data.seed
  decide (1 < u ∧ 0 < G ∧ 0 < C ∧ 2 ≤ D ∧ b.remaining = 1 ∧
    (2 * G + 1) * (2 * C + 8 * G + 8) ≤ T ∧
    2 * C ≤ divisorSum pre - number pre) &&
  b.slots.all Slot.fixed &&
  data.ok (number pre) (divisorSum pre - number pre) &&
  lowDensityOk data.seed C G &&
  knownTailLiftOk C G pre (fs.drop k) &&
  (List.range C).all (fun E => decide (E = 0) || bits.testBit E ||
    decide ((s - E) % D ≠ 0 ∧ (q < b.next ∨ q % 2 = 0 ∨ B ≤ u * q ^ 2 ∨
      s + E * (q - 1) < (2 * u - D * q) * q ^ 2)))

private theorem coordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

theorem lastPrimeBoxOk_closes {B G k : ℕ} {b : Box}
    (hok : lastPrimeBoxOk B b G k = true) : b.ClosedBelow B := by
  dsimp only [lastPrimeBoxOk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hu, hG, hC, hD, hr, hwidth, hpre⟩, hfixed⟩, hdata⟩, hden⟩, htail⟩, hlow⟩ := hok
  intro xs ys ⟨hfit, htailFit, hlen⟩ hv hB hw hprim
  have hxs : xs = b.minimum := coordinates_eq_of_fixed hfit hfixed
  subst xs
  have hyLen : ys.length = 1 := hlen.trans hr
  obtain ⟨⟨p, a⟩, rfl⟩ : ∃ y : ℕ × ℕ, ys = [y] := by
    cases ys with
    | nil => simp at hyLen
    | cons y rest =>
      have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
      exact ⟨y, by rw [he]⟩
  obtain ⟨hpNext, hp3, hp, hodd, ha, _⟩ := htailFit
  have hnum : number (b.minimum ++ [(p, a)]) = number b.minimum * p ^ a := by
    rw [number_append, number_cons]
    simp only [show number [] = 1 from rfl, mul_one]
  rw [hnum] at hB hw hprim
  have hvm := primeCoordinates_left hv
  have hsum := divisorSum_eq hvm
  have hproperSum := properSum_of_validCoordinates hvm
  have hsub := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := number b.minimum)
  have hc : (number b.minimum).Coprime p := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hp hvm.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (p, a) (by simp)).ne.symm
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hvm hdata hpre hC hG hden htail
  rw [← hproperSum] at hcover hwidth
  have hdef : 2 ≤ number b.minimum - ∑ d ∈ (number b.minimum).properDivisors, d := by
    rw [hsum, hsub] at hD
    omega
  refine lastPrime_not_weird_of_small_excess_check hu hp hp3 hc ha hB hprim hC hG
    hwidth hdef hcover ((lowDensityOk_sound hnd hden).mono hseed) ?_ hw
  dsimp only
  intro E hE0 hEC
  obtain h0 | hbit | ⟨hrem, hprime⟩ :=
    (by
      have h := hlow E (List.mem_range.mpr hEC)
      simpa only [Bool.or_eq_true, decide_eq_true_eq, or_assoc] using h :
        E = 0 ∨ (subsetBits (buildCentralCover (b.minimum.take k)).seed).testBit E = true ∨
          ((divisorSum b.minimum - E) % (2 * number b.minimum - divisorSum b.minimum) ≠ 0 ∧ _))
  · omega
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · rw [← hsum]
    refine Or.inr ⟨hrem, ?_⟩
    rcases hprime with h | h | h | h
    · exact Or.inl (fun he => (h.not_ge (he ▸ hpNext)).elim)
    · refine Or.inl fun he => ?_
      obtain ⟨i, hi⟩ := hodd
      rw [← he] at h
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readLastPrimePruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 128 :: 0 :: tail => do
    let (G, tail) ← readVarNat 64 tail
    let (k, tail) ← readVarNat 64 tail
    if lastPrimeBoxOk B b G k then some (true, tail) else none
  | _ => (boundedPalettePruningWith true).verify b data

def lastPrimePruning (B : ℕ) : BoundedBranchPruning B where
  verify := readLastPrimePruning B
  sound := by
    intro b data tail h
    unfold readLastPrimePruning at h
    split at h
    · obtain ⟨⟨G, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · exact lastPrimeBoxOk_closes ‹_›
      · contradiction
    · exact closedBelow_of_closed ((boundedPalettePruningWith true).sound h) B

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def splitPivot {α : Type} : List α → ℕ → Option (List α × α × List α)
  | [], _ => none
  | a :: as, 0 => some ([], a, as)
  | a :: as, i + 1 =>
    (splitPivot as i).map fun (left, pivot, right) => (a :: left, pivot, right)

private theorem splitPivot_rel {α β : Type} {rel : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ rel as bs) (i : ℕ)
    {left : List α} {s : α} {right : List α}
    (hs : splitPivot as i = some (left, s, right)) :
    as = left ++ s :: right ∧
      ∃ ys x zs, bs = ys ++ x :: zs ∧ List.Forall₂ rel left ys ∧
        rel s x ∧ List.Forall₂ rel right zs := by
  induction h generalizing i left s right with
  | nil => simp [splitPivot] at hs
  | @cons a b as bs hab habs ih =>
    cases i with
    | zero =>
      simp only [splitPivot, Option.some.injEq, Prod.mk.injEq] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, [], b, bs, rfl, .nil, hab, habs⟩
    | succ i =>
      cases hp : splitPivot as i with
      | none => simp [splitPivot, hp] at hs
      | some triple =>
        obtain ⟨ls, p, rs⟩ := triple
        simp only [splitPivot, hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        rcases hs with ⟨rfl, rfl, rfl⟩
        obtain ⟨has, ys, x, zs, hbs, hy, hx, hz⟩ := ih i hp
        exact ⟨congrArg (List.cons a) has, b :: ys, x, zs,
          congrArg (List.cons b) hbs, .cons hab hy, hx, hz⟩

private def capCoordinates (room : ℕ) (left : List Slot) (pivot : Slot) (right : List Slot)
    (raise : ℕ) : Coordinates :=
  left.map (exponentCapSlot room) ++
    (pivot.prime, pivot.exponent + raise) :: right.map (exponentCapSlot room)

def capNonabundant (cs : Coordinates) : Bool :=
  decide (divisorSum cs ≤ 2 * number cs)

def jointExponentCapOk (B : ℕ) (b : Box) (i threshold : ℕ) : Bool :=
  match splitPivot (exponentCapSlots b) i with
  | none => false
  | some (left, pivot, right) =>
    let room := exponentBudget B b
    (decide (0 < threshold ∧ threshold ≤ Nat.log pivot.prime room) && !pivot.fixed) &&
      capNonabundant (capCoordinates room left pivot right (threshold - 1)) &&
      capNonabundant (capCoordinates (room / pivot.prime ^ threshold) left pivot right
        (Nat.log pivot.prime room))

def exponentCost : List Slot → Coordinates → ℕ
  | s :: ss, x :: xs => s.prime ^ (x.2 - s.exponent) * exponentCost ss xs
  | _, _ => 1

theorem cost_pos_and_bound {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ NumericalFit ss xs) :
    0 < number (ss.map Slot.minimum) ∧ 0 < exponentCost ss xs ∧
      number (ss.map Slot.minimum) * exponentCost ss xs ≤ number xs := by
  induction h with
  | nil => decide
  | @cons s x ss xs hx h ih =>
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have he := hx.2.2.1
    obtain ⟨hm, hc, hbound⟩ := ih
    simp only [List.map_cons, number_cons, Slot.minimum, exponentCost]
    refine ⟨Nat.mul_pos (pow_pos hp _) hm, Nat.mul_pos (pow_pos hp _) hc, ?_⟩
    calc
      s.prime ^ s.exponent * number (ss.map Slot.minimum) *
          (s.prime ^ (x.2 - s.exponent) * exponentCost ss xs) =
        (s.prime ^ s.exponent * s.prime ^ (x.2 - s.exponent)) *
          (number (ss.map Slot.minimum) * exponentCost ss xs) := by ac_rfl
      _ = s.prime ^ x.2 * (number (ss.map Slot.minimum) * exponentCost ss xs) := by
        rw [← pow_add, Nat.add_sub_of_le he]
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hx.2.1 _) hbound

def indexProduct (cs : Coordinates) : ℚ :=
  (cs.map fun x => index x.1 x.2).prod

theorem indexProduct_cap {ss : List Slot} {xs : Coordinates} {room : ℕ}
    (hf : List.Forall₂ NumericalFit ss xs) (hc : exponentCost ss xs ≤ room) :
    indexProduct xs ≤ indexProduct (ss.map (exponentCapSlot room)) := by
  induction hf with
  | nil => exact le_rfl
  | @cons s x ss xs hx hf ih =>
    obtain ⟨_, ht, _⟩ := cost_pos_and_bound hf
    have hp : 0 < s.prime := Nat.zero_lt_one.trans hx.1
    have hd : 0 < s.prime ^ (x.2 - s.exponent) := pow_pos hp _
    change s.prime ^ (x.2 - s.exponent) * exponentCost ss xs ≤ room at hc
    have hhead := (Nat.le_mul_of_pos_right _ ht).trans hc
    have htail := (Nat.le_mul_of_pos_left _ hd).trans hc
    have he : x.2 ≤ (exponentCapSlot room s).2 := by
      cases hs : s.fixed
      · have hl := Nat.le_log_of_pow_le hx.1 hhead
        have he := hx.2.2.1
        simp only [exponentCapSlot, hs, Bool.false_eq_true, if_false]
        omega
      · simpa [exponentCapSlot, hs] using (hx.2.2.2 hs).ge
    simp only [indexProduct, List.map_cons, List.prod_cons]
    exact mul_le_mul (index_le_of_numericalFit hx he) (ih htail)
      (coordinate_prod_nonneg xs) (index_nonneg _ _)

private theorem cost_append {ls rs : List Slot} {ys zs : Coordinates}
    (h : List.Forall₂ NumericalFit ls ys) :
    exponentCost (ls ++ rs) (ys ++ zs) = exponentCost ls ys * exponentCost rs zs := by
  induction h with
  | nil => simp [exponentCost]
  | cons hx _ ih => simp only [List.cons_append, exponentCost, ih, Nat.mul_assoc]

private theorem jointCaps_sound {B : ℕ} {b : Box} {xs ys : Coordinates} {i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hfit : b.Matches xs ys) (hsize : number (xs ++ ys) < B)
    (hcheck : jointExponentCapOk B b i threshold = true) :
    ∃ cs, indexProduct (xs ++ ys) ≤ indexProduct cs ∧ capNonabundant cs = true := by
  cases hp : splitPivot (exponentCapSlots b) i with
  | none => simp [jointExponentCapOk, hp] at hcheck
  | some triple =>
    obtain ⟨left, pivot, right⟩ := triple
    simp only [jointExponentCapOk, hp, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hlo⟩, hhi⟩ := hcheck
    have hf := numericalFit_of_matches hnext hodd hfit
    obtain ⟨hslots, before, actual, after, hactual, hb, hx, ha⟩ := splitPivot_rel hf i hp
    let room := exponentBudget B b
    have hcost : exponentCost (exponentCapSlots b) (xs ++ ys) ≤ room := by
      obtain ⟨hpos, _, hbound⟩ := cost_pos_and_bound hf
      apply (Nat.le_div_iff_mul_le (exponentCapSlots_minimum_eq b ▸ hpos)).2
      rw [← exponentCapSlots_minimum_eq, Nat.mul_comm]
      exact hbound.trans (by omega)
    let w := pivot.prime ^ (actual.2 - pivot.exponent)
    let l := exponentCost left before
    let r := exponentCost right after
    have hjoint : l * w * r ≤ room := by
      simpa only [hslots, hactual, cost_append hb, exponentCost, Nat.mul_assoc, w, l, r] using hcost
    have hlpos : 0 < l := (cost_pos_and_bound hb).2.1
    have hrpos : 0 < r := (cost_pos_and_bound ha).2.1
    have hp0 : 0 < pivot.prime := Nat.zero_lt_one.trans hx.1
    have hwpos : 0 < w := pow_pos hp0 _
    have hlo_cap : l ≤ room := (Nat.le_mul_of_pos_right _ hwpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hro_cap : r ≤ room := (Nat.le_mul_of_pos_left _ (Nat.mul_pos hlpos hwpos)).trans hjoint
    have hw_cap : w ≤ room := (Nat.le_mul_of_pos_left _ hlpos).trans
      ((Nat.le_mul_of_pos_right _ hrpos).trans hjoint)
    have hcombine (R e : ℕ) (hl : l ≤ R) (hr : r ≤ R)
        (he : actual.2 ≤ pivot.exponent + e) :
        indexProduct (xs ++ ys) ≤ indexProduct (capCoordinates R left pivot right e) := by
      have hleft := indexProduct_cap hb hl
      have hright := indexProduct_cap ha hr
      have hpivot := index_le_of_numericalFit hx he
      rw [hactual]
      simp only [capCoordinates, indexProduct, List.map_append, List.prod_append,
        List.map_cons, List.prod_cons] at hleft hright ⊢
      exact mul_le_mul hleft
        (mul_le_mul hpivot hright (coordinate_prod_nonneg after) (index_nonneg _ _))
        (mul_nonneg (index_nonneg _ _) (coordinate_prod_nonneg after))
        (coordinate_prod_nonneg (left.map (exponentCapSlot R)))
    by_cases hbelow : actual.2 < pivot.exponent + threshold
    · exact ⟨_, hcombine room (threshold - 1) hlo_cap hro_cap (by omega), hlo⟩
    · have hpower : pivot.prime ^ threshold ≤ w := Nat.pow_le_pow_right hp0 (by omega)
      have hcharge : pivot.prime ^ threshold * (l * r) ≤ room := by
        calc
          pivot.prime ^ threshold * (l * r) ≤ w * (l * r) :=
            Nat.mul_le_mul_right _ hpower
          _ = l * w * r := by ac_rfl
          _ ≤ room := hjoint
      have hroom : l * r ≤ room / pivot.prime ^ threshold :=
        (Nat.le_div_iff_mul_le (pow_pos hp0 _)).2 (by rw [Nat.mul_comm]; exact hcharge)
      have hlog : actual.2 - pivot.exponent ≤ Nat.log pivot.prime room :=
        Nat.le_log_of_pow_le hx.1 hw_cap
      have hbase := hx.2.2.1
      exact ⟨_, hcombine _ (Nat.log pivot.prime room)
        ((Nat.le_mul_of_pos_right _ hrpos).trans hroom)
        ((Nat.le_mul_of_pos_left _ hlpos).trans hroom) (by omega), hhi⟩

theorem jointExponentCapOk_closes {b : Box} {B i threshold : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next)
    (hcheck : jointExponentCapOk B b i threshold = true) : b.ClosedBelow B := by
  intro xs ys hmatch hcoords hsize hw _
  obtain ⟨cs, hle, hcap⟩ := jointCaps_sound hnext hodd hmatch hsize hcheck
  unfold indexProduct at hle
  rw [coordinate_index_eq, coordinate_index_eq, divisorSum_eq hcoords, ← Nat.abundancyIndex] at hle
  have hc : (divisorSum cs : ℚ) ≤ 2 * number cs := by
    exact_mod_cast (of_decide_eq_true hcap : divisorSum cs ≤ 2 * number cs)
  have hz : (0 : ℚ) ≤ number cs := by positivity
  have hupper : (divisorSum cs : ℚ) / number cs ≤ 2 := by
    refine (div_le_div_of_nonneg_right hc hz).trans ?_
    by_cases h0 : (number cs : ℚ) = 0 <;> simp [h0]
  exact (Nat.abundant_iff_two_lt_abundancyIndex.mp hw.1).not_ge (hle.trans hupper)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readJointExponentPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with

  | 129 :: 0 :: tail => do
    let (i, tail) ← readVarNat 64 tail
    let (threshold, tail) ← readVarNat 64 tail
    if 1 < b.next ∧ Odd b.next ∧ jointExponentCapOk B b i threshold = true then
      some (true, tail)
    else none
  | _ => (lastPrimePruning B).verify b data

def jointExponentPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readJointExponentPruning B
  sound := by
    intro b data tail h
    unfold readJointExponentPruning at h
    split at h
    · obtain ⟨⟨i, rest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨threshold, remaining⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      dsimp only at he
      split at he
      · rename_i hcheck
        exact jointExponentCapOk_closes hcheck.1 hcheck.2.1 hcheck.2.2
      · contradiction
    · exact (lastPrimePruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem twoTail_factorization {u s p q E : ℕ}
    (hp : s * (p + 1) < 2 * (u * p)) (hq : s * (q + 1) < 2 * (u * q))
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    let δ := 2 * u - s
    let x := δ * p - s
    let y := δ * q - s
    0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E := by
  dsimp only
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  change 0 < δ ∧ 0 < x ∧ 0 < y ∧ x * y = 2 * u * s - δ * E
  have hs : s < 2 * u := by
    by_contra! h
    have hm := Nat.mul_le_mul_right p h
    rw [Nat.mul_add] at hp
    nlinarith [hm]
  have hδ : δ + s = 2 * u := Nat.sub_add_cancel hs.le
  have hdiff {r : ℕ} (hr : s * (r + 1) < 2 * (u * r)) : s < δ * r := by
    have hmul := congrArg (· * r) hδ
    rw [Nat.add_mul] at hmul
    rw [Nat.mul_add, Nat.mul_one] at hr
    nlinarith
  have hxp := hdiff hp
  have hyq := hdiff hq
  have hx : x + s = δ * p := Nat.sub_add_cancel hxp.le
  have hy : y + s = δ * q := Nat.sub_add_cancel hyq.le
  have hmain : x * y + δ * E = 2 * u * s := by
    zify at hδ hx hy he ⊢
    linear_combination
      - (δ : ℤ) * he + ((δ : ℤ) * p * q + s) * hδ +
      (y : ℤ) * hx + ((δ : ℤ) * p - s) * hy
  exact ⟨Nat.sub_pos_of_lt hs, Nat.sub_pos_of_lt hxp, Nat.sub_pos_of_lt hyq, by omega⟩

theorem twoTail_dvd_of_excess {u p q E : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdefp : (u * p).Deficient) (hdefq : (u * q).Deficient)
    (he : (∑ d ∈ (u * p * q).divisors, d) = 2 * (u * p * q) + E) :
    let s := ∑ d ∈ u.divisors, d
    let δ := 2 * u - s
    let x := δ * p - s
    let K := 2 * u * s - δ * E
    0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
      p = (x + s) / δ ∧ q = (K / x + s) / δ := by
  let s := ∑ d ∈ u.divisors, d
  let δ := 2 * u - s
  let x := δ * p - s
  let y := δ * q - s
  let K := 2 * u * s - δ * E
  change 0 < δ ∧ 0 < x ∧ 0 < K ∧ x ∣ K ∧ x * x ≤ K ∧
    p = (x + s) / δ ∧ q = (K / x + s) / δ
  have primeSum {r : ℕ} (hr : r.Prime) : (∑ d ∈ r.divisors, d) = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have factor {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) :
      (∑ d ∈ (u * r).divisors, d) = s * (r + 1) := by
    rw [hc.sum_divisors_mul, primeSum hr]
  have reduced {r : ℕ} (hr : r.Prime) (hc : u.Coprime r) (hd : (u * r).Deficient) :
      s * (r + 1) < 2 * (u * r) := by
    rw [← factor hr hc, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, factor hp hup, primeSum hq] at he
  obtain ⟨hδ, hx, hy, hxy⟩ :=
    twoTail_factorization (reduced hp hup hdefp) (reduced hq huq hdefq) he
  change 0 < x at hx
  change 0 < y at hy
  change x * y = K at hxy
  have hxs : x + s = δ * p := Nat.sub_add_cancel (Nat.lt_of_sub_pos hx).le
  have hys : y + s = δ * q := Nat.sub_add_cancel (Nat.lt_of_sub_pos hy).le
  refine ⟨hδ, hx, hxy ▸ Nat.mul_pos hx hy, ⟨y, hxy.symm⟩, ?_, ?_, ?_⟩
  · rw [← hxy]
    exact Nat.mul_le_mul_left x (Nat.sub_le_sub_right (Nat.mul_le_mul_left δ hpq.le) s)
  · rw [hxs, Nat.mul_comm δ p, Nat.mul_div_cancel _ hδ]
  · rw [← hxy, Nat.mul_comm x y, Nat.mul_div_cancel _ hx, hys, Nat.mul_comm δ q,
      Nat.mul_div_cancel _ hδ]

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

theorem twoTail_sigma {u p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q) :
    ∑ d ∈ (u * p * q).divisors, d = (∑ d ∈ u.divisors, d) * (p + 1) * (q + 1) := by
  have primeSum {r : ℕ} (hr : r.Prime) : ∑ d ∈ r.divisors, d = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (Nat.sum_divisors_prime_pow (k := 1) (f := id) hr)
  have hmul : (u * p).Coprime q := huq.mul_left (hp.coprime_iff_not_dvd.mpr
    fun hd => hp.ne_one (((Nat.dvd_prime hq).mp hd).resolve_right hpq.ne))
  rw [hmul.sum_divisors_mul, hup.sum_divisors_mul, primeSum hp, primeSum hq]

theorem twoTail_excess_affine {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hp : s ≤ (2 * u - s) * p)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    (2 * u - s) * p - s ∣ s * (p + 1) - E := by
  have hd := Nat.sub_add_cancel hs
  have hx := Nat.sub_add_cancel hp
  let D := 2 * u - s
  let x := D * p - s
  change D + s = 2 * u at hd
  change x + s = D * p at hx
  have h : x * q + E = s * (p + 1) := by
    zify at hd hx he ⊢
    linear_combination -he + (p * q : ℤ) * hd + (q : ℤ) * hx
  refine ⟨q, ?_⟩
  change s * (p + 1) - E = x * q
  omega

theorem twoTail_excess_congruences {u s p q E : ℕ} (hs : s ≤ 2 * u)
    (hu : Odd u) (hp : Odd p) (hq : Odd q)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E) :
    E % Nat.gcd (2 * u - s) s = 0 ∧ E % 4 = 2 := by
  let M := Nat.gcd (2 * u - s) s
  have hd : M ∣ 2 * u - s := Nat.gcd_dvd_left _ _
  have hσ : M ∣ s := Nat.gcd_dvd_right _ _
  have h2u : M ∣ 2 * u := Nat.sub_add_cancel hs ▸ Nat.dvd_add hd hσ
  have h2n : M ∣ 2 * (u * p * q) := by
    simpa only [Nat.mul_assoc] using
      (h2u.trans (dvd_mul_right _ p)).trans (dvd_mul_right _ q)
  have hσn : M ∣ s * (p + 1) * (q + 1) :=
    (hσ.trans (dvd_mul_right _ (p + 1))).trans (dvd_mul_right _ (q + 1))
  have hE : M ∣ E := by
    have hsub := Nat.dvd_sub hσn h2n
    rwa [he, Nat.add_sub_cancel_left] at hsub
  refine ⟨Nat.mod_eq_zero_of_dvd hE, ?_⟩
  have h4 : 4 ∣ s * (p + 1) * (q + 1) := by
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨s * (a + 1) * (b + 1), ?_⟩
    rw [ha, hb]
    ring
  obtain ⟨j, hj⟩ := h4
  obtain ⟨k, hk⟩ := (hu.mul hp).mul hq
  omega

theorem twoTail_head_le_of_certificate {B u p q E H : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hgap : p + 2 ≤ q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (hdp : (u * p).Deficient) (hdq : (u * q).Deficient)
    (he : ∑ d ∈ (u * p * q).divisors, d = 2 * (u * p * q) + E)
    (hepos : 0 < E) (hsize : u * p * q < B)
    (hcert : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      let x := D * (H + 1) - s
      B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x) :
    p ≤ H := by
  by_contra! h
  have hp' : H + 1 ≤ p := h
  rcases hcert with hs | hf
  · exact hsize.not_ge (hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp')
      ((Nat.add_le_add_right hp' 2).trans hgap)))
  · let s := ∑ d ∈ u.divisors, d
    let D := 2 * u - s
    obtain ⟨hD, _, hK, _, hsq, _, _⟩ := twoTail_dvd_of_excess hp hq hpq hup huq hdp hdq he
    have hx : D * (H + 1) - s ≤ D * p - s :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_left D hp') s
    have hle := hf.trans ((Nat.mul_le_mul hx hx).trans hsq)
    have hDE : 0 < D * E := Nat.mul_pos hD hepos
    change 0 < 2 * u * s - D * E at hK
    change 2 * u * s ≤ 2 * u * s - D * E at hle
    omega

theorem twoTail_larger_le_of_certificate {B u s p q E L Q : ℕ}
    (hlo : L ≤ p) (hpq : p < q) (hs : s ≤ 2 * u)
    (hL : s < (2 * u - s) * L) (hE : 0 < E) (hsize : u * p * q < B)
    (he : s * (p + 1) * (q + 1) = 2 * (u * p * q) + E)
    (hcert : B ≤ u * L * (Q + 1) ∨
      s * (L + 1) ≤ ((2 * u - s) * L - s) * (Q + 1)) :
    q ≤ Q := by
  by_contra! h
  have hq : Q + 1 ≤ q := h
  rcases hcert with hsiz | hr
  · exact hsize.not_ge (hsiz.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlo) hq))
  · let D := 2 * u - s
    let x := D * L - s
    let y := D * q - s
    have hy0 : s ≤ D * q :=
      (Nat.le_of_lt hL).trans (Nat.mul_le_mul_left D (hlo.trans hpq.le))
    have hD : D + s = 2 * u := Nat.sub_add_cancel hs
    have hx : x + s = D * L := Nat.sub_add_cancel hL.le
    have hy : y + s = D * q := Nat.sub_add_cancel hy0
    have hcross := hr.trans (Nat.mul_le_mul_left x hq)
    change s * (L + 1) ≤ x * q at hcross
    have hleft : s * (q + 1) ≤ y * L := by
      zify at hcross hx hy ⊢
      linear_combination hcross + (q : ℤ) * hx - (L : ℤ) * hy
    have hright : y * p + E = s * (q + 1) := by
      zify at he hD hy ⊢
      linear_combination -he + (p * q : ℤ) * hD + (p : ℤ) * hy
    have hmono := Nat.mul_le_mul_left y hlo
    omega

theorem twoTail_not_weird_of_filtered_band {u p q C : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hup : u.Coprime p) (huq : u.Coprime q)
    (huo : Odd u) (hpo : Odd p) (hqo : Odd q)
    (hdefp : (u * p).Deficient) (hC : C ≤ u * p * q)
    (hcover : Covered (u * p * q).properDivisors C
      ((∑ d ∈ (u * p * q).properDivisors, d) - C))
    (hlow : let s := ∑ d ∈ u.divisors, d
      let D := 2 * u - s
      ∀ E, 0 < E → E < C → E % (Nat.gcd D s) = 0 → E % 4 = 2 →
        HasSubsetSum u.properDivisors E ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0) :
    ¬ (u * p * q).Weird := by
  intro hw
  apply hw.2
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  let s := ∑ d ∈ u.divisors, d
  let D := 2 * u - s
  change C ≤ n at hC
  change Covered n.properDivisors C (T - C) at hcover
  have ha : n < T := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have he : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [← twoTail_sigma hp hq hpq hup huq, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hdef : s * (p + 1) < 2 * (u * p) := by
    have hsum := hup.sum_divisors_mul
    have hpp : ∑ d ∈ p.divisors, d = p + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (Nat.sum_divisors_prime_pow (k := 1) (f := id) hp)
    change (∑ d ∈ (u * p).divisors, d) = s * (∑ d ∈ p.divisors, d) at hsum
    rw [hpp, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
    change (∑ d ∈ (u * p).properDivisors, d) < u * p at hdefp
    omega
  have hs : s ≤ 2 * u := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h.le
    rw [Nat.mul_add] at hdef
    nlinarith
  have hpD : s ≤ D * p := by
    have hh := congrArg (· * p) (Nat.sub_add_cancel hs)
    change (D + s) * p = (2 * u) * p at hh
    rw [Nat.add_mul] at hh
    rw [Nat.mul_add, Nat.mul_one] at hdef
    nlinarith
  have hsubset : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · obtain ⟨hmod, h4⟩ := twoTail_excess_congruences hs huo hpo hqo he
      rcases hlow E hE hEC hmod h4 with ⟨t, ht, hsum⟩ | hrem
      · exact ⟨t, ht.trans (properDivisors_subset_of_dvd hw.1.pos
          ⟨p * q, by simp [n, Nat.mul_assoc]⟩), hsum⟩
      · exact (hrem (Nat.mod_eq_zero_of_dvd (twoTail_excess_affine hs hpD he))).elim
    · exact hcover E (by omega) (by dsimp [E]; omega)
  obtain ⟨t, ht, hsum⟩ := hsubset
  refine ⟨hw.1.pos, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hdiff := sum_sdiff (f := fun v : ℕ => v) ht
  change (∑ d ∈ n.properDivisors \ t, d) + (∑ d ∈ t, d) = T at hdiff
  dsimp [E] at hsum
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailHoles (C M bits : ℕ) : List ℕ :=
  (List.range C).filter fun E => decide (E % M = 0 ∧ E % 4 = 2) && !bits.testBit E

def twoTailRemaindersOk (s D L H C bits : ℕ) : Bool :=
  (twoTailHoles C (Nat.gcd D s) bits).all fun E =>
    (List.range ((H - L) / 2 + 1)).all fun i =>
      let p := L + 2 * i
      decide ((s * (p + 1) - E) % (D * p - s) ≠ 0)

private theorem liftPairOk_of_endpoints {fs : Coordinates} {L H Q C G p q : ℕ}
    (hC : 0 < C) (hs : number fs ≤ divisorSum fs)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q) (hp : 0 < p)
    (hhead : H * G + 2 * C ≤ divisorSum fs - number fs + 1)
    (hsize : number fs + 2 * C ≤ (L + 1) * (divisorSum fs - number fs) + 1)
    (htail : Q * G + 2 * C ≤ L * (divisorSum fs - number fs) + divisorSum fs + 1) :
    knownTailLiftOk C G fs [(p, 1), (q, 1)] = true := by
  let u := number fs
  let s := divisorSum fs
  let T := s - u
  have hsum : T + u = s := Nat.sub_add_cancel hs
  have hmul := congrArg (· * p) hsum
  rw [Nat.add_mul] at hmul
  have hT : s * (1 + p) - u * p = p * T + s := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm p T]
    omega
  have hhead' : p * G + 2 * C ≤ T + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hpHi) _).trans hhead
  have hsize' : u + 2 * C ≤ (p + 1) * T + 1 :=
    hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right T (Nat.succ_le_succ hpLo)) 1)
  change Q * G + 2 * C ≤ L * T + s + 1 at htail
  have htail' : q * G + 2 * C ≤ p * T + s + 1 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right G hqHi) _).trans
      (htail.trans (by
        have hm := Nat.mul_le_mul_right T hpLo
        omega))
  let loss := 2 * C - 1
  have hLoss : loss + 1 = 2 * C := by dsimp [loss]; omega
  have hsizeLoss : u + loss ≤ (p + 1) * T := by omega
  have hscaled := Nat.mul_le_mul_left p hsizeLoss
  rw [Nat.mul_add, Nat.mul_comm p u] at hscaled
  have hLossScaled := Nat.le_mul_of_pos_left loss hp
  have hqSize : u * p + 2 * C ≤ (q + 1) * (p * T + s) + 1 := by
    have hstep : p * ((p + 1) * T) ≤ (q + 1) * (p * T + s) := by
      calc
        p * ((p + 1) * T) = (p + 1) * (p * T) := by ac_rfl
        _ ≤ (q + 1) * (p * T + s) :=
          Nat.mul_le_mul (Nat.succ_le_succ hpq.le) (Nat.le_add_right _ _)
    omega
  simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq, and_true]
  refine ⟨⟨hhead', hsize'⟩, ?_⟩
  rw [number_append, divisorSum_append]
  rw [show number [(p, 1)] = p by simp [number],
    show divisorSum [(p, 1)] = 1 + p by simp [divisorSum, powerSum]]
  change (q * G + 2 * C ≤ s * (1 + p) - u * p + 1 ∧
    u * p + 2 * C ≤ (q + 1) * (s * (1 + p) - u * p) + 1)
  rw [hT]
  exact ⟨htail', hqSize⟩

theorem twoTailRemaindersOk_sound {s D L H C p : ℕ} {seed : List ℕ}
    (hL : Odd L) (hp : Odd p) (hpLo : L ≤ p) (hpHi : p ≤ H)
    (hok : twoTailRemaindersOk s D L H C (subsetBits seed) = true) :
    ∀ E < C, E % Nat.gcd D s = 0 → E % 4 = 2 →
      (subsetBits seed).testBit E = true ∨ (s * (p + 1) - E) % (D * p - s) ≠ 0 := by
  intro E hEC hmod h4
  by_cases hbit : (subsetBits seed).testBit E = true
  · exact Or.inl hbit
  right
  have hE : E ∈ twoTailHoles C (Nat.gcd D s) (subsetBits seed) := by
    simp [twoTailHoles, List.mem_filter, hEC, hmod, h4, hbit]
  let i := (p - L) / 2
  have hi : L + 2 * i = p := by
    obtain ⟨a, ha⟩ := hL
    obtain ⟨b, hb⟩ := hp
    dsimp [i]
    omega
  have himem : i ∈ List.range ((H - L) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [i]
    omega
  unfold twoTailRemaindersOk at hok
  have check := List.all_eq_true.mp (List.all_eq_true.mp hok E hE) i himem
  exact of_decide_eq_true (by simpa only [hi] using check)

theorem twoTail_no_weird_of_prefix_band {b : Box} {L H Q G k p q : ℕ}
    (hcore : PrimeCoordinates b.minimum)
    (hfull : PrimeCoordinates (b.minimum ++ [(p, 1), (q, 1)]))
    (hup : (number b.minimum).Coprime p) (huq : (number b.minimum).Coprime q)
    (huo : Odd (number b.minimum)) (hL : Odd L)
    (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpLo : L ≤ p) (hpHi : p ≤ H) (hqHi : q ≤ Q) (hpq : p < q)
    (hdefp : (number b.minimum * p).Deficient) :
    let pre := b.minimum.take k
    let data := buildCentralCover pre
    let C := data.low
    let u := number b.minimum
    let s := divisorSum b.minimum
    let T := s - u
    0 < C → 0 < G → C ≤ u → 2 * C ≤ divisorSum pre - number pre →
    H * G + 2 * C ≤ T + 1 → u + 2 * C ≤ (L + 1) * T + 1 →
    Q * G + 2 * C ≤ L * T + s + 1 →
    data.ok (number pre) (divisorSum pre - number pre) = true →
    lowDensityOk data.seed C G = true → knownTailLiftOk C G pre (b.minimum.drop k) = true →
    twoTailRemaindersOk s (2 * u - s) L H C (subsetBits data.seed) = true →
    ¬ (u * p * q).Weird := by
  intro pre data C u s T hC hG hCu hCT hhead hsize htail hdata hdense hknown hrem
  have hsum := properSum_of_validCoordinates hcore
  have hs : u ≤ s := by
    have hs' := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u)
    rw [← divisorSum_eq hcore] at hs'
    change s = _ at hs'
    omega
  obtain ⟨hcover, hnd, hseed⟩ :=
    prefixCoverFromData hcore hdata hCT hC hG hdense hknown
  have hCT' : 2 * C ≤ ∑ d ∈ u.properDivisors, d := by
    have hp := primeCoordinates_left ((List.take_append_drop k b.minimum).symm ▸ hcore :
      PrimeCoordinates (b.minimum.take k ++ b.minimum.drop k))
    have hdvd : number pre ∣ u := by
      dsimp only [u, pre]
      conv_rhs => rw [← List.take_append_drop k b.minimum, number_append]
      exact dvd_mul_right _ _
    have hsub := properDivisors_subset_of_dvd (number_pos hcore.1) hdvd
    have hsmall := properSum_of_validCoordinates hp
    exact (hsmall.symm ▸ hCT).trans (sum_le_sum_of_subset hsub)
  have hd := (lowDensityOk_sound hnd hdense).mono hseed
  have hpqLift := liftPairOk_of_endpoints hC hs hpLo hpHi hqHi hpq hp.pos hhead hsize htail
  have hfullCover := knownTailLiftOk_sound hfull hC hG hCT' hd
    (hsum.symm ▸ hcover) hpqLift
  have hnum : number (b.minimum ++ [(p, 1), (q, 1)]) = u * p * q := by
    rw [number_append]
    simp only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one,
      Nat.mul_assoc, u]
  rw [hnum] at hfullCover
  apply twoTail_not_weird_of_filtered_band hp hq hpq hup huq huo hpo hqo hdefp
    (hCu.trans ((Nat.le_mul_of_pos_right _ hp.pos).trans (Nat.le_mul_of_pos_right _ hq.pos)))
    hfullCover
  dsimp only
  rw [← divisorSum_eq hcore]
  intro E hE hEC hM h4
  rcases twoTailRemaindersOk_sound hL hpo hpLo hpHi hrem E hEC hM h4 with hbit | hn
  · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hnd hbit
    exact Or.inl ⟨t, ht.trans hseed, hsum⟩
  · exact Or.inr hn

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def twoTailStart (b : Box) : ℕ :=
  firstAllowedOdd (max b.next (nextThreshold b)) 32

private theorem twoTailStart_odd {b : Box} (hodd : Odd b.next) : Odd (twoTailStart b) := by
  unfold twoTailStart
  apply firstAllowedOdd_odd _ 32
  rcases le_total b.next (nextThreshold b) with h | h
  · simpa only [max_eq_right h] using nextThreshold_odd b
  · simpa only [max_eq_left h] using hodd

private theorem closeBelow_twoTailStart {B : ℕ} {b : Box}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (h : ({b with next := twoTailStart b} : Box).ClosedBelow B) : b.ClosedBelow B := by
  rcases b with ⟨ss, start, r⟩
  change r = 2 at hr
  subst r
  apply closeBelow_jump_next h
  intro p hstart hlt hp hpo
  let b : Box := ⟨ss, start, 2⟩
  have hthreshold : p < nextThreshold b := by
    by_contra! hn
    have hbase : Odd (max b.next (nextThreshold b)) := by
      rcases le_total b.next (nextThreshold b) with hh | hh
      · simpa only [max_eq_right hh] using nextThreshold_odd b
      · simpa only [max_eq_left hh] using hodd
    exact hlt.not_ge (firstAllowedOdd_le_prime hbase hpo hp (max_le hstart hn) 32)
  apply closedBelow_of_closed
  apply close_nondeficient_squarefree_prefix (by decide)
  have hbound := threshold_odd_product_le hpo hthreshold hdef
  have heq := congrArg (· * p) (Nat.sub_add_cancel hdef.le)
  let m := number (ss.map Slot.minimum)
  let s := divisorSum (ss.map Slot.minimum)
  change (2 * m - s) * p ≤ s at hbound
  change ((2 * m - s) + s) * p = (2 * m) * p at heq
  change 2 * m * p ≤ s * (1 + p)
  rw [Nat.add_mul] at heq
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem bandCoordinates_eq_of_fixed {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) (hf : ∀ s ∈ ss, s.fixed = true) :
    xs = ss.map Slot.minimum := by
  induction h with
  | nil => rfl
  | @cons s x ss xs hx _ ih =>
    have hx' : x = s.minimum := Prod.ext hx.2.1.symm (hx.2.2.2 (hf s (by simp))).symm
    rw [List.map_cons, hx', ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))]

private theorem twoTail_exponents_eq_one {B u L p q a e low : ℕ}
    (hL : L ≤ p) (hpq : p + 2 ≤ q) (hp : 0 < p) (hq : 0 < q)
    (ha : 0 < a) (he : 0 < e) (hmin : low ≤ p * q)
    (hbound : B ≤ u * low * L) (hsize : u * p ^ a * q ^ e < B) :
    a = 1 ∧ e = 1 := by
  have hlo : B ≤ u * p * q * L := by
    simpa only [Nat.mul_assoc] using
      hbound.trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left u hmin))
  have hpp : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp ha
  have hqq : q ≤ q ^ e := by simpa using Nat.pow_le_pow_right hq he
  constructor
  · by_contra! h
    have hp2 : p * p ≤ p ^ a := by
      simpa only [pow_two] using Nat.pow_le_pow_right hp (show 2 ≤ a by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      calc
        u * p * q * L = u * (p * L) * q := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _
          ((Nat.mul_le_mul_left _ hL).trans hp2)) hqq
    exact hsize.not_ge (hlo.trans hh)
  · by_contra! h
    have hq2 : q * q ≤ q ^ e := by
      simpa only [pow_two] using Nat.pow_le_pow_right hq (show 2 ≤ e by omega)
    have hh : u * p * q * L ≤ u * p ^ a * q ^ e := by
      rw [Nat.mul_assoc (u * p) q L]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hpp)
        ((Nat.mul_le_mul_left _ (hL.trans (by omega : p ≤ q))).trans hq2)
    exact hsize.not_ge (hlo.trans hh)

private def twoTailCoreOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  let u := number b.minimum
  let s := divisorSum b.minimum
  let T := s - u
  let D := 2 * u - s
  let L := b.next
  let least := u * (tailPrimeFloor L b.remaining).prod
  let x := D * (H + 1) - s
  if B ≤ least then true else
    decide (Odd u ∧ s < D * L ∧ B ≤ least * L ∧
      (B ≤ u * (H + 1) * (H + 1 + 2) ∨ 2 * u * s ≤ x * x)) &&
    b.slots.all Slot.fixed &&
    if H < L then true else
      let pre := b.minimum.take k
      let data := buildCentralCover pre
      let C := data.low
      decide (0 < C ∧ 0 < G ∧ C ≤ u ∧ 2 * C ≤ divisorSum pre - number pre ∧
        H * G + 2 * C ≤ T + 1 ∧ u + 2 * C ≤ (L + 1) * T + 1 ∧
        Q * G + 2 * C ≤ L * T + s + 1 ∧
        (B ≤ u * L * (Q + 1) ∨ s * (L + 1) ≤ (D * L - s) * (Q + 1))) &&
      data.ok (number pre) (divisorSum pre - number pre) &&
      lowDensityOk data.seed C G &&
      knownTailLiftOk C G pre (b.minimum.drop k) &&
      twoTailRemaindersOk s D L H C (subsetBits data.seed)

private theorem twoTailCoreOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hr : b.remaining = 2) (hodd : Odd b.next) (hdef : divisorSum b.minimum < 2 * number b.minimum)
    (hok : twoTailCoreOk B b H Q G k = true) : b.ClosedBelow B := by
  dsimp only [twoTailCoreOk] at hok
  split at hok
  · exact closeBelow_of_ranked_minimum_ge hodd ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨huo, hL, hforce, hheadCut⟩, hf⟩, hband⟩ := hok
  intro xs ys ⟨hfit, ht, hlen⟩ hv hsize hw hprim
  have hxs : xs = b.minimum := bandCoordinates_eq_of_fixed hfit hf
  subst xs
  have hyLen := hlen.trans hr
  obtain ⟨p, a, q, e, rfl⟩ : ∃ p a q e, ys = [(p, a), (q, e)] := by
    cases ys with
    | nil => simp at hyLen
    | cons first ys =>
      obtain ⟨p, a⟩ := first
      cases ys with
      | nil => simp at hyLen
      | cons second rest =>
        obtain ⟨q, e⟩ := second
        have he : rest = [] := List.length_eq_zero_iff.mp (by simpa using hyLen)
        exact ⟨p, a, q, e, by rw [he]⟩
  obtain ⟨hpLo, hp3, hp, hpo, ha, hpq, hq3, hq, hqo, he, _⟩ := ht
  have hnum : number (b.minimum ++ [(p, a), (q, e)]) =
      number b.minimum * p ^ a * q ^ e := by
    rw [number_append]
    simp only [number_cons, show number [] = 1 from rfl, Nat.mul_one, Nat.mul_assoc]
  rw [hnum] at hsize hw hprim
  have hfloor : (tailPrimeFloor b.next b.remaining).prod ≤ p * q := by
    rw [hr]
    have ht' : TailFits b.next [(p, 1), (q, 1)] :=
      ⟨hpLo, hp3, hp, hpo, by decide, hpq, hq3, hq, hqo, by decide, trivial⟩
    have h := tailPrimeFloor_product_le hodd ht' (r := 2) (Nat.le_refl 2)
    simpa only [number_cons, pow_one, show number [] = 1 from rfl, Nat.mul_one] using h
  obtain ⟨rfl, rfl⟩ := twoTail_exponents_eq_one hpLo hpq hp.pos hq.pos ha he hfloor hforce hsize
  simp only [pow_one] at hsize hw hprim
  have hpq' : p < q := by omega
  have hvCore := primeCoordinates_left hv
  let u := number b.minimum
  let s := divisorSum b.minimum
  have hs : s = ∑ d ∈ u.divisors, d := divisorSum_eq hvCore
  have hu : 0 < u := number_pos hvCore.1
  have hxsCoprime {r : ℕ} (hr : r.Prime) (hmem : (r, 1) ∈ ([(p, 1), (q, 1)] : Coordinates)) :
      u.Coprime r := by
    apply Nat.Coprime.symm
    exact coprime_coordinateProduct hr hvCore.1 fun x hx =>
      ((List.pairwise_append.mp hv.2).2.2 x hx (r, 1) hmem).ne.symm
  have hup := hxsCoprime hp (by simp)
  have huq := hxsCoprime hq (by simp)
  have hdefp : (u * p).Deficient := by
    apply hprim
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hp.pos) hq.one_lt⟩
  have hdefq : (u * q).Deficient := by
    apply hprim
    rw [Nat.mul_right_comm u p q]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right
      (Nat.mul_pos hu hq.pos) hp.one_lt⟩
  let n := u * p * q
  let T := ∑ d ∈ n.properDivisors, d
  let E := T - n
  have ha : n < T := hw.1
  have hpos : 0 < E := Nat.sub_pos_of_lt ha
  have hexcess : ∑ d ∈ n.divisors, d = 2 * n + E := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change T + n = 2 * n + E
    dsimp [E]
    omega
  have hpHi : p ≤ H := twoTail_head_le_of_certificate hp hq hpq' hpq hup huq hdefp hdefq
    hexcess hpos hsize (by
      dsimp only
      rw [← hs]
      exact hheadCut)
  split at hband
  · omega
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hband
  obtain ⟨⟨⟨⟨⟨hC, hG, hCu, hCT, hhead, hsizeLift, htail, htailCut⟩,
    hdata⟩, hdens⟩, hknown⟩, hrem⟩ := hband
  have hexcess' : s * (p + 1) * (q + 1) = 2 * n + E := by
    rw [hs, ← twoTail_sigma hp hq hpq' hup huq]
    exact hexcess
  have hqHi := twoTail_larger_le_of_certificate hpLo hpq' hdef.le hL hpos hsize hexcess' htailCut
  exact twoTail_no_weird_of_prefix_band hvCore hv hup huq huo hodd hp hq hpo hqo
    hpLo hpHi hqHi hpq' hdefp
    hC hG hCu hCT hhead hsizeLift htail hdata hdens hknown hrem hw

def twoTailBandOk (B : ℕ) (b : Box) (H Q G k : ℕ) : Bool :=
  decide (b.remaining = 2 ∧ divisorSum b.minimum < 2 * number b.minimum) &&
  twoTailCoreOk B (freezeSizeSlots B {b with next := twoTailStart b}) H Q G k

theorem twoTailBandOk_closes {B : ℕ} {b : Box} {H Q G k : ℕ}
    (hnext : 1 < b.next) (hodd : Odd b.next) (hok : twoTailBandOk B b H Q G k = true) :
    b.ClosedBelow B := by
  simp only [twoTailBandOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hr, hdef⟩, hcheck⟩ := hok
  apply closeBelow_twoTailStart hr hodd hdef
  have h2 : 1 < twoTailStart b :=
    hnext.trans_le ((le_max_left _ _).trans (firstAllowedOdd_ge _ _))
  have ho := twoTailStart_odd hodd
  apply freezeSizeSlots_closes h2 ho
  apply twoTailCoreOk_closes (b := freezeSizeSlots B {b with next := twoTailStart b}) hr ho _ hcheck
  have hm : (freezeSizeSlots B {b with next := twoTailStart b}).minimum = b.minimum := by
    simp only [freezeSizeSlots, Box.minimum, List.map_map]
    rfl
  simpa only [hm] using hdef

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readTwoTailPruning (B : ℕ) (b : Box) (data : List ℕ) :
    Option (Bool × List ℕ) :=
  match data with
  | 130 :: 0 :: rest => do
    let (H, rest) ← readVarNat 64 rest
    let (Q, rest) ← readVarNat 64 rest
    let (G, rest) ← readVarNat 64 rest
    let (k, rest) ← readVarNat 64 rest
    if 1 < b.next ∧ Odd b.next ∧ twoTailBandOk B b H Q G k = true then
      some (true, rest)
    else none
  | _ => (jointExponentPruning B).verify b data

def twoTailPruning (B : ℕ) : BoundedBranchPruning B where
  verify := readTwoTailPruning B
  sound := by
    intro b data tail h
    unfold readTwoTailPruning at h
    split at h
    · obtain ⟨⟨H, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨Q, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨k, rest⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hok
        exact twoTailBandOk_closes hok.1 hok.2.1 hok.2.2
      · contradiction
    · exact (jointExponentPruning B).sound h

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def rawFangClosedBelow (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

private theorem rawTail_eq (ys : Coordinates) (next : ℕ) :
    ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next = TailFits next ys := by
  induction ys generalizing next with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    simp only [List.foldr_cons, TailFits, ih]

theorem box_closedBelow_iff_raw {slots : List (ℕ × ℕ × Bool)} {next remaining bound : ℕ} :
    (⟨slots.map (fun s => ⟨s.1, s.2.1, s.2.2⟩), next, remaining⟩ : Box).ClosedBelow bound ↔
      rawFangClosedBelow slots next remaining bound := by
  simp only [Box.ClosedBelow, Box.Matches, Slot.Fits, PrimeCoordinates, number,
    rawFangClosedBelow, List.forall₂_map_left_iff, rawTail_eq]

end OddWeirdSubproblems
namespace OddWeirdSubproblems
private def cofactorEffectiveLow (bits total : ℕ) : ℕ :=
  let mask := 2 ^ (total / 2 + 1) - 1
  let missing := mask ^^^ (mask &&& bits)
  if missing = 0 then 0 else highestPresent 13 missing 0 + 1

def buildCofactorCover8192 (fs : Coordinates) : CentralCoverData :=
  if number fs = 3675 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 525, 735, 1225], [], 18, 3375⟩ else
  if number fs = 25725 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 343, 525, 735, 1029, 1225, 1715], [3675, 5145], 18, 6462⟩ else
  if number fs = 180075 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 343, 525, 735, 1029, 1225, 1715], [2401, 3675, 5145, 7203, 8575, 12005, 25725, 36015], 18, 6462⟩ else
  if number fs = 1260525 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 343, 525, 735, 1029, 1225, 1715], [2401, 3675, 5145, 7203, 8575, 12005, 16807, 25725, 36015, 50421, 60025, 84035, 180075, 252105], 18, 6462⟩ else
  if number fs = 8823675 then ⟨[1, 3, 5, 7, 15, 21, 25, 35, 49, 75, 105, 147, 175, 245, 343, 525, 735, 1029, 1225, 1715], [2401, 3675, 5145, 7203, 8575, 12005, 16807, 25725, 36015, 50421, 60025, 84035, 117649, 180075, 252105, 352947, 420175, 588245, 1260525, 1764735], 18, 6462⟩ else
  let n := number fs
  let total := divisorSum fs - n
  let ds := (sortedDivisors fs).takeWhile (· < n)
  let seed := smallPrefix 8192 ds
  let low := cofactorEffectiveLow (subsetBits seed) seed.sum
  let high := seed.sum - low
  let growth := CentralCoverData.growUntil low (total / 2) high (ds.drop seed.length)
  ⟨seed, growth, low, high⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def freshSizeLiftOk (B C G : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], [] => true
  | base, total, lo :: floors, hi :: ceilings =>
    decide (B ≤ base * (hi + 1) ^ (floors.length + 1) ∧ hi * G + 2 * C ≤ total + 1) &&
      freshSizeLiftOk B C G (base * lo) (total * lo) floors ceilings
  | _, _, _, _ => false

private theorem suffixPower_le_number {ys : Coordinates} {p : ℕ}
    (ht : TailFits p ys) : p ^ ys.length ≤ number ys := by
  induction ys generalizing p with
  | nil => simp [number]
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨hpq, _, hq, _, he, ht⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul
      (hpq.trans (by simpa using Nat.pow_le_pow_right hq.pos he))
      (ih (tailFits_weaken (by omega) ht))

theorem freshSizeLiftOk_sound {B C G base total P : ℕ}
    {pre ys : Coordinates} {floors ceilings : List ℕ}
    (hP : 2 ≤ P) (ht : TailFits P ys) (hf : RankFloor floors ys)
    (hlen : floors.length = ys.length) (hB : number (pre ++ ys) < B)
    (hb : base ≤ number pre) (hs : total ≤ divisorSum pre - number pre)
    (hCT : 2 * C ≤ divisorSum pre - number pre)
    (hratio : number pre ≤ 2 * (divisorSum pre - number pre))
    (hok : freshSizeLiftOk B C G base total floors ceilings = true) :
    knownTailLiftOk C G pre ys = true := by
  induction ys generalizing pre floors ceilings P base total with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p, a⟩ := y
    cases floors with
    | nil => simp at hlen
    | cons lo floors =>
      cases ceilings with
      | nil => simp [freshSizeLiftOk] at hok
      | cons hi ceilings =>
        obtain ⟨hPp, hp3, hp, hpodd, ha, ht'⟩ := ht
        obtain ⟨hlo, hf'⟩ := hf
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [freshSizeLiftOk, Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hBhi, hGhi⟩, hok'⟩ := hok
        have hhi : p ≤ hi := by
          by_contra! h
          have hpow := Nat.pow_le_pow_left (show hi + 1 ≤ p by omega) (ys.length + 1)
          have hh := Nat.mul_le_mul hb (hpow.trans
            (suffixPower_le_number (p := p) (ys := (p, a) :: ys)
              ⟨le_rfl, hp3, hp, hpodd, ha, ht'⟩))
          rw [number_append] at hB
          exact hB.not_ge (hBhi.trans (by simpa only [hlen] using hh))
        let T := divisorSum pre - number pre
        let q := p ^ a
        let next := pre ++ [(p, a)]
        have hq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp.pos ha
        have hq1 : 1 ≤ q := hp.one_lt.le.trans hq
        have hn : number next = number pre * q := by simp [next, q, number]
        have htNext : T * q ≤ divisorSum next - number next := by
          have hsum : divisorSum next = divisorSum pre * powerSum p a := by
            simp [next, divisorSum]
          rw [hn, hsum, show T = divisorSum pre - number pre from rfl, Nat.sub_mul]
          have hpower : q ≤ powerSum p a := by
            cases a <;> simp [q, powerSum]
          exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hpower) _
        have hb' : base * lo ≤ number next := by
          rw [hn]
          exact Nat.mul_le_mul hb (hlo.trans hq)
        have hs' : total * lo ≤ divisorSum next - number next :=
          (Nat.mul_le_mul hs (hlo.trans hq)).trans htNext
        have htMono : T ≤ divisorSum next - number next := by
          simpa using (Nat.mul_le_mul_left T hq1).trans htNext
        have hratio' : number next ≤ 2 * (divisorSum next - number next) := by
          calc
            number next = number pre * q := hn
            _ ≤ 2 * T * q := Nat.mul_le_mul_right q hratio
            _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 htNext
        have hstep₁ : p * G + 2 * C ≤ T + 1 :=
          (Nat.add_le_add_right (Nat.mul_le_mul_right G hhi) _).trans
            (hGhi.trans (Nat.add_le_add_right hs 1))
        have hstep₂ : number pre + 2 * C ≤ (p + 1) * T + 1 := by
          have hs₄ : 4 * T ≤ (p + 1) * T := Nat.mul_le_mul_right T (by omega)
          change 2 * C ≤ T at hCT
          change number pre ≤ 2 * T at hratio
          omega
        simp only [knownTailLiftOk, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hstep₁, hstep₂⟩, ?_⟩
        apply ih (P := p + 2) (by omega) ht' hf' hlen
          (by simpa only [next, List.append_assoc, List.singleton_append] using hB)
          hb' hs' (hCT.trans htMono) hratio' hok'

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem cofactor_ge_of_excess_residue {A S E L r t : ℕ}
    (hS : 0 < S) (hL : L ≤ t)
    (hr : S ∣ A * r + E) (ht : S ∣ A * t + E) :
    let M := S / Nat.gcd S A
    L + ((r % M + M - L % M) % M) ≤ t := by
  let M := S / Nat.gcd S A
  change L + ((r % M + M - L % M) % M) ≤ t
  have h0 : 0 < M := Nat.div_pos (Nat.le_of_dvd hS (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hS)
  have he : A * t ≡ A * r [MOD S] :=
    Nat.ModEq.add_right_cancel' E
      ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hr).symm)
  have hmod : t ≡ r [MOD M] := he.cancel_left_div_gcd hS
  have hLmod : L % M < M := Nat.mod_lt _ h0
  have hsum : L % M ≤ r % M + M := by omega
  have hLadd : t ≡ r % M + M [MOD M] := by
    calc
      t ≡ r [MOD M] := hmod
      _ ≡ r % M + 0 [MOD M] := by simpa using (Nat.mod_modEq r M).symm
      _ ≡ r % M + M [MOD M] := Nat.ModEq.rfl.add (Nat.modulus_modEq_zero.symm)
  have hsub : t - L ≡ r % M + M - L % M [MOD M] :=
    hLadd.sub hL hsum (Nat.mod_modEq L M).symm
  have hle := (show (r % M + M - L % M) % M = (t - L) % M from hsub.symm).trans_le
    (Nat.mod_le _ _)
  omega

theorem cofactor_residue_excludes {A S E L H r t : ℕ} (hS : 0 < S)
    (hL : L ≤ t) (hH : t ≤ H) (hr : S ∣ A * r + E)
    (hcut : let M := S / Nat.gcd S A
      H < L + ((r % M + M - L % M) % M)) :
    ¬ S ∣ A * t + E := by
  intro ht
  exact hcut.not_ge ((cofactor_ge_of_excess_residue hS hL hr ht).trans hH)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

private theorem residue_number_of_fits_mul {ss : List Slot} {xs : Coordinates}
    (h : List.Forall₂ Slot.Fits ss xs) :
    ∃ k : ℕ, 0 < k ∧ number xs = number (ss.map Slot.minimum) * k ∧
      ∀ q, q.Prime → q ∣ k → ∃ s ∈ ss, s.fixed = false ∧ s.prime = q := by
  induction h with
  | nil =>
    refine ⟨1, Nat.one_pos, by simp [number], ?_⟩
    exact fun q hq hd => (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @cons s x ss xs hx htail ih =>
    obtain ⟨hq, he, hle, hfix⟩ := hx
    obtain ⟨k, hk, hnumber, hprimes⟩ := ih
    let extra := x.2 - s.exponent
    refine ⟨s.prime ^ extra * k, Nat.mul_pos (pow_pos (he ▸ hq.pos) _) hk, ?_, ?_⟩
    · simp only [number_cons, List.map_cons, Slot.minimum, hnumber]
      rw [← he, ← Nat.add_sub_of_le hle, pow_add]
      dsimp [extra]
      ac_rfl
    · intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have hf : s.fixed = false := by
          cases hf : s.fixed
          · rfl
          · have hzero : extra = 0 := by dsimp [extra]; rw [hfix hf]; simp
            rw [hzero, pow_zero] at h
            exact (hp.ne_one (Nat.dvd_one.mp h)).elim
        have hs : s.prime.Prime := he ▸ hq
        rcases (Nat.dvd_prime hs).mp (hp.dvd_of_dvd_pow h) with h | hp'
        · exact (hp.ne_one h).elim
        · exact ⟨s, by simp, hf, hp'.symm⟩
      · obtain ⟨t, ht, hfix', heq⟩ := hprimes p hp h
        exact ⟨t, List.mem_cons_of_mem _ ht, hfix', heq⟩

private theorem properSum_ratio_of_dvd {m u T : ℕ}
    (hm : 0 < m) (hu : 0 < u) (hdiv : m ∣ u)
    (hT : T = ∑ d ∈ m.properDivisors, d) (hratio : m ≤ 2 * T) :
    u ≤ 2 * ∑ d ∈ u.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hu.ne' hdiv
  rw [Nat.abundancyIndex, Nat.abundancyIndex, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_divisors_eq_sum_properDivisors_add_self, ← hT, Nat.cast_add, Nat.cast_add,
    div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hu)] at h
  have hr : (m : ℚ) ≤ 2 * T := by exact_mod_cast hratio
  have hs : (0 : ℚ) < m := by exact_mod_cast hm
  have hineq : (u : ℚ) ≤ 2 * ((∑ d ∈ u.properDivisors, d : ℕ) : ℚ) := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℚ) ≤ u by positivity),
      mul_pos (sub_pos.mpr hh) hs]
  exact_mod_cast hineq

private theorem odd_number_of_factors {xs : Coordinates}
    (h : ∀ x ∈ xs, Odd x.1) : Odd (number xs) := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    rw [number_cons]
    exact (h x (by simp)).pow.mul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem odd_of_fits {ss : List Slot} {xs : Coordinates}
    (hfit : List.Forall₂ Slot.Fits ss xs) (h : ∀ s ∈ ss, Odd s.prime) :
    ∀ x ∈ xs, Odd x.1 := by
  induction hfit with
  | nil => simp
  | @cons s x ss xs hx _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx.2.1 ▸ h s (by simp)
    · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) y hy

private theorem odd_of_residue_tail {p : ℕ} {ys : Coordinates} (ht : TailFits p ys) :
    ∀ y ∈ ys, Odd y.1 := by
  induction ys generalizing p with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨q, e⟩ := y
    obtain ⟨_, _, _, ho, _, ht⟩ := ht
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ho
    · exact ih ht y hy

private def cofactorHoles (S M C bits : ℕ) : List ℕ :=
  ((List.range (C / M + 1)).map (M * ·)).filter fun e =>
    decide (0 < e ∧ e < C ∧ (¬ 4 ∣ S ∨ e % 4 = 2)) && !bits.testBit e

private theorem mem_cofactorHoles {S M C bits e : ℕ} (he : 0 < e) (hC : e < C)
    (hM : M ∣ e) (h4 : ¬ 4 ∣ S ∨ e % 4 = 2) (hb : bits.testBit e = false) :
    e ∈ cofactorHoles S M C bits := by
  simp only [cofactorHoles, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', he, hC, h4, hb, and_true]
  refine List.mem_map.mpr ⟨e / M, List.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right hC.le)), ?_⟩
  exact Nat.mul_div_cancel' hM

private def cofactorResiduesOk (A S L H : ℕ) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: holes, r :: residues =>
    let M := S / Nat.gcd S A
    decide (S ∣ A * r + e ∧ H < L + ((r % M + M - L % M) % M)) &&
      cofactorResiduesOk A S L H holes residues
  | _, _ => false

private theorem cofactorResiduesOk_excludes {A S L H t : ℕ} {holes residues : List ℕ}
    (hS : 0 < S) (hL : L ≤ t) (hH : t ≤ H)
    (hok : cofactorResiduesOk A S L H holes residues = true) :
    ∀ e ∈ holes, ¬ S ∣ A * t + e := by
  induction holes generalizing residues with
  | nil => simp
  | cons head holes ih =>
    cases residues with
    | nil => simp [cofactorResiduesOk] at hok
    | cons r residues =>
      simp only [cofactorResiduesOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact cofactor_residue_excludes hS hL hH hok.1.1 hok.1.2
      · exact ih hok.2 e he

private def cofactorFixedSigma (b : Box) : ℕ :=
  ((b.slots.filter Slot.fixed).map fun s => powerSum s.prime s.exponent).prod

def cofactorPaletteOk (B : ℕ) (b : Box) (G k : ℕ) (ceilings residues : List ℕ) : Bool :=
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let m := number b.minimum
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  data.ok (number pre) (divisorSum pre - number pre) &&
    lowDensityOk data.seed data.low G &&
    decide (2 ≤ b.next ∧ Odd b.next ∧ 0 < G ∧ 0 < data.low ∧ data.low ≤ m ∧ 0 < S ∧
      2 * data.low ≤ divisorSum pre - number pre ∧ 2 * data.low ≤ T ∧ m ≤ 2 * T) &&
    b.slots.all (fun s => decide (Odd s.prime) && (s.fixed || decide (0 < s.exponent ∧
      s.prime * G + 2 * data.low ≤ divisorSum (b.minimum.erase s.minimum) + 1))) &&
    knownTailLiftOk data.low G pre (b.minimum.drop k) &&
    freshSizeLiftOk B data.low G m T floors ceilings &&
    cofactorResiduesOk (2 * m) S floors.prod ((B - 1) / m)
      (cofactorHoles S (Nat.gcd S (2 * m)) data.low (subsetBits data.seed)) residues

private theorem odd_excess_mod_four {n E S : ℕ} (hn : Odd n)
    (hS : S ∣ 2 * n + E) : ¬ 4 ∣ S ∨ E % 4 = 2 := by
  by_cases hs : 4 ∣ S
  · right
    obtain ⟨u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hs.trans hS
    omega
  · exact Or.inl hs

private theorem prefixCoverFromCofactorData8192 {b : Box} {G k : ℕ}
    (hv : PrimeCoordinates b.minimum) :
    let pre := b.minimum.take k
    let data := buildCofactorCover8192 pre
    data.ok (number pre) (divisorSum pre - number pre) = true →
    2 * data.low ≤ divisorSum pre - number pre →
    0 < data.low → 0 < G → lowDensityOk data.seed data.low G = true →
    knownTailLiftOk data.low G pre (b.minimum.drop k) = true →
    Covered (number b.minimum).properDivisors data.low
      (divisorSum b.minimum - number b.minimum - data.low) ∧
    data.seed.Nodup ∧ data.seed.toFinset ⊆ (number b.minimum).properDivisors := by
  intro pre data hdata hCT hC hG hlow htail
  let ys := b.minimum.drop k
  have heq : pre ++ ys = b.minimum := List.take_append_drop k _
  have hv' : PrimeCoordinates (pre ++ ys) := heq.symm ▸ hv
  have hpre := primeCoordinates_left hv'
  have hsum := properSum_of_validCoordinates hpre
  have hcovered := CentralCoverData.sound hsum hdata
  have ⟨hnd, hsub⟩ := CentralCoverData.seed_sound hdata
  have hdense := (lowDensityOk_sound hnd hlow).mono hsub
  have hc := knownTailLiftOk_sound hv' hC hG
    (hsum.symm ▸ hCT) hdense (hsum.symm ▸ hcovered) htail
  have hdvd : number pre ∣ number b.minimum := by
    rw [← heq, number_append]
    exact dvd_mul_right _ _
  rw [heq, properSum_of_validCoordinates hv] at hc
  exact ⟨hc, hnd, hsub.trans (properDivisors_subset_of_dvd (number_pos hv.1) hdvd)⟩

set_option maxHeartbeats 0 in
theorem cofactorPaletteOk_closes {B : ℕ} {b : Box} {G k : ℕ}
    {ceilings residues : List ℕ}
    (hok : cofactorPaletteOk B b G k ceilings residues = true) : b.ClosedBelow B := by
  intro xs ys hmatch hv hsize hw _
  let m := number b.minimum
  let u := number xs
  let n := number (xs ++ ys)
  let pre := b.minimum.take k
  let data := buildCofactorCover8192 pre
  let C := data.low
  let T := divisorSum b.minimum - m
  let S := cofactorFixedSigma b
  let floors := tailPrimeFloor b.next b.remaining
  simp only [cofactorPaletteOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdata, hlow⟩, hP, hodd, hG, hC, hCm, hS, hpreT, hCT, hratio⟩, hslots⟩,
    hknown⟩, hfresh⟩, hresidue⟩ := hok
  have hxs := primeCoordinates_left hv
  have hvmin := minimum_valid hmatch.1 hxs
  have hm : 0 < m := number_pos hvmin.1
  have hu : 0 < u := number_pos hxs.1
  have hn : 0 < n := hw.1.pos
  have hnodd : Odd n :=
    odd_number_of_factors fun x hx => (List.mem_append.mp hx).elim
      (odd_of_fits hmatch.1 (fun s hs => (hslots s hs).1) x)
      (odd_of_residue_tail hmatch.2.1 x)
  obtain ⟨hcover, hnd, hseed⟩ := prefixCoverFromCofactorData8192 hvmin hdata hpreT hC hG hlow hknown
  have hTm : (∑ d ∈ m.properDivisors, d) = T := properSum_of_validCoordinates hvmin
  have hdense : DenseLowSums m.properDivisors C G := (lowDensityOk_sound hnd hlow).mono hseed
  obtain ⟨extra, hExtra, hEq, hprimes⟩ := residue_number_of_fits_mul hmatch.1
  change u = m * extra at hEq
  have hmu : m ∣ u := ⟨extra, hEq⟩
  have hsub := properDivisors_subset_of_dvd hu hmu
  have hTu := properSum_of_validCoordinates hxs
  have hleT : T ≤ divisorSum xs - u := hTm ▸ hTu ▸ Finset.sum_le_sum_of_subset hsub
  have hratio' : u ≤ 2 * (divisorSum xs - u) :=
    hTu ▸ properSum_ratio_of_dvd hm hu hmu hTm.symm hratio
  have hcofactor (q : ℕ) (hp : q.Prime) (hd : q ∣ extra) :
      q ∣ m ∧ q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] m).divisors, d) + 1 := by
    obtain ⟨s, hs, hfix, hp'⟩ := hprimes q hp hd
    obtain ⟨he, hbudget⟩ := (hslots s hs).2.resolve_left (by simp [hfix])
    have hsm : (q, s.exponent) ∈ b.minimum := by
      exact List.mem_map.mpr ⟨s, hs, by simp [Slot.minimum, hp']⟩
    let rest := b.minimum.erase (q, s.exponent)
    obtain ⟨hrest, hq, hnot, hnumber⟩ := erase_coordinate hvmin hsm
    have hrest' : PrimeCoordinates rest := hrest
    have hnot' : ¬ q ∣ number rest := hnot
    change m = number rest * q ^ s.exponent at hnumber
    have hc : ordCompl[q] m = number rest := by
      rw [hnumber, Nat.mul_comm, Nat.ordCompl_pow_mul_of_not_dvd _ hq hnot']
    constructor
    · rw [hnumber]
      exact dvd_mul_of_dvd_right (dvd_pow_self q he.ne') _
    · rw [hc, ← divisorSum_eq hrest']
      simpa only [Slot.minimum, hp'] using hbudget
  have hcoverU : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hEq]
    exact cover_mul_existing_prime_factors hm hExtra hG (hTm.symm ▸ hCT)
      (hTm.symm ▸ hcover) hdense hcofactor
  have htail : knownTailLiftOk C G xs ys = true :=
    freshSizeLiftOk_sound hP hmatch.2.1 (tailPrimeFloor_correct hodd hmatch.2.1 _)
      (by rw [tailPrimeFloor_length, hmatch.2.2]) hsize (Nat.le_of_dvd hu hmu) hleT
      (hCT.trans hleT) hratio' hfresh
  have hfull := knownTailLiftOk_sound hv hC hG (hTu.symm ▸ hCT.trans hleT)
    (hdense.mono hsub) hcoverU htail
  have heqN : n = m * (extra * number ys) := by
    change number (xs ++ ys) = _
    rw [number_append]
    change u * number ys = _
    rw [hEq, Nat.mul_assoc]
  have hdivN : m ∣ n := ⟨_, heqN⟩
  have hCN : C ≤ n := hCm.trans (Nat.le_of_dvd hn hdivN)
  have hsubN := properDivisors_subset_of_dvd hn hdivN
  let total := ∑ d ∈ n.properDivisors, d
  let E := total - n
  have ha : n < total := hw.1
  have hE : 0 < E := Nat.sub_pos_of_lt ha
  have hσ : divisorSum (xs ++ ys) = 2 * n + E := by
    rw [divisorSum_eq hv, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change total + n = _
    dsimp only [E]
    omega
  have hfixed : S ∣ 2 * n + E := by
    rw [← hσ, divisorSum_append]
    exact dvd_mul_of_dvd_left (fixedPowerSum_prod_dvd hmatch.1) _
  have hM : Nat.gcd S (2 * m) ∣ E := by
    have h1 := (Nat.gcd_dvd_left S (2 * m)).trans hfixed
    have h2 : Nat.gcd S (2 * m) ∣ 2 * n := by
      rw [heqN, ← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    simpa using Nat.dvd_sub h1 h2
  have hAttained : HasSubsetSum n.properDivisors E := by
    by_cases hEC : E < C
    · by_cases hb : (subsetBits data.seed).testBit E = true
      · obtain ⟨ds, hds, hs⟩ := testBit_subsetBits hnd hb
        exact ⟨ds, hds.trans (hseed.trans hsubN), hs⟩
      · have hhole := mem_cofactorHoles hE hEC hM (odd_excess_mod_four hnodd hfixed)
          (Bool.eq_false_of_not_eq_true hb)
        let t := extra * number ys
        have hL : floors.prod ≤ t :=
          (tailPrimeFloor_product_le hodd hmatch.2.1 hmatch.2.2.ge).trans
            (Nat.le_mul_of_pos_left _ hExtra)
        have hH : t ≤ (B - 1) / m := by
          apply (Nat.le_div_iff_mul_le hm).mpr
          change n < B at hsize
          have hle : n ≤ B - 1 := by omega
          rwa [heqN, Nat.mul_comm] at hle
        have hselected : S ∣ 2 * m * t + E := by
          rw [Nat.mul_assoc, ← heqN]
          exact hfixed
        exact (cofactorResiduesOk_excludes hS hL hH hresidue E hhole hselected).elim
    · change Covered n.properDivisors C (total - C) at hfull
      exact hfull E (by omega) (by dsimp only [E]; omega)
  obtain ⟨ds, hds, hs⟩ := hAttained
  apply hw.2
  refine ⟨hn, n.properDivisors \ ds, Finset.sdiff_subset, ?_⟩
  have hsum := Finset.sum_sdiff (f := fun d : ℕ => d) hds
  change _ + _ = total at hsum
  dsimp only [E] at hs
  omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

private def readCofactorPalette {B : ℕ} (fallback : BoundedBranchPruning B)
    (b : Box) (data : List ℕ) : Option (Bool × List ℕ) :=
  match data with
  | 137 :: 0 :: tail => do
    let (k, tail) ← readVarNat 64 tail
    let (G, tail) ← readVarNat 64 tail
    let (ceilings, tail) ← readNatList b.remaining tail
    let (residues, tail) ← readLengthPrefixed tail
    if cofactorPaletteOk B b G k ceilings residues then some (true, tail) else none
  | _ => fallback.verify b data

def cofactorPalettePruning {B : ℕ} (fallback : BoundedBranchPruning B) :
    BoundedBranchPruning B where
  verify := readCofactorPalette fallback
  sound := by
    intro b data tail h
    unfold readCofactorPalette at h
    split at h
    · obtain ⟨⟨k, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨G, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ceilings, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨residues, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · exact cofactorPaletteOk_closes ‹_›
      · contradiction
    · exact fallback.sound h

theorem checkRankNineCofactorBlock_closes {B : ℕ} {b : Box} {cuts : List Box}
    (hcuts : ClosedBelowCuts B cuts) (fuel : ℕ) (data : List ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : replayWithSizeLimit true true B boundedPoint boundedSweep
        (cofactorPalettePruning (twoTailPruning B)) fangOddSplit
        (fun q => cuts.any (boxEqual q)) fuel b data = some []) :
    b.ClosedBelow B := by
  apply replayWithSizeLimit_closes _ hlo hodd hc
  intro q hq
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp hq
  exact (boxEqual_iff_eq q c).mp he ▸ hcuts.closedOfMem hc

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨137,1,false⟩],151,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,128,6,211,12,184,114,0,0,0,0,0,0,0,0,0,129,0,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,138,6,243,12,254,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,144,15,193,175,1,1,187,246,251,149,188,12]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,6,2,3,137,0,3,2,150,6,152,13,184,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,222,14,202,145,1,1,235,253,165,238,237,8,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,137,0,3,2,130,15,146,151,1,1,213,214,228,236,251,15,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,233,15,250,191,1,2,149,227,203,42,147,192,161,65]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,176,6,236,13,147,137,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block2 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨131,1,false⟩],133,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block1 (.cons rankNineBothNo11H2component_05Block3 (.nil)))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,130,6,217,12,163,115,0,0,0,0,0,0,0,0,0,129,0,4,1,0,6,2,3,137,0,3,2,139,6,247,12,215,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,188,4,128,7,137,17,227,237,1,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,154,7,246,17,190,144,2,0]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,137,0,3,2,165,12,164,100,1,159,192,200,192,143,25,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,248,24,232,160,3,2,181,243,246,165,12,243,199,226,198,10,2,3,137,0,3,2,182,9,197,59,1,181,179,161,209,17,2,3,0,7,2,3,137,0,3,2,143,13,223,121,1,135,147,132,235,248,20,0,7,2,3,137,0,3,2,201,13,230,131,1,2,193,241,163,190,163,104,199,154,246,137,131,62,0,7,2,3,137,0,3,2,136,14,171,146,1,2,185,244,177,171,151,108,143,175,210,222,224,134,1,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,163,26,174,145,4,2,179,179,151,216,2,229,151,148,158,6,2,3,137,0,3,2,247,9,207,75,2,245,139,231,145,113,179,211,239,169,93,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩],153,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,6,2,3,137,0,3,2,138,6,242,12,244,118,2,161,189,239,187,115,231,212,186,141,128,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,6,2,3,137,0,3,2,148,6,145,13,185,123,2,159,167,143,179,65,217,166,251,207,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,128,24,144,130,3,2,225,224,171,5,167,139,204,5,137,0,3,2,137,9,148,55,1,225,168,251,147,4,2,3,0,7,2,3,137,0,3,2,208,12,228,112,1,235,199,188,218,162,22,0,7,2,3,137,0,3,2,136,13,140,122,2,189,194,152,145,255,37,171,225,215,158,229,85,0,7,2,3,137,0,3,2,196,13,200,135,1,2,213,161,158,226,168,100,211,171,203,128,200,30]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩],141,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block6 (.cons rankNineBothNo11H2component_05Block5 (.nil)))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,158,6,178,13,173,128,1,2,245,249,162,227,32,179,133,212,172,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,0,0,0,2,3,0,0,0,0,137,0,3,2,188,24,188,145,3,2,139,254,162,5,205,216,142,5,137,0,3,2,160,9,173,57,1,139,254,232,173,5,2,3,0,7,2,3,137,0,3,2,240,12,162,117,1,185,205,236,149,212,16,0,7,2,3,137,0,3,2,169,13,249,126,2,255,137,255,184,180,68,249,197,214,148,157,132,1,0,7,2,3,137,0,3,2,230,13,250,140,1,2,135,235,136,148,150,161,1,177,237,214,161,252,158,1,0,5,2,3,0,5,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,137,0,3,2,199,6,218,14,141,160,1,1,175,142,220,221,8,0,0,0,0,137,0,3,2,210,6,254,14,156,166,1,1,145,129,151,226,14,137,0,3,2,149,15,182,176,1,1,251,140,248,174,2,0,0,0,0,0,0,0,0,137,0,3,2,221,6,164,15,234,172,1,1,155,242,133,152,6,137,0,3,2,188,15,183,183,1,1,233,212,170,237,12,137,0,3,2,225,15,142,195,1,1,247,194,204,193,13]
      (by decide) ⟨70, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,184,6,136,14,188,141,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,5,2,3,137,0,3,2,240,14,243,143,1,1,135,137,152,184,248,16,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,5,2,3,137,0,3,2,187,15,171,155,1,1,211,142,207,243,230,8,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,233,16,252,216,1,1,161,141,200,5,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,189,6,252,32,1,217,237,155,214,88]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,197,6,177,14,250,147,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,5,2,3,137,0,3,2,200,15,177,157,1,2,137,243,245,180,195,122,191,133,217,202,156,95,0,5,2,3,2,3,0,5,2,3,137,0,3,2,137,16,140,173,1,1,227,136,214,236,180,14,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,149,16,242,169,1,2,253,199,181,205,182,11,235,247,246,157,254,79,0,5,2,3,2,3,0,5,2,3,137,0,3,2,217,16,237,186,1,1,223,138,139,203,220,15,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,211,6,243,33,2,169,158,252,175,174,4,159,212,229,207,196,30,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,227,6,135,36,2,151,154,251,250,250,61,161,183,247,145,132,50]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩],133,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block7 (.cons rankNineBothNo11H2component_05Block9 (.cons rankNineBothNo11H2component_05Block8 (.nil))))
      24 [0,0,0,0,0,0,0,5,2,3,0,5,2,3,137,0,3,2,193,4,138,7,172,17,161,245,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,5,2,3,137,0,3,2,148,15,179,149,1,1,185,246,180,180,236,11,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,192,16,215,208,1,1,179,167,210,233,3,0,6,2,3,0,6,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,163,7,154,18,137,153,2,0]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨127,1,false⟩],129,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block13 (.cons rankNineBothNo11H2component_05Block12 (.cons rankNineBothNo11H2component_05Block11 (.cons rankNineBothNo11H2component_05Block10 (.nil)))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,5,2,3,2,3,0,5,2,3,137,0,3,2,237,15,179,163,1,2,183,173,185,134,202,90,129,182,182,178,244,21,0,5,2,3,2,3,0,5,2,3,137,0,3,2,176,16,219,179,1,1,221,204,146,241,52,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,194,6,205,32,2,187,226,153,187,131,78,157,161,181,239,218,28,0,6,2,3,0,6,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,177,7,207,18,248,165,2,0]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,179,6,246,13,223,138,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,157,16,141,171,1,2,187,138,133,245,161,102,221,224,179,233,217,14,0,4,2,3,2,3,0,4,2,3,137,0,3,2,224,16,151,188,1,1,201,223,233,2,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,190,6,154,14,161,144,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,198,16,243,177,1,2,201,135,142,69,255,149,237,54,0,4,2,3,2,3,0,4,2,3,137,0,3,2,139,17,212,195,1,1,163,175,232,18,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,208,14,181,158,1,2,137,130,243,170,147,1,191,167,186,141,62]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩],151,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block15 (.cons rankNineBothNo11H2component_05Block16 (.nil)))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,5,2,3,137,0,3,2,158,4,153,6,133,13,172,120,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,169,6,213,13,209,133,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,238,16,218,184,1,2,183,250,182,114,193,161,166,112,0,4,2,3,2,3,0,4,2,3,137,0,3,2,180,17,145,203,1,1,221,221,228,8,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,244,14,188,164,1,2,183,241,228,136,88,225,177,197,203,149,1,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,247,6,237,36,2,251,142,175,173,135,7,221,232,201,189,179,49]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,217,6,244,14,128,159,1,0]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block18 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩],137,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block17 (.cons rankNineBothNo11H2component_05Block19 (.nil)))
      26 [0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,210,4,174,7,177,18,211,147,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,200,7,166,19,242,187,2,0]
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,230,6,159,15,164,166,1,0]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,128,16,202,189,1,2,199,247,154,77,225,175,159,16,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,169,16,143,197,1,2,201,253,133,84,191,236,128,84,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],167,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,143,17,190,190,1,1,177,211,181,193,220,10,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,239,6,156,15,248,163,1,0,2,3]
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,137,0,3,2,141,17,249,164,1,1,183,192,154,179,160,1,0,4,2,3,137,0,3,2,202,17,186,177,1,2,213,255,183,128,222,29,211,157,224,212,230,8,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,177,18,205,219,1,2,255,210,246,226,65,129,170,138,176,4,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,253,18,195,241,1,1,153,151,225,5,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,160,16,199,195,1,2,251,182,128,59,241,144,237,19,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,199,7,232,43,2,243,168,214,157,179,44,165,222,158,131,178,2]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,184,17,192,171,1,1,253,144,211,195,241,2,0,4,2,3,137,0,3,2,246,17,192,184,1,2,135,165,208,249,166,23,177,195,160,184,159,67,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,223,18,170,228,1,2,165,135,136,196,6,131,179,184,220,45,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,168,7,239,35,1,209,216,178,150,242,5,0,7,2,3,137,0,3,2,187,15,148,169,1,1,251,243,136,169,18,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,201,16,169,203,1,2,197,181,196,108,131,179,161,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,218,7,199,45,2,145,135,190,232,174,50,247,177,148,157,238,55,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,237,7,187,48,2,175,229,197,182,182,62,201,133,147,241,154,8]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block27 (.cons rankNineBothNo11H2component_05Block26 (.cons rankNineBothNo11H2component_05Block25 (.cons rankNineBothNo11H2component_05Block28 (.nil)))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,137,0,3,2,160,17,245,170,1,2,235,145,245,148,158,19,237,220,157,255,152,31,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,133,18,195,211,1,2,209,204,254,212,68,167,223,235,165,7,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,208,18,209,232,1,1,155,233,243,186,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,250,15,173,188,1,2,209,212,180,10,183,208,240,72,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,225,7,134,20,226,212,2,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨113,1,false⟩],129,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block20 (.cons rankNineBothNo11H2component_05Block23 (.cons rankNineBothNo11H2component_05Block22 (.cons rankNineBothNo11H2component_05Block21 (.cons rankNineBothNo11H2component_05Block24 (.nil))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,215,7,222,19,174,202,2,0,0,0,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩],115,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block14 (.cons rankNineBothNo11H2component_05Block4 (.cons rankNineBothNo11H2component_05Block0 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,180,12,130,114,2,141,187,253,242,238,192,1,219,139,131,157,212,153,1,0,4,2,3,0,0,0,0,0,0,0,0,0,0,137,0,3,2,142,6,157,13,193,129,1,1,149,234,220,246,13,0,0,0,0,0,0,0,0,137,0,3,2,152,6,190,13,212,134,1,1,151,216,234,216,14,137,0,3,2,162,6,244,13,176,148,1,1,137,172,254,229,15,0,4,2,3,0,4,2,3,137,0,3,2,170,3,170,4,215,6,204,15,140,191,1,0,0,0,0,0,0,0,0,5,2,3,0,4,2,3,0,5,2,3,0,5,2,3,137,0,3,2,182,4,243,6,217,16,174,227,1,0]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨109,1,false⟩],111,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,219,4,136,7,229,15,145,167,1,0,0,5,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,0,0,0,0,4,2,3,137,0,3,2,161,16,237,171,1,1,211,224,155,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,194,6,168,14,195,146,1,0]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩],159,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,6,2,3,2,3,0,5,2,3,137,0,3,2,165,4,167,6,179,13,140,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,183,6,134,14,145,141,1,0]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,202,16,215,178,1,1,241,152,168,8,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,205,6,172,14,206,145,1,0,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],157,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block36 (.nil))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,188,17,181,198,1,2,241,240,212,15,151,150,210,109,0,4,2,3,2,3,0,4,2,3,137,0,3,2,133,18,155,218,1,1,219,247,236,4,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,132,15,166,167,1,2,171,237,143,157,98,173,227,167,183,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,231,17,255,205,1,2,207,144,219,48,169,145,192,65,0,4,2,3,2,3,0,4,2,3,137,0,3,2,177,18,199,226,1,1,229,234,149,6,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,169,15,217,173,1,2,213,160,140,234,2,211,228,213,230,19,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,169,7,141,41,1,165,172,251,139,220,5]
      (by decide) ⟨78, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨137,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,233,6,169,15,245,167,1,0]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,179,16,134,199,1,2,233,155,136,125,255,254,251,118,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨137,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block40 (.cons rankNineBothNo11H2component_05Block39 (.cons rankNineBothNo11H2component_05Block38 (.nil))))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,218,7,235,19,205,205,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,146,16,236,192,1,2,135,200,244,13,177,248,175,97]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,185,16,155,200,1,2,213,186,158,96,159,224,176,18,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,227,16,149,208,1,2,187,218,165,92,141,214,212,15,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block45 (.cons rankNineBothNo11H2component_05Block44 (.cons rankNineBothNo11H2component_05Block43 (.cons rankNineBothNo11H2component_05Block42 (.cons rankNineBothNo11H2component_05Block46 (.nil))))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,246,6,213,15,205,175,1,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,233,7,164,20,241,220,2,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,156,18,208,190,1,2,227,172,232,55,181,249,200,127,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,166,15,190,165,1,1,157,186,245,128,4,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,178,16,245,198,1,2,235,178,168,134,1,157,232,128,124]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,200,18,244,197,1,2,221,208,239,74,139,245,138,17,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,203,15,232,171,1,1,163,236,154,221,15,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,218,16,194,206,1,2,181,147,139,61,135,152,184,34,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,247,18,227,205,1,2,223,254,154,94,153,183,226,49,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,242,15,210,178,1,1,161,156,192,133,5,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block51 (.cons rankNineBothNo11H2component_05Block50 (.cons rankNineBothNo11H2component_05Block49 (.cons rankNineBothNo11H2component_05Block48 (.nil)))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,137,0,3,2,255,6,146,15,149,152,1,0,137,0,3,2,199,15,160,162,1,1,227,196,247,136,16,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,243,7,205,20,240,231,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩],129,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block47 (.cons rankNineBothNo11H2component_05Block41 (.cons rankNineBothNo11H2component_05Block35 (.cons rankNineBothNo11H2component_05Block34 (.cons rankNineBothNo11H2component_05Block37 (.nil))))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,145,17,234,190,1,2,147,205,231,100,133,131,154,111,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,137,0,3,2,223,14,244,160,1,2,225,191,184,173,59,135,250,179,211,79,0,0,0,5,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,218,4,191,7,242,18,142,163,2,0]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,137,0,3,2,188,6,233,12,173,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block56 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,176,17,200,223,1,2,189,201,213,60,195,132,202,16]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,195,16,141,193,1,1,189,182,147,18,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,236,16,227,200,1,1,239,240,148,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block59 (.cons rankNineBothNo11H2component_05Block58 (.cons rankNineBothNo11H2component_05Block57 (.nil))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,137,0,3,2,162,7,135,16,130,171,1,0,137,0,3,2,191,16,173,182,1,1,205,185,251,16,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block61 (.cons rankNineBothNo11H2component_05Block60 (.cons rankNineBothNo11H2component_05Block62 (.nil))))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,156,8,235,21,187,148,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block65 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩],115,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block55 (.cons rankNineBothNo11H2component_05Block53 (.cons rankNineBothNo11H2component_05Block52 (.cons rankNineBothNo11H2component_05Block54 (.nil)))))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨107,1,false⟩],109,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block67 (.cons rankNineBothNo11H2component_05Block66 (.cons rankNineBothNo11H2component_05Block64 (.cons rankNineBothNo11H2component_05Block63 (.nil)))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3]
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,237,11,164,91,1,207,136,176,142,243,11,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,133,24,191,247,2,2,197,160,145,246,4,163,155,230,173,1,2,3,137,0,3,2,139,9,210,53,1,197,208,166,147,17,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,156,6,135,13,167,114,1,247,164,195,182,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,2,3,0,6,2,3,137,0,3,2,139,13,163,111,2,145,229,138,147,214,102,247,172,252,145,193,179,1,0,6,2,3,2,3,0,6,2,3,137,0,3,2,193,13,176,122,1,187,164,136,147,195,18,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,194,6,137,14,145,140,1,2,137,241,191,217,29,255,141,253,174,97,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block70 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,0,129,0,3,1,0,6,2,3,137,0,3,2,137,12,227,94,1,177,254,169,242,181,4,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,139,12,133,94,1,149,136,200,161,164,8,0,0,0,0,2,3,0,0,0,0,137,0,3,2,191,24,236,133,3,2,203,219,228,5,205,207,135,6,137,0,3,2,161,9,216,55,1,251,134,147,143,10,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,166,6,167,13,215,118,1,137,227,153,136,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,6,2,3,2,3,0,6,2,3,137,0,3,2,170,13,195,115,2,239,213,240,178,192,53,137,222,248,154,154,28,0,6,2,3,2,3,0,6,2,3,137,0,3,2,226,13,135,127,1,197,223,192,242,240,10,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,205,6,171,14,190,145,1,2,151,148,162,195,32,225,194,130,219,14,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block71 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block70 (.nil))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,137,0,3,2,222,12,182,104,2,213,167,160,206,152,148,1,211,174,132,241,249,88,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,231,25,243,176,3,2,253,183,252,250,8,203,151,161,201,9,2,3,137,0,3,2,224,9,235,61,2,187,143,246,244,13,157,236,186,178,97,2,3,0,7,2,3,137,0,3,2,146,13,198,114,1,155,168,222,204,153,19,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,211,26,141,220,3,2,201,143,137,139,8,223,252,249,185,3,2,3,137,0,3,2,137,10,129,68,1,137,163,184,212,10,2,3,0,7,2,3,137,0,3,2,130,14,136,139,1,1,163,245,216,255,251,18,0,7,2,3,137,0,3,2,193,14,197,150,1,2,245,183,130,186,54,211,223,221,236,20,0,7,2,3,137,0,3,2,131,15,148,167,1,2,157,195,205,128,91,155,176,155,164,133,1]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,0,0,0,0,0,0,6,2,3,2,3,0,6,2,3,137,0,3,2,168,12,197,98,1,187,160,176,129,139,22,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,7,2,3,137,0,3,2,170,12,227,97,1,199,235,255,199,192,15,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,253,24,171,149,3,2,233,188,222,121,223,169,149,212,6,2,3,137,0,3,2,184,9,243,57,1,233,254,237,252,6,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,177,6,200,13,178,123,1,131,200,163,211,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,204,13,142,120,2,165,202,233,141,150,51,131,204,138,198,133,25,0,6,2,3,2,3,0,6,2,3,137,0,3,2,133,14,141,132,1,1,151,136,198,248,176,13,0,7,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block73 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,6,1,137,0,3,2,216,9,248,53,2,237,182,155,234,43,251,207,133,155,62,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,158,13,221,112,2,185,240,210,240,247,120,143,203,136,212,173,143,1,0,0,0,0,2,3,0,0,0,0,137,0,3,2,232,26,166,211,3,2,209,164,196,8,151,246,135,8,137,0,3,2,145,10,224,66,2,151,175,163,238,77,161,218,198,175,97,2,3,0,7,2,3,137,0,3,2,211,13,211,123,1,247,189,196,252,181,15,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,216,27,248,129,4,2,253,184,244,7,235,142,175,55,2,3,137,0,3,2,187,10,181,73,1,253,171,194,254,7,2,3,0,7,2,3,137,0,3,2,200,14,143,150,1,1,159,197,161,162,217,18,0,7,2,3,137,0,3,2,137,15,192,162,1,2,137,220,240,182,17,191,132,149,128,122,0,7,2,3,137,0,3,2,206,15,184,180,1,2,161,143,135,151,36,135,200,221,208,97,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,151,29,218,140,5,2,171,161,196,211,5,173,222,207,241,8,2,3,137,0,3,2,131,11,159,93,2,189,160,240,193,79,171,139,226,199,83,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block74 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block73 (.cons rankNineBothNo11H2component_05Block72 (.nil)))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,137,0,3,2,216,6,208,14,162,151,1,2,189,228,187,137,46,171,252,162,153,15,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,7,2,3,2,3,0,7,2,3,137,0,3,2,255,12,202,108,2,135,233,173,219,228,176,1,177,247,253,206,211,142,1,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,168,26,141,194,3,2,159,152,173,195,9,217,147,160,169,5,2,3,137,0,3,2,249,9,166,64,2,169,149,177,219,64,159,253,182,192,104,2,3,0,7,2,3,137,0,3,2,179,13,140,119,1,201,170,174,145,189,12,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,150,27,130,239,3,2,195,209,135,130,5,213,175,167,183,4,2,3,137,0,3,2,162,10,219,70,1,195,233,154,189,10,2,3,0,7,2,3,137,0,3,2,166,14,203,144,1,1,161,219,180,170,213,4,0,7,2,3,137,0,3,2,229,14,195,156,1,2,215,148,163,129,24,225,144,246,136,168,1,0,7,2,3,137,0,3,2,169,15,230,173,1,2,223,219,142,230,153,1,153,155,252,171,107]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block75 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨137,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block76 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,231,15,176,143,1,1,197,188,190,251,145,11,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,195,16,183,177,1,1,143,162,137,198,16,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block77 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,141,16,237,148,1,1,251,183,227,194,162,12,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,235,16,155,184,1,1,169,243,196,225,16,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,246,6,225,36,1,189,146,237,201,167,8]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block78 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,181,16,226,154,1,1,233,164,248,204,193,2,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,149,17,196,191,1,1,203,252,234,251,14,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,219,16,228,206,1,2,149,164,169,28,195,220,150,72,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,135,7,155,38,1,255,209,171,216,147,12,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,152,7,211,40,1,193,131,237,216,175,9]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block79 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block74 (.cons rankNineBothNo11H2component_05Block71 (.cons rankNineBothNo11H2component_05Block69 (.nil))))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,6,2,3,2,3,0,5,2,3,0,0,0,0,0,0,0,0,0,0,137,0,3,2,165,6,247,12,245,110,1,137,145,198,156,2,2,3,137,0,3,2,178,6,212,13,132,132,1,0,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,224,4,203,7,161,19,181,174,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block80 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,0,0,0,0,0,129,0,3,1,0,7,2,3,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,137,0,3,2,215,15,155,141,1,1,171,212,171,153,79,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,179,16,225,174,1,1,201,237,146,183,12,0,5,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block81 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,137,16,225,145,1,1,137,252,129,216,112,0,5,2,3,137,0,3,2,195,16,231,156,1,2,235,139,172,183,184,91,237,196,144,220,247,75,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,164,17,136,194,1,2,225,215,225,225,25,247,192,186,162,53,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,236,17,182,213,1,1,219,251,165,177,15,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,186,16,170,200,1,2,187,170,243,106,197,215,145,68]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block82 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,176,16,170,151,1,1,183,172,188,216,128,14,0,5,2,3,137,0,3,2,235,16,230,162,1,2,213,232,207,142,165,21,211,143,251,244,169,40,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,205,17,189,201,1,2,159,234,245,219,10,217,231,184,131,75,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,151,18,202,221,1,1,229,129,194,132,4,0,7,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,226,16,254,207,1,2,237,175,230,75,235,185,175,6,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,159,7,153,40,2,243,147,145,236,149,23,165,234,217,171,141,78]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block83 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,218,16,171,157,1,1,253,212,165,167,250,8,0,5,2,3,137,0,3,2,150,17,162,169,1,2,135,197,252,140,220,103,177,139,219,210,203,98,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,250,17,190,209,1,2,165,184,194,151,96,227,142,146,178,84,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,197,18,177,230,1,1,179,231,174,7,0,7,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,177,7,230,41,2,145,211,213,206,155,57,247,245,163,254,245,76]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block84 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block85 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block82 (.cons rankNineBothNo11H2component_05Block81 (.cons rankNineBothNo11H2component_05Block80 (.cons rankNineBothNo11H2component_05Block83 (.nil)))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,129,7,252,15,182,182,1,0,0,0,0,0,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,195,7,187,44,2,175,197,241,148,225,25,201,249,232,147,184,24,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,246,7,214,20,183,234,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block86 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,0,0,0,6,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,156,25,155,237,2,2,199,170,156,130,170,8,241,169,200,137,159,1,137,0,3,2,196,9,150,52,2,193,161,188,240,23,199,234,150,217,40,2,3,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,130,13,131,109,2,189,246,235,241,191,154,1,171,157,235,190,208,172,1,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,235,12,214,94,1,225,248,158,181,255,25,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,182,13,149,117,1,179,219,156,198,145,1]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block87 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block86 (.nil))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,0,6,2,3,2,3,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,134,26,183,133,3,2,203,191,204,150,8,141,157,141,200,5,137,0,3,2,236,9,209,55,1,203,159,231,199,12,2,3,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,184,13,161,116,1,159,202,209,180,146,21,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,158,27,248,225,3,2,145,223,249,132,6,247,217,162,233,7,137,0,3,2,165,10,236,68,1,145,175,148,64,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,225,6,229,14,219,146,1,1,187,238,205,187,6]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block88 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,7,2,3,0,7,2,3,137,0,3,2,165,12,191,84,2,143,232,232,201,255,22,233,216,221,132,253,160,1,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,217,26,250,145,3,2,233,133,231,212,6,223,184,243,201,3,137,0,3,2,139,10,182,57,1,233,245,180,168,1,2,3,2,3,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,185,27,183,176,3,2,205,161,145,222,1,155,187,204,196,3,137,0,3,2,175,10,227,61,2,139,199,215,196,61,205,241,172,148,3,2,3,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,149,14,140,129,1,2,223,179,150,201,190,139,1,153,234,221,154,184,54,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,217,28,148,151,4,2,183,143,240,243,3,129,220,139,192,1,137,0,3,2,236,10,185,76,2,209,221,178,145,77,183,143,140,235,50,2,3,2,3,0,7,2,3,137,0,3,2,206,14,205,141,1,1,241,232,228,155,159,8]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block89 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block87 (.nil))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,229,13,162,107,1,229,144,225,217,252,15,0,6,2,3,137,0,3,2,150,14,179,115,2,191,245,167,253,178,8,185,182,151,237,228,58,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,233,14,232,142,1,2,173,147,244,221,135,71,187,167,189,192,202,76,0,6,2,3,2,3,0,6,2,3,137,0,3,2,167,15,136,157,1,1,239,195,221,255,18,0,7,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,7,184,15,137,158,1,2,133,131,187,207,77,163,245,184,224,25,137,0,3,2,237,15,199,168,1,1,247,185,182,154,19,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block90 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,7,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,195,12,220,87,2,177,219,199,169,178,111,215,159,179,197,186,190,1,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,154,27,168,161,3,2,215,194,175,218,1,225,162,160,170,3,137,0,3,2,164,10,206,59,1,215,226,213,218,2,2,3,2,3,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,251,27,251,192,3,2,243,136,216,251,1,165,142,188,147,5,137,0,3,2,201,10,145,64,2,181,234,235,170,46,243,232,175,176,15,2,3,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,183,14,132,134,1,2,225,247,208,198,255,84,167,198,179,177,231,2,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,159,29,206,171,4,2,137,152,245,241,3,191,152,175,178,1,137,0,3,2,134,11,175,79,2,239,142,136,220,74,137,168,160,232,51,2,3,2,3,0,7,2,3,137,0,3,2,241,14,130,147,1,1,207,243,166,177,141,6]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block91 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,7,2,3,137,0,3,2,184,12,249,82,1,181,144,230,197,166,26,0,7,2,3,2,3,0,7,2,3,137,0,3,2,227,12,154,91,2,251,150,194,133,226,92,221,160,240,254,184,82,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,222,27,242,177,3,2,221,129,215,203,7,139,236,214,187,1,137,0,3,2,190,10,254,61,1,221,129,160,236,8,2,3,2,3,0,0,0,0,2,3,0,0,0,0,0,0,137,0,3,2,194,28,230,210,3,2,145,183,253,49,247,129,238,221,2,137,0,3,2,227,10,215,66,2,167,179,139,238,67,145,231,255,218,78,2,3,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,220,14,173,139,1,2,139,227,162,224,161,131,1,205,181,169,208,169,64,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,232,29,216,193,4,2,195,252,202,174,1,213,183,224,119,137,0,3,2,162,11,195,82,2,229,241,178,208,52,195,156,156,222,5,2,3,2,3,0,7,2,3,137,0,3,2,151,15,237,152,1,1,133,206,137,138,200,17]
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block92 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block89 (.cons rankNineBothNo11H2component_05Block88 (.cons rankNineBothNo11H2component_05Block90 (.nil))))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,209,29,200,204,4,2,251,148,163,173,5,221,210,196,131,3,137,0,3,2,153,11,138,84,1,251,164,238,180,8,2,3,2,3,0,7,2,3,137,0,3,2,203,15,245,171,1,1,137,225,229,146,22,0,7,2,3,137,0,3,2,144,16,141,186,1,2,223,174,215,116,241,143,129,87,0,7,2,3,137,0,3,2,219,16,210,206,1,2,159,255,217,86,249,210,228,62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,153,30,135,227,4,2,197,244,178,232,2,227,207,139,190,2,137,0,3,2,180,11,165,87,1,197,196,215,98,2,3,2,3,0,7,2,3,137,0,3,2,241,15,190,178,1,1,183,203,172,140,20,0,7,2,3,137,0,3,2,184,16,155,193,1,2,213,245,239,84,227,134,213,31,0,7,2,3,137,0,3,2,131,17,197,214,1,2,129,248,140,43,191,253,203,39,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,232,31,134,136,6,2,163,195,142,232,3,245,198,224,109,137,0,3,2,131,12,238,110,2,133,133,199,249,12,163,163,140,253,10,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block93 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,6,2,3,0,7,2,3,0,6,2,3,137,0,3,2,224,16,145,143,1,1,179,215,156,239,225,12,0,7,2,3,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,243,17,130,184,1,1,145,209,207,163,13,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,137,7,196,32,1,229,251,180,226,129,10,0,6,2,3,2,3,0,6,2,3,0,6,2,3,2,3,0,7,2,3,0,6,2,3,2,3,0,6,2,3,0,7,2,3,2,3,0,7,2,3,0,6,2,3,2,3]
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block94 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block92 (.cons rankNineBothNo11H2component_05Block91 (.nil)))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,2,3,0,0,0,0,0,0,137,0,3,2,229,30,171,251,4,2,215,222,218,155,1,225,150,251,193,8,137,0,3,2,209,11,225,90,1,215,174,177,152,7,2,3,2,3,0,7,2,3,137,0,3,2,153,16,202,185,1,1,253,189,128,189,14,0,7,2,3,137,0,3,2,225,16,242,200,1,2,155,136,226,58,173,145,197,5,0,7,2,3,0,0,2,3,137,0,3,2,200,6,238,31,2,229,161,240,225,207,42,195,236,143,216,189,93,0,0,2,3,0,0,2,3,0,0,0,0,0,0,0,0,137,0,3,2,185,32,241,166,6,2,161,189,218,207,3,231,204,160,145,8,137,0,3,2,161,12,162,115,2,151,228,186,138,12,161,189,215,246,7,2,3,2,3,0,0,2,3,0,0,0,0,2,3,0,0,0,0,0,0,0,0,137,0,3,2,135,33,214,168,6,2,159,183,166,183,3,217,162,180,230,6,137,0,3,2,191,12,195,115,2,169,195,169,214,45,159,215,234,173,24,2,3,2,3,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,128,8,128,21,236,245,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block95 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,194,17,198,156,1,2,157,147,152,142,252,82,203,166,186,160,149,78,0,7,2,3,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,155,18,137,187,1,1,197,197,167,12,0,6,2,3,137,0,3,2,220,18,161,201,1,2,223,151,230,161,19,153,174,172,187,26,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,202,19,137,249,1,2,173,158,188,68,139,174,200,82,0,6,2,3,2,3,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,210,7,144,39,1,185,197,249,210,89,0,7,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block95 (.nil))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,7,2,3,2,3,0,7,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,134,8,217,49,2,249,215,181,132,245,24,207,231,232,195,147,38,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,154,8,238,52,2,199,232,230,138,131,64,241,155,250,200,176,54,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,174,8,136,57,2,173,198,137,196,211,51,187,236,153,209,239,45,0,7,2,3,0,6,2,3,2,3,0,7,2,3,0,6,2,3,2,3,0,6,2,3,0,7,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block97 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩],129,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block79 (.cons rankNineBothNo11H2component_05Block78 (.cons rankNineBothNo11H2component_05Block77 (.cons rankNineBothNo11H2component_05Block76 (.cons rankNineBothNo11H2component_05Block75 (.cons rankNineBothNo11H2component_05Block85 (.cons rankNineBothNo11H2component_05Block84 (.nil))))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,244,6,207,15,184,174,1,0,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,231,7,156,20,200,218,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,2,3,0,5,2,3,137,0,3,2,176,16,170,151,1,1,225,218,208,243,156,13,0,6,2,3,137,0,3,2,198,6,136,13,130,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,144,17,184,165,1,1,179,201,244,189,170,2,0,5,2,3,137,0,3,2,206,17,254,177,1,2,137,193,249,209,141,41,191,141,235,214,240,88,0,7,2,3,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,151,18,229,189,1,1,243,231,147,234,11,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,129,19,239,234,1,1,129,200,138,164,8,0,5,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block101 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,5,2,3,137,0,3,2,246,17,247,163,1,2,233,193,176,154,224,86,223,150,175,224,198,31,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,137,0,3,2,209,18,242,195,1,1,241,166,195,86,0,5,2,3,0,5,2,3,137,0,3,2,148,19,223,210,1,2,227,186,204,242,80,149,172,183,255,48,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,132,20,231,132,2,2,169,176,190,73,231,229,137,71,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,232,7,253,40,1,149,198,180,129,46,0,7,2,3,137,0,3,2,195,16,155,193,1,1,175,176,185,6,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block102 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,2,3,0,7,2,3,0,5,2,3,137,0,3,2,162,18,153,170,1,2,215,130,213,159,195,58,225,180,153,248,244,39,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,254,18,176,203,1,1,207,180,243,148,7,0,5,2,3,0,5,2,3,137,0,3,2,195,19,230,218,1,2,237,187,187,246,21,139,143,201,231,53,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,181,20,227,142,2,2,151,132,135,16,237,181,191,38,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,251,7,197,42,1,171,149,128,148,199,7,0,7,2,3,137,0,3,2,235,16,204,200,1,1,153,157,128,8,0,5,2,3,0,7,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block103 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,137,0,3,2,208,18,250,176,1,2,221,141,249,195,196,76,139,252,198,131,149,2,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,174,19,187,211,1,1,133,164,149,243,10,0,5,2,3,0,5,2,3,137,0,3,2,244,19,191,227,1,2,159,230,223,205,4,217,203,158,160,32,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,232,20,196,153,2,2,165,141,249,50,179,191,136,61,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,143,8,157,44,1,249,183,244,222,190,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block104 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block101 (.cons rankNineBothNo11H2component_05Block100 (.cons rankNineBothNo11H2component_05Block99 (.cons rankNineBothNo11H2component_05Block98 (.cons rankNineBothNo11H2component_05Block102 (.nil))))))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,6,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,174,7,164,16,160,172,1,0,2,3,137,0,3,2,232,16,184,189,1,1,181,170,195,6,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,178,8,131,54,2,235,181,195,180,249,5,237,248,215,239,209,41]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block104 (.cons rankNineBothNo11H2component_05Block103 (.nil)))
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,150,17,201,208,1,1,227,239,244,9,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,199,8,150,56,2,185,196,157,174,134,3,143,223,206,195,172,21,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,220,8,224,59,2,135,242,221,136,213,12,177,212,181,195,203,30,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,169,8,161,22,149,164,3,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block107 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block108 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block107 (.nil))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block109 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,5,2,3,137,0,3,2,223,18,190,153,1,2,207,229,196,192,174,53,169,199,163,232,255,21,0,5,2,3,2,3,0,5,2,3,137,0,3,2,249,18,193,163,1,2,193,197,200,184,202,11,199,230,251,139,137,81,0,5,2,3,137,0,3,2,147,19,197,169,1,2,219,219,229,136,129,38,253,129,242,150,197,13,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,137,0,3,2,167,20,179,210,1,2,165,196,136,158,66,131,250,133,229,2,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,253,7,245,35,1,203,205,180,239,235,9,0,5,2,3,0,5,2,3,137,0,3,2,218,21,190,142,2,2,143,199,214,73,185,239,161,31,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block110 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block109 (.nil))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,202,8,233,47,2,131,218,173,159,155,47,149,214,180,175,168,30,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,237,8,203,52,1,161,203,226,203,182,6,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,170,9,229,66,2,225,129,186,201,128,26,167,204,252,200,227,29,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,193,9,134,71,2,223,210,159,130,170,11,153,227,211,209,179,30,0,5,2,3,0,5,2,3,0,0,0,0,2,3,137,0,3,2,217,9,239,73,2,181,224,148,133,245,18,243,162,251,209,169,38,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block111 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block108 (.cons rankNineBothNo11H2component_05Block106 (.cons rankNineBothNo11H2component_05Block105 (.cons rankNineBothNo11H2component_05Block110 (.nil)))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,7,2,3,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block112 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,7,2,3,0,0,0,0,0,0,129,0,4,1,0,7,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,214,6,182,13,194,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block113 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block112 (.nil))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,204,18,193,198,1,1,135,165,193,208,9,0,7,2,3,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block114 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block115 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block116 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨163,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,137,0,3,2,247,18,234,182,1,1,247,239,246,135,237,4,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,158,20,133,235,1,1,221,234,204,204,12,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,148,21,240,162,2,1,135,238,212,7,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,0,7,2,3,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block117 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block115 (.cons rankNineBothNo11H2component_05Block114 (.cons rankNineBothNo11H2component_05Block113 (.nil))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,6,2,3,0,5,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,192,7,189,16,220,164,1,0,2,3,137,0,3,2,221,16,244,181,1,2,241,161,229,148,1,239,229,131,76,2,3,0,5,2,3,2,3,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block118 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,5,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,137,0,3,2,165,19,232,189,1,1,137,216,198,176,245,1,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,207,20,131,244,1,1,163,128,155,144,2,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,147,8,146,43,1,255,137,133,145,221,6,0,5,2,3,0,7,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block119 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,137,0,3,2,172,18,176,153,1,1,199,143,172,167,131,11,0,5,2,3,137,0,3,2,198,18,132,159,1,1,253,162,129,217,147,2,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,137,0,3,2,214,19,174,197,1,1,131,165,170,191,169,8,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,131,21,220,253,1,1,193,203,218,247,5,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,167,8,237,44,1,149,147,231,152,182,5]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block120 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block117 (.cons rankNineBothNo11H2component_05Block116 (.cons rankNineBothNo11H2component_05Block118 (.nil))))
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,254,16,134,204,1,1,205,215,220,4,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,167,17,236,211,1,1,207,200,163,14,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,238,8,161,60,1,181,182,132,173,162,6]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block121 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨137,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block122 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block120 (.cons rankNineBothNo11H2component_05Block119 (.nil)))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,211,17,162,220,1,1,153,134,217,9,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,133,9,211,62,1,167,251,159,232,75,0,5,2,3,0,5,2,3,0,0,2,3,137,0,3,2,155,9,210,66,1,153,224,177,208,171,1,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,189,8,240,22,221,187,3,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block123 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block124 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block123 (.nil))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block125 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,5,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block126 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block125 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,7,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block127 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,7,2,3,0,5,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block128 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block127 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block129 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block124 (.cons rankNineBothNo11H2component_05Block122 (.cons rankNineBothNo11H2component_05Block121 (.cons rankNineBothNo11H2component_05Block126 (.nil)))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,5,2,3,0,7,2,3,2,3,0,5,2,3,0,7,2,3,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block130 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨103,1,false⟩],109,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block111 (.cons rankNineBothNo11H2component_05Block97 (.cons rankNineBothNo11H2component_05Block96 (.cons rankNineBothNo11H2component_05Block94 (.cons rankNineBothNo11H2component_05Block93 (.nil))))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,217,7,184,45,1,151,242,153,150,188,4,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,236,7,170,48,1,169,149,172,141,27,0,6,2,3,0,6,2,3,0,0,2,3,137,0,3,2,255,7,150,52,1,163,198,143,189,199,2,0,7,2,3,0,6,2,3,2,3,0,7,2,3,0,6,2,3,2,3,0,5,2,3,0,5,2,3,2,3]
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block131 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨163,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,244,16,227,185,1,1,141,225,243,7,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,199,6,155,14,244,142,1,0,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block132 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨157,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,157,17,240,192,1,1,227,196,199,21,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,210,6,190,14,175,148,1,0,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block133 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨151,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,200,17,197,200,1,1,145,191,160,5,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,137,0,3,2,221,6,216,14,201,144,1,0,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block134 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,137,0,3,2,133,18,233,186,1,2,181,128,151,15,243,130,161,106,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,238,18,153,231,1,2,175,174,189,7,201,196,173,52,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,189,19,163,254,1,1,157,225,165,4,0,7,2,3,137,0,3,2,219,14,139,153,1,1,197,239,218,163,11,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,226,15,130,184,1,2,251,206,205,255,2,221,168,159,253,20,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,225,7,145,46,2,147,167,220,155,220,29,133,136,220,168,204,61]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block135 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],153,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block131 (.cons rankNineBothNo11H2component_05Block132 (.nil)))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,5,2,3,137,0,3,2,173,4,183,6,230,13,210,134,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,147,18,151,214,1,2,147,160,242,81,165,174,179,127,0,4,2,3,2,3,0,4,2,3,137,0,3,2,223,18,198,235,1,1,241,138,254,2,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,150,15,188,170,1,2,255,206,187,146,91,201,130,158,161,134,1]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨137,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block137 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,159,16,173,195,1,2,251,214,245,89,253,184,166,85]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block138 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,199,16,233,202,1,2,153,169,243,67,195,176,145,82,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block139 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,240,16,240,210,1,2,247,193,244,8,193,205,175,62,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block140 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block135 (.cons rankNineBothNo11H2component_05Block134 (.cons rankNineBothNo11H2component_05Block133 (.nil))))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,218,17,248,179,1,2,139,254,194,11,205,242,212,80,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,193,18,216,222,1,2,209,152,162,75,183,141,250,97,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,142,19,244,244,1,1,187,139,188,219,5,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,189,15,159,177,1,2,133,133,226,163,59,163,214,138,240,91,0,5,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,227,4,210,7,185,19,179,180,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block141 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩],179,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block142 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,206,16,166,204,1,2,161,167,172,75,255,148,169,119]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block143 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,247,16,142,212,1,2,199,128,255,27,205,222,241,64,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block144 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block145 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block146 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨131,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block144 (.cons rankNineBothNo11H2component_05Block143 (.cons rankNineBothNo11H2component_05Block142 (.cons rankNineBothNo11H2component_05Block141 (.nil)))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,0,0,137,0,3,2,135,7,237,15,232,177,1,0,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,253,7,240,20,206,241,2,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block147 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],133,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block140 (.cons rankNineBothNo11H2component_05Block139 (.cons rankNineBothNo11H2component_05Block138 (.cons rankNineBothNo11H2component_05Block137 (.cons rankNineBothNo11H2component_05Block136 (.nil))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,250,6,226,15,242,177,1,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,237,7,181,20,182,225,2,0]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block148 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,172,6,185,12,248,88,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,223,17,216,180,1,2,169,178,132,124,159,240,135,90,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block149 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block150 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,227,18,239,198,1,1,145,247,193,18,0,4,2,3,137,0,3,2,167,19,249,213,1,2,131,180,221,57,149,204,179,9,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,151,20,227,136,2,2,157,220,184,18,195,197,245,10,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,240,7,204,41,1,181,174,131,185,239,2,0,7,2,3,137,0,3,2,223,15,169,175,1,1,179,134,233,230,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,240,16,222,210,1,2,205,221,199,135,1,203,147,220,132,1]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block151 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,145,19,188,206,1,1,175,213,186,16,0,4,2,3,137,0,3,2,214,19,144,222,1,2,189,217,139,28,171,162,241,69,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,200,20,242,146,2,2,251,202,178,18,213,204,202,10,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,131,8,152,43,1,139,144,169,224,246,3,0,7,2,3,137,0,3,2,133,16,130,182,1,1,141,223,205,138,7,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,153,17,229,218,1,2,235,251,182,111,185,168,220,124,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,186,8,236,54,2,203,199,183,200,161,25,141,149,131,196,193,53]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block152 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,226,18,210,179,1,2,253,152,154,222,205,8,235,174,183,147,160,60,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,193,19,214,214,1,1,165,169,206,16,0,4,2,3,0,4,2,3,137,0,3,2,135,20,249,230,1,2,191,221,139,170,14,249,230,167,207,23,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,252,20,232,157,2,2,185,136,239,48,251,218,206,46,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,151,8,243,44,1,153,160,137,231,153,5,0,7,2,3,137,0,3,2,173,16,160,189,1,1,239,184,180,179,16,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block153 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block151 (.cons rankNineBothNo11H2component_05Block150 (.cons rankNineBothNo11H2component_05Block149 (.cons rankNineBothNo11H2component_05Block148 (.cons rankNineBothNo11H2component_05Block152 (.nil))))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,169,18,214,192,1,1,195,208,242,4,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,148,19,184,238,1,1,129,159,208,151,11,0,4,2,3,2,3,0,6,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,144,7,193,15,166,156,1,0,2,3,137,0,3,2,129,16,242,171,1,1,205,190,185,194,18,2,3,2,3,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,208,8,131,57,2,217,162,226,171,237,9,239,178,186,179,212,9,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,229,8,212,60,2,231,173,242,201,254,29,209,224,226,184,188,38]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block154 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,7,1,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block155 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,0,4,2,3,0,6,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block156 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨127,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block153 (.cons rankNineBothNo11H2component_05Block154 (.nil)))
      15 [0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,135,8,154,21,160,253,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block157 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,204,6,153,13,251,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block158 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block157 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block159 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block160 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,216,16,133,197,1,1,181,220,201,6,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block161 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,129,17,201,204,1,1,151,156,206,15,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block162 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block160 (.cons rankNineBothNo11H2component_05Block159 (.cons rankNineBothNo11H2component_05Block158 (.nil))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,181,7,184,16,212,175,1,0,2,3,137,0,3,2,253,16,152,193,1,1,227,140,215,19,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block163 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,171,17,217,212,1,1,225,190,146,20]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block164 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block165 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block164 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block166 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block167 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block166 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block168 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block169 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨113,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block168 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block170 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],115,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block147 (.cons rankNineBothNo11H2component_05Block146 (.cons rankNineBothNo11H2component_05Block145 (.cons rankNineBothNo11H2component_05Block156 (.cons rankNineBothNo11H2component_05Block155 (.nil))))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block171 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,219,6,199,13,200,105,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block172 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block171 (.nil))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block173 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block174 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block175 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨163,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,147,17,139,208,1,1,199,147,255,12]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block176 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block174 (.cons rankNineBothNo11H2component_05Block173 (.cons rankNineBothNo11H2component_05Block172 (.nil))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,198,7,209,16,253,167,1,0,2,3,137,0,3,2,242,16,193,185,1,2,199,159,224,6,241,220,161,47,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block177 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block178 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block179 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block176 (.cons rankNineBothNo11H2component_05Block175 (.cons rankNineBothNo11H2component_05Block177 (.cons rankNineBothNo11H2component_05Block178 (.nil)))))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,189,17,133,216,1,1,241,129,137,13,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,137,0,3,2,233,17,208,224,1,1,227,188,184,16,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3]
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block180 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨137,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block181 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block182 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block181 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block184 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨127,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block183 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block185 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block182 (.cons rankNineBothNo11H2component_05Block179 (.cons rankNineBothNo11H2component_05Block180 (.nil))))
      27 [0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,137,0,3,2,196,8,141,23,194,196,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block186 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block187 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨107,1,false⟩,⟨113,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block186 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block188 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],109,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block170 (.cons rankNineBothNo11H2component_05Block169 (.cons rankNineBothNo11H2component_05Block167 (.cons rankNineBothNo11H2component_05Block165 (.cons rankNineBothNo11H2component_05Block162 (.cons rankNineBothNo11H2component_05Block161 (.cons rankNineBothNo11H2component_05Block163 (.nil))))))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,176,8,189,22,190,172,3,0,0,5,2,3,0,5,2,3,2,3]
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block189 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,208,17,194,158,1,2,225,215,213,249,141,5,167,230,215,211,225,35,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,170,18,182,189,1,1,169,173,189,231,12]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block190 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,137,0,3,2,183,18,166,173,1,2,179,151,129,252,148,34,229,254,163,247,204,57,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,149,19,139,207,1,1,139,144,253,172,8,0,4,2,3,0,4,2,3,137,0,3,2,217,19,229,222,1,2,145,207,157,148,87,151,130,237,240,22,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block191 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block192 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,132,19,229,184,1,1,241,159,136,214,207,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,172,20,200,237,1,1,219,162,211,133,5,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,133,8,128,42,1,151,132,130,213,205,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block193 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block194 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,218,18,188,159,1,2,157,134,131,201,142,73,203,200,201,168,133,71,0,4,2,3,137,0,3,2,245,18,173,165,1,2,143,145,148,172,172,40,233,255,131,254,214,23,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,135,20,153,205,1,2,241,245,131,55,151,160,145,19,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,237,20,154,245,1,1,185,248,138,224,7,0,4,2,3,0,4,2,3,137,0,3,2,184,21,230,135,2,2,187,144,167,199,27,221,164,216,182,27,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,188,8,209,46,2,151,229,177,134,147,3,161,196,220,172,133,22]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block195 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block193 (.cons rankNineBothNo11H2component_05Block192 (.cons rankNineBothNo11H2component_05Block191 (.cons rankNineBothNo11H2component_05Block190 (.cons rankNineBothNo11H2component_05Block189 (.nil))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,230,6,233,13,213,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,210,7,250,16,192,174,1,0,2,3,137,0,3,2,156,17,219,192,1,2,171,157,193,44,145,140,211,150,1,2,3,137,0,3,2,228,17,249,211,1,1,133,188,224,20,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block196 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,136,19,200,165,1,2,163,212,226,238,165,17,181,173,193,195,146,36,0,4,2,3,137,0,3,2,163,19,214,171,1,2,177,166,140,232,156,41,215,168,188,249,165,39,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,184,20,133,213,1,2,143,237,136,215,70,209,130,211,232,39,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,159,21,202,254,1,1,135,214,168,177,7,0,4,2,3,0,4,2,3,137,0,3,2,236,21,241,145,2,2,213,184,227,158,72,179,224,226,182,27,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block197 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,4,2,3,137,0,3,2,157,19,203,161,1,2,239,204,203,196,234,34,137,146,207,241,242,76,0,4,2,3,2,3,0,4,2,3,137,0,3,2,184,19,146,172,1,2,161,232,214,187,56,231,217,223,161,139,3,0,4,2,3,137,0,3,2,211,19,191,178,1,2,251,171,140,162,242,22,221,211,228,233,47,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,235,20,192,221,1,2,197,238,254,204,27,163,152,173,146,18,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,213,21,216,136,2,1,237,128,222,147,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,181,8,215,40,2,177,144,251,216,238,37,215,194,157,133,235,15,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block198 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block195 (.cons rankNineBothNo11H2component_05Block194 (.cons rankNineBothNo11H2component_05Block196 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,223,8,165,51,1,253,198,187,131,151,4,0,7,2,3,137,0,3,2,189,17,150,216,1,1,211,184,155,7,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,208,8,181,48,2,233,205,237,234,252,43,159,153,231,165,192,11,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,245,8,160,53,1,195,129,153,139,159,6,0,7,2,3,137,0,3,2,232,17,183,224,1,1,181,244,211,10,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,178,9,208,67,2,131,218,247,147,237,34,149,138,147,226,200,43]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block199 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨137,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block200 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block199 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block201 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,5,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨111, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block202 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block201 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block203 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,137,0,3,2,178,19,233,142,1,2,151,220,221,226,177,45,161,197,173,132,157,71,0,4,2,3,2,3,0,4,2,3,137,0,3,2,248,19,200,160,1,2,165,221,204,174,131,64,131,237,217,251,208,59,0,4,2,3,2,3,0,4,2,3,137,0,3,2,145,20,237,166,1,1,169,238,200,149,199,2,0,7,2,3,2,3,0,4,2,3,137,0,3,2,252,20,144,192,1,2,135,160,207,224,210,60,177,224,185,235,231,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,153,21,214,204,1,2,137,236,128,214,189,51,191,148,187,150,175,16,0,4,2,3,137,0,3,2,183,21,157,212,1,2,243,196,193,252,201,44,165,226,226,135,228,42,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,203,8,207,37,2,203,133,222,193,220,50,141,135,188,143,205,55,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block204 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block203 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,246,8,250,44,1,227,157,207,129,11,0,4,2,3,0,4,2,3,137,0,3,2,164,24,202,210,2,2,215,190,128,40,193,161,221,21,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,204,9,237,59,2,219,217,210,249,160,33,253,243,181,187,224,40,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,244,9,234,65,1,233,239,199,220,65,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,0,0,2,3,137,0,3,2,184,10,146,77,2,169,250,179,187,146,17,159,216,182,235,234,38]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block205 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block202 (.cons rankNineBothNo11H2component_05Block200 (.cons rankNineBothNo11H2component_05Block198 (.cons rankNineBothNo11H2component_05Block197 (.nil)))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,230,8,172,50,2,163,194,195,191,137,15,245,225,196,209,192,48,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,139,9,175,55,1,129,250,229,130,222,5,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,202,9,168,70,2,193,234,214,185,229,25,199,181,177,158,250,35,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,225,9,230,74,2,255,153,166,236,211,16,249,209,212,220,219,23,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,210,8,198,23,139,214,3,0]
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block206 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block207 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block206 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_05Block208 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block207 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,130,0,142,3,179,3,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block209 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,0,7,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block210 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block209 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block211 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩,⟨103,1,false⟩,⟨107,1,false⟩],109,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block210 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨54, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block212 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨101,1,false⟩],105,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block188 (.cons rankNineBothNo11H2component_05Block185 (.cons rankNineBothNo11H2component_05Block184 (.cons rankNineBothNo11H2component_05Block187 (.nil)))))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,2,3]
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block213 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩],103,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block68 (.cons rankNineBothNo11H2component_05Block33 (.cons rankNineBothNo11H2component_05Block32 (.cons rankNineBothNo11H2component_05Block31 (.cons rankNineBothNo11H2component_05Block30 (.cons rankNineBothNo11H2component_05Block29 (.cons rankNineBothNo11H2component_05Block130 (.cons rankNineBothNo11H2component_05Block129 (.cons rankNineBothNo11H2component_05Block128 (.nil))))))))))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,6,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,7,2,3,0,5,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,5,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,2,3]
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_05Block214 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩],91,6⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_05Block213 (.cons rankNineBothNo11H2component_05Block212 (.cons rankNineBothNo11H2component_05Block211 (.cons rankNineBothNo11H2component_05Block208 (.cons rankNineBothNo11H2component_05Block205 (.cons rankNineBothNo11H2component_05Block204 (.nil)))))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,0,0,2,3,137,0,3,2,210,10,242,75,2,151,158,230,189,148,37,161,147,247,199,192,25,0,4,2,3,0,4,2,3,0,0,0,0,2,3,137,0,3,2,236,10,193,76,2,157,128,152,255,189,30,203,129,245,206,166,25,0,7,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,6,2,3,0,6,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,236,3,219,5,254,10,233,39,150,198,14,0]
      (by decide) ⟨45, rfl⟩ (by decide +kernel)
end

theorem part0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩],91,6⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_05Block214

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,137,0,3,2,171,19,227,50,165,131,7,0,2,3,0,0,137,0,3,2,185,19,211,51,144,183,7,0,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block2 (.cons rankNineBothNo11H2component_27Block1 (.cons rankNineBothNo11H2component_27Block0 (.nil))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨283,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,20,236,53,196,139,7,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨277,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block6 (.cons rankNineBothNo11H2component_27Block4 (.cons rankNineBothNo11H2component_27Block3 (.cons rankNineBothNo11H2component_27Block5 (.nil)))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,150,20,211,52,190,158,7,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,246,5,168,9,220,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨271,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨263,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,170,21,169,54,184,236,6,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block8 (.cons rankNineBothNo11H2component_27Block7 (.cons rankNineBothNo11H2component_27Block9 (.nil))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,163,6,230,10,243,53,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨257,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,191,21,168,54,134,232,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨241,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block13 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨233,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,137,0,3,2,190,42,153,168,1,242,135,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,154,22,147,55,129,201,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block14 (.cons rankNineBothNo11H2component_27Block11 (.cons rankNineBothNo11H2component_27Block10 (.cons rankNineBothNo11H2component_27Block12 (.nil)))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,201,6,241,11,224,68,0,0,6,2,3,137,0,3,2,228,6,241,12,221,84,0]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨227,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,179,22,194,55,215,183,6,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨227,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block17 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,237,42,179,170,1,146,154,83,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block16 (.cons rankNineBothNo11H2component_27Block15 (.nil)))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,254,6,215,13,160,100,0]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨223,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨223,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block20 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,142,43,246,171,1,150,217,84,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨197,1,false⟩],379,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,190,23,138,57,205,160,6,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨189, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨197,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block22 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,247,44,245,182,1,255,239,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block23 (.nil))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨193,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨193,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block25 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,158,45,231,184,1,170,238,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨193,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block26 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨191,1,false⟩],383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,221,23,166,57,210,163,6,0,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨191,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block28 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,178,45,226,185,1,192,241,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block29 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨181,1,false⟩],397,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨198, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨181,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block31 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,155,46,234,190,1,231,172,104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨181,1,false⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block32 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨173,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,195,24,245,57,216,242,5,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨173,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block34 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,245,46,153,195,1,187,150,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨173,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block35 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block30 (.cons rankNineBothNo11H2component_27Block24 (.cons rankNineBothNo11H2component_27Block19 (.cons rankNineBothNo11H2component_27Block18 (.cons rankNineBothNo11H2component_27Block21 (.cons rankNineBothNo11H2component_27Block27 (.cons rankNineBothNo11H2component_27Block33 (.nil))))))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,176,7,150,15,244,129,1,0,0,6,2,3,137,0,3,2,213,7,197,16,143,157,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,6,2,3,0,4,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,130,25,128,57,237,159,5,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block38 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block39 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,47,140,201,1,229,239,115,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block40 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,170,25,254,57,134,170,5,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block42 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block43 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,187,48,243,204,1,206,166,120,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨157,1,false⟩],163,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block44 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,130,0,186,19,196,53,2,3,0,4,2,3,130,0,135,41,128,74,2,3]
      (by decide) ⟨81, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,213,25,199,58,232,172,5,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block46 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block47 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,140,49,247,208,1,189,138,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩,⟨151,1,false⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block48 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,130,0,150,35,163,93,2,3,0,7,2,3,130,0,166,23,145,38,2,3]
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨137,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block41 (.cons rankNineBothNo11H2component_27Block37 (.cons rankNineBothNo11H2component_27Block36 (.cons rankNineBothNo11H2component_27Block45 (.cons rankNineBothNo11H2component_27Block49 (.nil))))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,207,8,219,19,141,223,1,0,2,3,2,3,137,0,3,2,206,20,141,148,2,2,221,213,142,84,183,148,134,106,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,141,19,242,47,194,227,5,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,137,0,3,2,208,19,246,51,190,172,7,0,2,3,0,0,137,0,3,2,222,19,232,52,216,226,7,0,0,7,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block53 (.cons rankNineBothNo11H2component_27Block52 (.cons rankNineBothNo11H2component_27Block51 (.nil))))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨283,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block55 (.cons rankNineBothNo11H2component_27Block54 (.nil)))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,188,20,199,53,129,176,7,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,129,6,195,9,173,37,0]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,151,21,195,54,170,140,7,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨277,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],277,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block58 (.cons rankNineBothNo11H2component_27Block57 (.cons rankNineBothNo11H2component_27Block56 (.cons rankNineBothNo11H2component_27Block59 (.nil)))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨271,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨263,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,211,21,244,54,151,251,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block60 (.cons rankNineBothNo11H2component_27Block61 (.nil)))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,175,6,133,11,175,56,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨257,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,232,21,132,55,148,235,6,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨241,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨241,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block65 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,210,42,144,169,1,245,250,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block63 (.cons rankNineBothNo11H2component_27Block62 (.cons rankNineBothNo11H2component_27Block64 (.nil))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,213,6,147,12,243,71,0]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨233,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,197,22,164,56,157,228,6,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨233,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block68 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,144,43,128,172,1,143,227,84,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block70 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨227,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,22,227,56,180,221,6,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block71 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨227,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block70 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,192,43,161,174,1,247,129,87,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨119, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨223,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block73 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨223,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block72 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,225,43,233,175,1,220,201,88,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block74 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨197,1,false⟩],383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,235,23,217,57,237,174,6,0,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block75 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨197,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block74 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,205,45,136,187,1,136,162,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block76 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block69 (.cons rankNineBothNo11H2component_27Block67 (.cons rankNineBothNo11H2component_27Block66 (.cons rankNineBothNo11H2component_27Block71 (.cons rankNineBothNo11H2component_27Block73 (.nil))))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,241,6,151,13,206,88,0,0,6,2,3,137,0,3,2,139,7,254,13,236,104,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,190,7,194,15,238,135,1,0,0,6,2,3,137,0,3,2,228,7,245,16,169,164,1,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block77 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨193,1,false⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,128,24,163,54,160,237,4,0,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block78 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨193,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block77 (.nil))
      38 [0,0,0,0,0,0,137,0,3,2,245,45,255,188,1,135,172,102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block79 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨193,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block78 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block80 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block76 (.cons rankNineBothNo11H2component_27Block75 (.nil)))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block81 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨191,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,139,24,190,58,177,169,6,0,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block82 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨191,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block81 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,46,253,189,1,157,181,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block83 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block82 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block84 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨181,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block85 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨181,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block84 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,244,46,148,195,1,201,144,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block86 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨181,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block85 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block87 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨173,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,242,24,245,58,154,138,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨210, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block88 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨173,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block87 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,208,47,207,199,1,194,150,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block89 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨173,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block88 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block90 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block83 (.cons rankNineBothNo11H2component_27Block80 (.cons rankNineBothNo11H2component_27Block79 (.cons rankNineBothNo11H2component_27Block86 (.cons rankNineBothNo11H2component_27Block89 (.nil))))))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block91 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,178,25,152,57,137,139,5,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block92 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block91 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block93 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block92 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,202,48,211,205,1,142,151,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block94 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨163,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block93 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block95 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,219,25,128,58,183,147,5,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨250, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],379,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block95 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨189, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block97 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block96 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,152,49,197,209,1,242,231,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨157,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block97 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,130,0,237,17,240,52,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],505,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,134,26,239,58,147,161,5,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨252, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block99 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block101 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block100 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,234,49,213,213,1,228,231,130,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block102 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨151,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block101 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,130,0,208,40,179,77,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block103 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block90 (.cons rankNineBothNo11H2component_27Block94 (.cons rankNineBothNo11H2component_27Block98 (.cons rankNineBothNo11H2component_27Block102 (.nil)))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,224,8,206,19,240,216,1,0,2,3,2,3,2,3,137,0,3,2,138,21,224,160,2,2,139,155,148,148,1,165,182,204,71,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,7,2,3,130,0,152,22,170,47,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,224,40,175,77,2,3,0,7,2,3,130,0,174,23,236,32,2,3,0,4,2,3,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,130,0,157,22,176,39,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,130,0,0,0,0,0,0,4,2,3,0,0]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block104 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,244,26,182,61,219,205,5,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block104 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block105 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,189,51,168,224,1,234,150,144,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,205,70,146,200,1,2,3,130,0,218,82,218,172,1,2,3,130,0,227,84,206,158,1,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block107 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨131,1,false⟩,⟨137,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block106 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block108 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],369,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,128,19,174,46,199,144,5,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,137,0,3,2,166,19,209,48,231,250,5,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block109 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨337,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block110 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,182,20,250,153,1,2,209,233,199,206,1,183,243,254,171,1]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block111 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨313,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block112 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block110 (.cons rankNineBothNo11H2component_27Block109 (.cons rankNineBothNo11H2component_27Block108 (.nil))))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,137,0,3,2,234,19,222,52,141,202,7,0,0,6,2,3,2,3,0,0,0,0,0,0,137,0,3,2,249,19,152,53,240,218,7,0,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block113 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],309,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block112 (.cons rankNineBothNo11H2component_27Block111 (.nil)))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,129,21,231,162,1,2,147,246,237,164,1,133,139,226,222,2,0,4,2,3,137,0,3,2,153,21,214,170,1,2,169,218,145,169,2,159,168,192,107,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,216,20,253,53,180,171,7,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block114 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨283,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,248,7,163,21,1,205,245,228,228,164,1,0,4,2,3,137,0,3,2,128,8,252,21,1,223,183,157,253,130,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block115 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block113 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,155,21,254,165,1,1,239,231,234,26,0,4,2,3,137,0,3,2,179,21,129,174,1,1,253,152,254,27,0,7,2,3,2,3,0,4,2,3,137,0,3,2,129,22,208,195,1,1,151,251,168,32,0,4,2,3,2,3,0,6,2,3,137,0,3,2,137,6,214,9,196,38,0]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block116 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨281,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,179,21,219,54,157,142,7,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block117 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨277,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,130,8,222,21,1,227,143,163,211,133,7,0,4,2,3,137,0,3,2,139,8,185,22,1,177,161,189,245,253,8,0,7,2,3,2,3]
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block118 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block117 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,4,1,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,170,22,251,183,1,2,143,180,244,53,233,132,229,21,0,4,2,3,137,0,3,2,196,22,237,192,1,2,221,241,169,7,139,156,165,51,0,7,2,3,2,3,0,4,2,3,137,0,3,2,150,23,232,216,1,2,183,141,209,137,2,129,182,229,207,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,178,23,168,225,1,1,227,241,242,45,0,7,2,3,2,3,0,4,2,3,137,0,3,2,175,24,184,131,2,2,173,184,128,230,1,187,154,151,116,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block119 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨271,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,142,8,156,22,1,241,222,134,236,211,8,0,4,2,3,137,0,3,2,150,8,249,22,1,171,252,241,160,160,2]
      (by decide) ⟨180, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block120 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block119 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,183,41,253,161,1,180,151,75,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,201,22,133,188,1,2,149,200,165,90,147,185,147,156,2,0,4,2,3,137,0,3,2,228,22,144,197,1,2,207,249,169,201,2,169,211,247,254,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,182,23,207,221,1,2,205,219,247,158,1,155,193,249,142,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,211,23,167,230,1,1,241,164,254,28,0,7,2,3,2,3,0,4,2,3,137,0,3,2,209,24,152,137,2,2,191,220,170,144,2,185,135,181,152,1,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,243,24,192,154,2,1,247,215,221,126]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block121 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨263,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,236,41,182,164,1,145,188,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,240,21,209,55,191,134,7,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block122 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block120 (.cons rankNineBothNo11H2component_27Block118 (.cons rankNineBothNo11H2component_27Block115 (.cons rankNineBothNo11H2component_27Block114 (.cons rankNineBothNo11H2component_27Block116 (.nil))))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,140,22,136,180,1,2,225,202,221,195,1,167,219,174,152,2,0,4,2,3,137,0,3,2,165,22,226,188,1,2,243,192,193,161,1,165,166,150,60,0,7,2,3,2,3,0,4,2,3,137,0,3,2,246,22,156,212,1,2,185,158,162,63,143,133,181,105,0,4,2,3,2,3,0,4,2,3,137,0,3,2,146,23,197,220,1,1,205,179,144,22,0,7,2,3,2,3,0,0,0,4,2,3,2,3,0,6,2,3,137,0,3,2,183,6,155,11,146,58,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block123 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨257,1,false⟩],317,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,150,42,171,166,1,209,163,79,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,133,22,210,55,206,242,6,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block124 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],253,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block122 (.cons rankNineBothNo11H2component_27Block121 (.cons rankNineBothNo11H2component_27Block123 (.nil))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block125 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨241,1,false⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block126 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨241,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block125 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,139,43,226,171,1,171,197,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,204,8,254,24,1,143,157,155,232,156,2,0,4,2,3,137,0,3,2,213,8,230,25,1,213,175,167,205,244,4,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,248,23,185,211,1,2,235,139,164,128,1,237,226,244,150,2,0,4,2,3,137,0,3,2,148,24,213,221,1,2,177,146,248,72,215,176,196,206,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,235,24,154,249,1,2,179,184,163,224,1,229,210,150,132,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,138,25,253,130,2,1,143,159,216,6,0,7,2,3,2,3,0,4,2,3,137,0,3,2,144,26,153,170,2,2,193,255,167,57,199,236,141,141,1,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block127 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨233,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,227,22,245,56,212,225,6,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block128 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨233,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block127 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,201,43,216,174,1,242,184,87,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block129 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨227,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,253,22,247,56,134,212,6,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block130 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨227,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block129 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,250,43,254,176,1,222,224,89,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block131 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨223,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨179, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block132 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨223,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block131 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,155,44,200,178,1,232,174,91,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,241,24,193,228,1,1,131,198,196,10,0,4,2,3,137,0,3,2,142,25,199,239,1,1,249,191,186,9,0,7,2,3,2,3,0,4,2,3,137,0,3,2,233,25,168,141,2,1,139,171,164,21,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block133 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block124 (.cons rankNineBothNo11H2component_27Block126 (.cons rankNineBothNo11H2component_27Block128 (.cons rankNineBothNo11H2component_27Block130 (.nil)))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,222,6,172,12,149,74,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,180,26,213,189,2,1,185,185,169,249,3,0,4,2,3,0,4,2,3,137,0,3,2,217,26,177,201,2,1,179,238,206,145,5,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,251,6,177,13,179,91,0,0,0,0,6,2,3,137,0,3,2,148,7,154,14,147,108,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block134 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨197,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,139,24,190,58,185,169,6,0,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block135 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨197,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block134 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,46,254,189,1,165,182,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block135 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block137 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨193,1,false⟩],521,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,137,0,3,2,165,53,247,177,4,1,141,187,208,29,2,3,137,0,3,2,230,53,253,193,4,2,231,128,186,44,209,133,150,183,2,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block138 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨193,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block137 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,142,7,246,22,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,206,7,208,22,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block139 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨193,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block138 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,178,46,249,191,1,212,200,105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,161,8,237,21,2,3,0,4,2,3,130,0,186,8,252,21,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,224,26,132,136,2,2,251,211,210,51,221,147,177,113,0,4,2,3,137,0,3,2,255,26,230,148,2,2,225,204,243,19,167,153,169,139,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,225,27,151,183,2,2,195,147,220,8,213,136,133,61,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,152,29,174,244,2,1,167,240,166,165,1,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block140 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block139 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,193,29,214,140,3,1,145,159,144,213,3,0,4,2,3,0,4,2,3,137,0,3,2,234,29,167,155,3,1,131,254,174,142,2,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,209,31,154,241,2,1,245,142,218,145,4,0,7,2,3,137,0,3,2,250,14,239,118,2,199,170,249,198,25,241,169,209,240,178,1,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block141 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨191,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,171,24,179,58,159,158,6,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block142 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨191,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block141 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,199,46,249,192,1,147,214,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block143 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block142 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block144 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨181,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block145 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨181,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block144 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,179,47,154,198,1,195,200,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,208,27,197,153,2,1,201,128,128,31,0,4,2,3,137,0,3,2,240,27,147,167,2,1,171,171,145,16,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block146 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨181,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block145 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,137,0,3,2,185,15,224,126,1,141,169,209,173,33,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block147 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],181,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block143 (.cons rankNineBothNo11H2component_27Block140 (.cons rankNineBothNo11H2component_27Block136 (.cons rankNineBothNo11H2component_27Block133 (.cons rankNineBothNo11H2component_27Block132 (.cons rankNineBothNo11H2component_27Block146 (.nil)))))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,200,7,225,15,145,140,1,0,0,6,2,3,137,0,3,2,238,7,151,17,191,169,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block148 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨173,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,147,25,222,59,202,151,6,0,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block149 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨173,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block148 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,143,48,222,202,1,232,226,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block150 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨173,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block149 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block151 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,235,8,176,17,242,125,0,137,0,3,2,215,17,201,136,1,2,245,253,185,132,29,179,241,149,159,203,1,2,3,137,0,3,2,239,17,190,145,1,2,187,194,195,149,188,1,157,205,204,154,164,1,137,0,3,2,136,18,237,150,1,2,185,135,172,150,167,1,143,212,191,145,42,2,3,2,3,2,3,2,3,137,0,3,2,148,19,154,187,1,2,199,160,188,216,138,1,241,243,139,244,167,1,2,3,2,3,2,3,2,3,137,0,3,2,245,19,219,223,1,1,191,130,243,159,9,2,3,2,3,2,3,137,0,3,2,180,21,236,169,2,2,139,146,138,116,193,184,251,7,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,130,0,140,19,195,53,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block152 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,true⟩,⟨163,1,true⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,137,0,3,2,161,51,216,150,3,2,237,157,134,101,251,144,251,195,1,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,181,52,166,185,3,2,201,237,207,206,1,255,190,165,212,3,2,3,2,3,2,3,137,0,3,2,185,53,191,224,3,2,223,238,184,186,3,153,167,204,146,2,137,0,3,2,212,53,242,230,3,2,197,141,214,139,1,227,222,168,44,2,3,2,3,137,0,3,2,168,54,255,254,3,2,231,162,252,71,209,227,162,48,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,248,55,184,187,4,2,233,155,214,68,223,226,160,51,2,3,2,3,137,0,3,2,215,56,195,223,4,2,139,158,201,189,2,205,162,200,131,1]
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block153 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block152 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,153,57,157,238,4,2,255,232,190,214,2,249,206,157,215,2,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block154 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],397,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block153 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,235,9,170,15,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,144,10,192,14,2,3]
      (by decide) ⟨198, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block155 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block154 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,49,238,208,1,211,255,124,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,185,10,150,13,2,3,0,4,2,3,130,0,196,10,222,12,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,142,29,208,184,2,2,137,243,195,115,191,213,181,179,1,0,4,2,3,137,0,3,2,175,29,222,199,2,2,235,178,248,87,237,163,192,203,1,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,154,30,186,240,2,1,183,190,248,231,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block156 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block155 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,137,0,3,2,226,31,139,204,2,1,189,220,212,155,140,2,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,142,32,184,204,2,1,243,186,187,188,129,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,187,32,251,193,2,1,161,187,209,204,186,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,192,15,213,119,2,245,252,222,151,154,1,179,162,220,160,159,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,182,34,131,170,2,1,223,152,166,231,74,0,7,2,3,137,0,3,2,163,16,224,140,1,2,205,229,234,186,18,155,199,235,155,129,1,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block157 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block151 (.cons rankNineBothNo11H2component_27Block147 (.cons rankNineBothNo11H2component_27Block150 (.nil))))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block158 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,true⟩,⟨157,1,true⟩],721,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,253,25,182,50,245,238,2,0,2,3,137,0,3,2,204,50,249,243,2,2,137,228,221,246,3,191,236,177,241,2,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,157,52,157,166,3,2,211,140,247,44,197,216,193,186,2,2,3,137,0,3,2,206,52,206,175,3,1,249,207,189,61,2,3,2,3,137,0,3,2,180,53,149,202,3,2,247,186,240,175,3,193,188,163,196,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,172,55,195,146,4,2,217,196,180,119,239,232,129,141,3,137,0,3,2,201,55,164,155,4,1,229,202,203,48]
      (by decide) ⟨360, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block159 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block158 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,137,0,3,2,128,57,163,209,4,2,215,140,132,204,1,225,232,253,186,1,2,3,2,3,137,0,3,2,225,57,222,246,4,2,181,219,163,227,2,243,207,133,69,137,0,3,2,163,58,129,134,5,2,193,218,171,142,2,199,153,147,181,2,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨286, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block160 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block159 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,207,9,146,14,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block161 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block160 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,217,49,232,212,1,141,227,129,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,130,0,130,10,255,12,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,169,10,238,11,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,212,29,201,196,2,2,183,253,229,23,129,238,201,166,1,0,4,2,3,137,0,3,2,247,29,162,212,2,2,213,254,160,20,211,246,230,141,1,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block162 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block161 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,175,32,151,183,2,1,131,198,187,239,173,1,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,219,32,144,184,2,1,205,146,196,210,190,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,138,33,188,178,2,1,159,217,201,255,176,2,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,229,15,159,124,2,203,253,180,141,73,141,219,243,162,216,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,137,35,249,144,2,1,225,162,242,161,165,1,0,7,2,3,137,0,3,2,203,16,144,146,1,2,243,204,173,140,147,1,165,142,128,238,225,1,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block163 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block162 (.nil))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,153,39,201,140,1,1,145,247,240,191,144,1,0,4,2,3,0,7,2,3,2,3,0,4,2,3,130,0,187,40,156,79,2,3,0,7,2,3,130,0,145,22,225,39,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,130,0,0,0,0,0,0,4,2,3,0,0]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block164 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,true⟩,⟨151,1,true⟩],727,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,169,26,166,51,179,243,2,0,137,0,3,2,181,51,191,253,2,2,157,217,195,112,203,176,157,151,2,2,3,137,0,3,2,203,51,220,130,3,2,195,152,134,207,1,213,235,165,183,3,2,3,2,3,2,3,137,0,3,2,168,52,222,152,3,1,237,131,221,39,2,3,2,3,2,3,137,0,3,2,161,53,129,183,3,2,177,184,160,61,215,138,227,172,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,187,54,175,220,3,2,189,196,225,201,2,171,159,136,42,2,3,2,3,2,3,137,0,3,2,195,55,214,134,4,2,139,186,228,216,2,205,182,192,233,1,137,0,3,2,224,55,202,141,4,2,233,213,230,205,2,223,216,240,173,1,2,3,2,3,137,0,3,2,183,56,205,167,4,2,179,235,168,160,1,229,175,236,149,2,0,4,2,3,2,3]
      (by decide) ⟨363, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block165 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block164 (.nil))
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,137,0,3,2,143,58,237,232,4,2,221,255,207,117,139,254,166,27,2,3,2,3,137,0,3,2,242,58,230,143,5,2,167,182,208,198,1,145,156,173,227,1,137,0,3,2,182,59,214,159,5,2,171,145,145,147,1,173,185,176,140,2,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block166 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block165 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,231,9,208,11,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block167 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block166 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,173,50,128,217,1,147,247,134,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,159,30,188,209,2,2,253,151,168,141,1,235,135,143,17,0,4,2,3,0,4,2,3,137,0,3,2,194,30,228,225,2,1,241,237,149,126]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block168 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block167 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,177,31,162,180,2,1,179,244,249,184,39,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,128,33,143,163,2,1,193,243,130,175,189,2,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,174,33,193,157,2,1,175,191,185,248,165,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,221,33,192,151,2,1,245,247,149,156,9,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,141,16,151,129,1,2,217,184,140,236,181,1,239,204,174,249,135,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,226,35,168,243,1,1,139,188,187,220,180,2]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block169 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block168 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,137,0,3,2,244,16,247,151,1,2,145,163,253,200,130,1,247,133,194,217,140,1,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,130,0,163,33,250,95,2,3,0,4,2,3,130,0,205,37,217,85,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,130,0,201,22,130,25,2,3,0,4,2,3,0,0,130,0,0,0,0,0]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block170 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,152,27,234,61,233,210,5,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block171 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block170 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0]
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block172 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block171 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,129,52,233,227,1,138,220,148,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,130,0,254,63,197,206,1,2,3,130,0,203,76,176,175,1,2,3,130,0,177,82,163,153,1,2,3,130,0,133,83,179,118,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block173 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block172 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,130,0,232,31,212,95,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0]
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block174 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,204,27,179,62,131,199,5,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block175 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block174 (.nil))
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,0,0,2,3,0,4,2,3,0,0,130,0,161,61,196,195,1,2,3,130,0,187,69,234,174,1,2,3,130,0,184,76,129,160,1,2,3,130,0,233,78,197,137,1,2,3,130,0,128,79,185,129,1,2,3,130,0,248,79,207,87,2,3,130,0,0,0,0,0,130,0,0,0,0,0]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block176 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩,⟨131,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block175 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,52,253,232,1,251,195,155,1,0,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,218,31,200,92,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block177 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨127,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block173 (.cons rankNineBothNo11H2component_27Block169 (.cons rankNineBothNo11H2component_27Block163 (.cons rankNineBothNo11H2component_27Block157 (.cons rankNineBothNo11H2component_27Block156 (.nil))))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,188,38,201,180,1,1,175,228,195,210,144,2,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,130,0,252,17,197,52,2,3,0,4,2,3,130,0,207,40,198,75,2,3,0,7,2,3,130,0,165,23,162,32,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,255,9,163,29,197,214,5,0]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block178 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],101,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons hcut01 (.cons hcut02 (.cons hcut03 (.cons hcut04 (.cons hcut05 (.cons rankNineBothNo11H2component_27Block50 (.cons rankNineBothNo11H2component_27Block103 (.cons rankNineBothNo11H2component_27Block107 (.cons rankNineBothNo11H2component_27Block177 (.cons rankNineBothNo11H2component_27Block176 (.nil)))))))))))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,223,9,151,28,193,161,5,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,241,9,233,28,173,192,5,0,0,0,0,0,130,0,202,182,2,170,154,4,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,130,0,133,39,189,68,2,3,0,7,2,3,2,3,0,4,2,3,130,0,199,39,203,47,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,5,2,3,0,5,2,3,2,3]
      (by decide) ⟨50, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block179 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨89,2,true⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,129,7,245,9,181,19,154,143,1,0,0,0,0,0,0,0,0,0,137,0,3,2,250,9,174,19,172,138,1,0,137,0,3,2,197,19,132,145,1,2,227,130,216,226,189,1,149,221,187,136,171,1,2,3,137,0,3,2,253,9,148,20,141,164,1,0,0,4,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,166,10,137,20,224,147,1,0,137,0,3,2,177,5,203,7,141,21,0,137,0,3,2,174,20,129,153,1,2,235,167,152,168,14,237,150,170,153,100,137,0,3,2,198,20,180,160,1,2,129,244,162,148,79,167,157,180,221,30,2,3,137,0,3,2,145,21,171,180,1,2,147,147,192,219,107,197,210,128,128,94,2,3,137,0,3,2,171,21,180,187,1,1,191,136,201,237,20,2,3,137,0,3,2,169,10,166,22,170,217,1,0]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block180 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨89,2,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block179 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,175,10,164,20,250,150,1,0,137,0,3,2,182,5,213,7,200,21,0,137,0,3,2,203,20,170,156,1,2,253,199,190,141,166,1,155,152,234,201,119,137,0,3,2,226,20,241,163,1,2,191,212,250,210,114,249,156,190,184,119,2,3,137,0,3,2,174,21,159,184,1,2,197,254,218,246,98,131,235,162,183,46,2,3,137,0,3,2,200,21,188,191,1,1,193,159,241,131,2,2,3,137,0,3,2,187,22,187,220,1,2,159,130,133,150,15,217,143,163,154,106,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,185,10,193,20,165,154,1,0,137,0,3,2,187,5,224,7,133,22,0,137,0,3,2,232,20,229,159,1,2,215,197,128,201,68,225,186,184,227,139,1,137,0,3,2,128,21,193,167,1,2,245,223,176,250,88,179,226,234,182,121,2,3,137,0,3,2,204,21,169,188,1,2,191,149,139,255,105,185,180,218,234,109,2,3,137,0,3,2,231,21,218,195,1,1,203,214,148,148,19,2,3,137,0,3,2,219,22,172,225,1,2,197,171,202,153,118,227,161,174,223,112,2,3,137,0,3,2,250,22,135,240,1,2,171,222,206,210,77,237,209,183,228,123,2,3,137,0,3,2,198,10,210,23,143,136,2,0,137,0,3,2,209,10,152,24,192,150,2,0]
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block181 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨89,2,true⟩],213,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block180 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,10,224,21,192,173,1,0,137,0,3,2,214,5,156,8,228,24,0,137,0,3,2,137,22,215,179,1,2,129,185,133,255,95,231,177,154,200,66,137,0,3,2,162,22,174,188,1,2,155,142,141,178,125,141,189,228,184,134,1,2,3,137,0,3,2,243,22,226,211,1,2,209,221,130,174,122,135,238,228,245,12,2,3,137,0,3,2,143,23,136,220,1,1,245,128,232,143,19,2,3,137,0,3,2,138,24,179,253,1,2,219,160,137,194,75,189,135,170,249,19,2,3,137,0,3,2,171,24,248,141,2,2,173,168,186,179,2,187,154,152,232,16,137,0,3,2,206,24,243,151,2,2,183,190,150,199,78,129,187,146,220,62,2,3,2,3,2,3,2,3,2,3,137,0,3,2,254,10,211,26,168,249,2,0,2,3,137,0,3,2,138,11,203,27,138,162,3,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,130,0,0,0,0,0]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block182 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨89,2,true⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block181 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,244,1,255,1,159,2,0,0,6,2,3,137,0,3,2,253,1,150,2,219,2,0,0,0,137,0,3,2,207,11,164,28,189,142,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,217,11,166,24,211,216,1,0,137,0,3,2,142,6,151,9,249,30,0,137,0,3,2,212,24,175,224,1,2,233,128,137,233,33,247,217,211,181,115,137,0,3,2,241,24,155,235,1,2,203,255,143,190,72,205,197,157,218,30,2,3,130,0,149,20,247,64,2,3,2,3,130,0,246,21,211,60,2,3,2,3,130,0,243,26,196,40,2,3,2,3,130,0,152,27,141,34,2,3,130,0,0,0,0,0,2,3,2,3,2,3,0,0,137,0,3,2,222,11,177,28,159,136,3,0,0,0,0,4,2,3,2,3,0,6,2,3,2,3,0,0,137,0,3,2,145,12,165,27,201,178,2,0]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,161,7,150,10,220,19,213,142,1,0,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,183,10,187,20,205,153,1,0,137,0,3,2,186,5,222,7,248,21,0,137,0,3,2,226,20,137,159,1,2,209,167,196,208,60,199,251,217,197,82,2,3,2,3,137,0,3,2,186,10,206,21,215,188,1,0,0,4,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,228,10,194,21,241,169,1,0,137,0,3,2,209,5,145,8,162,24,0,137,0,3,2,235,21,247,175,1,2,163,150,214,200,98,181,253,134,202,71,2,3,2,3,137,0,3,2,212,22,173,207,1,2,219,205,132,141,11,253,159,160,219,77,2,3,137,0,3,2,240,22,189,215,1,1,215,186,244,220,14,2,3,137,0,3,2,232,10,245,23,241,249,1,0]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_27Block184 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block183 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,10,224,21,200,173,1,0,137,0,3,2,215,5,156,8,229,24,0,137,0,3,2,137,22,223,179,1,2,141,220,253,167,136,1,171,221,167,152,46,2,3,2,3,137,0,3,2,243,22,236,211,1,2,197,242,216,165,128,1,243,222,237,196,54,2,3,137,0,3,2,144,23,147,220,1,1,249,153,220,235,8,2,3,137,0,3,2,139,24,191,253,1,2,151,159,154,161,5,161,218,183,232,36,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,249,10,255,21,180,177,1,0,137,0,3,2,220,5,168,8,172,25,0,137,0,3,2,168,22,221,183,1,2,207,167,199,147,19,169,149,243,136,134,1,2,3,2,3,137,0,3,2,148,23,196,216,1,2,247,182,180,239,48,193,217,166,254,66,2,3,137,0,3,2,176,23,131,225,1,1,227,161,150,230,1,2,3,137,0,3,2,173,24,141,131,2,2,173,138,132,200,24,187,131,207,195,47,2,3,137,0,3,2,206,24,130,148,2,2,195,214,171,139,68,149,164,240,162,111,2,3,137,0,3,2,135,11,173,25,215,175,2,0,137,0,3,2,146,11,248,25,157,192,2,0]
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block185 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],211,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block184 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,176,11,169,23,191,199,1,0,137,0,3,2,249,5,232,8,191,28,0,137,0,3,2,213,23,204,206,1,2,241,216,134,69,151,238,174,227,3,2,3,2,3,137,0,3,2,199,24,190,243,1,2,177,168,183,201,74,247,250,203,190,32,2,3,137,0,3,2,229,24,132,253,1,1,253,138,219,195,11,2,3,130,0,166,24,225,54,2,3,2,3,130,0,140,26,138,49,2,3,130,0,177,26,182,43,2,3,2,3,2,3,2,3,2,3,2,3,137,0,3,2,193,11,202,28,235,177,3,0,0,6,2,3,137,0,3,2,242,1,246,1,255,1,0,0,0,137,0,3,2,206,11,246,27,189,251,2,0,0,0,0,4,2,3,2,3,0,6,2,3,137,0,3,2,255,1,145,2,202,2,0]
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block186 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨83,2,true⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_27Block185 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,137,2,170,2,143,3,0,0,0,137,0,3,2,150,12,159,27,207,175,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,160,12,135,26,141,249,1,0,137,0,3,2,180,6,236,9,203,35,0,130,0,0,0,0,0,2,3,0,0,137,0,3,2,166,12,233,26,163,145,2,0,0,0,0,4,2,3,2,3,0,6,2,3,2,3,0,0,137,0,3,2,219,12,222,25,180,211,1,0,0,6,2,3,137,0,3,2,170,2,137,3,222,6,0,0,0,137,0,3,2,251,12,219,24,198,169,1,0,0,0,137,0,3,2,144,13,202,23,140,136,1,0,0,0,137,0,3,2,166,13,211,22,226,110,0,0,6,2,3,2,3,0,6,2,3,137,0,3,2,209,2,252,3,178,13,0,0,0,137,0,3,2,222,13,195,18,161,45,0,0,0,137,0,3,2,249,13,207,15,241,21,0,0,0]
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block187 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],81,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNineBothNo11H2component_27Block178 hcut01 hcut02 hcut03 hcut04 hcut05) (.cons rankNineBothNo11H2component_27Block182 (.cons rankNineBothNo11H2component_27Block186 (.nil))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,2,3,0,5,2,3,137,0,3,2,219,6,218,13,202,56,224,245,29,0,0,5,2,3,0,5,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,157,2,238,2,238,5,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,176,12,185,26,195,128,2,0,137,0,3,2,188,6,255,9,210,36,0,130,0,0,0,0,0,0,0,0,0,137,0,3,2,196,12,191,26,230,244,1,0,137,0,3,2,198,6,129,10,252,34,0,0,0,0,0,137,0,3,2,217,12,216,25,211,210,1,0,137,0,3,2,209,6,218,9,139,30,0,0,6,2,3,2,3,0,6,2,3,137,0,3,2,194,2,218,3,211,11,0,0,0,137,0,3,2,142,13,141,23,243,124,0,0,0,137,0,3,2,168,13,180,21,222,88,0,0,0,137,0,3,2,185,13,242,19,200,63,0,0,0,0,6,2,3,0,0,0,5,2,3,0,5,2,3,137,0,3,2,101,106,111,124,0]
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_27Block188 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons (rankNineBothNo11H2component_27Block187 hcut01 hcut02 hcut03 hcut04 hcut05) (.nil))
      5 [0,0,0,0,0,5,2,3,0,5,2,3,2,3,137,0,3,2,107,116,133,1,183,1,0]
      (by decide) ⟨37, rfl⟩ (by decide +kernel)
end

theorem part1 (hcut01 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut02 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut03 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut04 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21)) (hcut05 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21)) : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],75,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  (rankNineBothNo11H2component_27Block188 hcut01 hcut02 hcut03 hcut04 hcut05)

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],459,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,137,0,3,2,150,19,196,42,172,204,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,2,3,137,0,3,2,191,19,193,44,228,136,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨421,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,151,20,239,43,165,186,3,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨397,1,true⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,202,20,195,44,140,190,3,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],389,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block1 (.cons rankNineBothNo11H2component_26Block0 (.cons rankNineBothNo11H2component_26Block2 (.nil))))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,236,19,154,47,143,240,4,0,2,3,0,4,2,3,2,3,137,0,3,2,131,20,221,48,189,180,5,0,2,3,2,3,137,0,3,2,194,20,254,51,201,185,6,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨373,1,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,130,21,207,45,211,205,3,0,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨367,1,true⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,144,21,224,45,180,200,3,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],355,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block3 (.cons rankNineBothNo11H2component_26Block4 (.cons rankNineBothNo11H2component_26Block5 (.nil))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,234,20,197,54,150,191,7,0,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨337,1,true⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,21,140,47,248,217,3,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨220, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨337,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block7 (.nil))
      33 [0,0,0,0,137,0,3,2,203,41,241,162,1,236,130,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨331,1,true⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,239,21,163,47,142,220,3,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block9 (.nil))
      37 [0,0,0,0,0,0,0,0,137,0,3,2,235,41,173,164,1,158,179,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨313,1,true⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,164,22,136,48,157,223,3,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨313,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block11 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block10 (.cons rankNineBothNo11H2component_26Block8 (.cons rankNineBothNo11H2component_26Block6 (.nil))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,20,151,41,135,160,1,228,201,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,180,21,160,57,221,182,8,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,195,21,166,57,216,162,8,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,219,42,199,169,1,173,176,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,170,22,169,58,146,138,8,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,243,42,212,170,1,223,185,83,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨283,1,true⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,133,23,232,49,209,239,3,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨283,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block16 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨281,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,137,0,3,2,151,44,176,178,1,139,150,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,140,23,162,59,248,215,7,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block15 (.cons rankNineBothNo11H2component_26Block14 (.cons rankNineBothNo11H2component_26Block13 (.cons rankNineBothNo11H2component_26Block12 (.cons rankNineBothNo11H2component_26Block17 (.nil))))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,207,42,129,169,1,253,236,81,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,199,6,236,10,185,48,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,44,223,177,1,206,195,90,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨277,1,true⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,154,23,173,50,175,250,3,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨277,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block20 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block21 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,178,44,212,179,1,206,190,92,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨271,1,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,176,23,193,50,246,251,3,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨271,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block23 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block24 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,220,44,210,181,1,220,196,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨263,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,206,23,137,60,171,196,7,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block26 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,149,45,176,184,1,230,180,97,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨257,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,23,128,60,169,178,7,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block28 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,194,45,194,186,1,243,215,99,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨241,1,true⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,167,24,223,52,151,145,4,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨241,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block30 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨241,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block31 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,192,46,206,192,1,132,167,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],239,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block29 (.cons rankNineBothNo11H2component_26Block27 (.cons rankNineBothNo11H2component_26Block25 (.cons rankNineBothNo11H2component_26Block22 (.cons rankNineBothNo11H2component_26Block19 (.cons rankNineBothNo11H2component_26Block18 (.cons rankNineBothNo11H2component_26Block32 (.nil))))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,248,6,202,12,142,73,0,0,6,2,3,137,0,3,2,162,7,235,13,161,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,193,7,129,15,247,114,0]
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨233,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,203,24,145,61,150,150,7,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨233,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block34 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,132,47,242,195,1,157,250,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨227,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,230,24,155,61,155,149,7,0,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨227,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block36 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,184,47,187,198,1,158,238,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨223,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨223,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block38 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,220,47,158,200,1,174,241,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block33 (.cons rankNineBothNo11H2component_26Block35 (.cons rankNineBothNo11H2component_26Block37 (.nil))))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,221,7,247,15,254,135,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨197,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,128,26,240,62,177,246,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨197,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block41 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,49,133,213,1,149,134,130,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,237,67,186,184,1,2,3,130,0,233,79,143,149,1,2,3,130,0,164,80,170,124,2,3,130,0,193,80,165,111,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block42 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨193,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,150,26,194,56,174,178,4,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨193,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block44 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨193,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block45 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,50,158,215,1,149,223,132,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,252,67,240,180,1,2,3,130,0,140,79,236,148,1,2,3,130,0,252,79,233,102,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨193,1,false⟩],223,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block46 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨111, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨191,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,162,26,181,63,253,236,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨191,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block48 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,160,50,174,216,1,139,145,134,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,203,63,180,190,1,2,3,130,0,205,71,128,171,1,2,3,130,0,239,78,253,139,1,2,3,130,0,193,79,239,106,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨191,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block49 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,130,0,169,29,220,93,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block43 (.cons rankNineBothNo11H2component_26Block40 (.cons rankNineBothNo11H2component_26Block39 (.cons rankNineBothNo11H2component_26Block47 (.nil)))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,149,8,214,17,155,176,1,0,0,6,2,3,137,0,3,2,190,8,162,19,144,213,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨181,1,false⟩],457,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨228, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨181,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block52 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,148,51,161,222,1,211,197,141,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,7,2,3,2,3,130,0,177,60,219,186,1,2,3,130,0,254,62,206,179,1,2,3,130,0,161,76,189,143,1,2,3,130,0,184,76,248,135,1,2,3,130,0,175,77,204,94,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],181,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block51 (.cons rankNineBothNo11H2component_26Block50 (.cons rankNineBothNo11H2component_26Block53 (.nil))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,227,35,190,77,2,3,0,7,2,3,2,3,0,4,2,3,130,0,222,37,132,59,2,3,0,4,2,3,130,0,137,38,176,45,2,3,0,7,2,3,2,3,130,0,174,150,2,189,234,4,2,3,130,0,0,0,0,0]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨173,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,147,27,170,64,204,199,6,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,130,0,133,60,133,175,1,2,3,2,3]
      (by decide) ⟨234, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨173,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block55 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,248,51,171,227,1,187,139,148,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,130,0,176,74,206,108,2,3,2,3,130,0,238,74,142,90,2,3,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block54 (.cons rankNineBothNo11H2component_26Block56 (.nil)))
      25 [0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,187,37,165,58,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨163,1,false⟩],613,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,217,27,247,59,151,220,4,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,0,0]
      (by decide) ⟨306, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨163,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block58 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,253,52,154,234,1,176,150,157,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,130,0,217,52,217,171,1,2,3,2,3,2,3,2,3,130,0,210,68,232,136,1,2,3,130,0,128,69,184,127,2,3,2,3,2,3,2,3,130,0,191,70,165,84,2,3,130,0,241,70,140,72,2,3,130,0,0,0,0,0,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block59 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,215,30,142,84,2,3,0,4,2,3,130,0,175,36,218,72,2,3,0,7,2,3,2,3,0,4,2,3,130,0,249,36,161,55,2,3,0,4,2,3,130,0,175,37,255,40,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,254,234,1,129,201,5,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨157,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,133,28,203,60,243,223,4,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,130,0,234,55,132,146,1,2,3,2,3,2,3,130,0,225,64,164,129,1,2,3,130,0,172,65,254,116,2,3,2,3,2,3,2,3,130,0,160,66,197,96,2,3,2,3,130,0,240,66,191,81,2,3,2,3,2,3]
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨157,1,false⟩],263,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block61 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,210,53,210,238,1,157,151,163,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,2,3,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,165,36,168,59,2,3,0,4,2,3,2,3,0,4,2,3,130,0,215,36,199,47,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0]
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩,⟨151,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,172,54,171,243,1,152,213,169,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,180,28,207,61,204,233,4,0,2,3,2,3,130,0,161,62,202,76,2,3,130,0,193,62,242,71,2,3,2,3,2,3,130,0,0,0,0,0,130,0,0,0,0,0,2,3,2,3,2,3,130,0,0,0,0,0,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,151,35,192,69,2,3,0,4,2,3,2,3,0,4,2,3,130,0,195,35,229,60,2,3,0,7,2,3,2,3]
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_26Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block60 (.cons rankNineBothNo11H2component_26Block57 (.cons rankNineBothNo11H2component_26Block62 (.nil))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,197,9,231,20,214,210,1,0,2,3,130,0,189,21,169,25,2,3,2,3,2,3,2,3,2,3,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,130,0,197,159,2,191,184,4,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],137,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block64 (.cons rankNineBothNo11H2component_26Block63 (.nil)))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,228,10,234,32,201,145,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,145,56,187,255,1,187,128,187,1,0,0,0,137,0,3,2,172,29,242,50,172,135,2,0,0,4,2,3,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,204,143,2,150,249,3,2,3]
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_26Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_26Block65 (.nil))
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,253,56,160,133,2,229,200,195,1,0,0,0,2,3,130,0,0,0,0,0,0,0,0,0,137,0,3,2,201,57,128,130,2,152,187,178,1,0,0,0,0,0,0,0,137,0,3,2,238,59,213,219,1,133,193,84,0,0,0,0,6,2,3,0,6,2,3,2,3,0,0,0,0,137,0,3,2,250,60,249,191,1,157,157,46,0,0,0,0,0,0,0,137,0,3,2,222,61,148,166,1,173,161,25,0,0,0]
      (by decide) ⟨51, rfl⟩ (by decide +kernel)
end

theorem part2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨101,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_26Block66

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],459,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,134,19,143,42,180,195,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,137,0,3,2,175,19,138,44,213,254,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨421,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨397,1,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],379,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block1 (.cons rankNineBothNo11H2component_25Block0 (.cons rankNineBothNo11H2component_25Block2 (.nil))))
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,219,19,223,46,128,228,4,0,2,3,0,4,2,3,2,3,137,0,3,2,242,19,161,48,132,167,5,0,2,3,2,3,137,0,3,2,176,20,189,51,197,169,6,0,0,0,0,0,2,3,2,3,137,0,3,2,217,20,129,54,198,172,7,0,2,3]
      (by decide) ⟨189, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨373,1,true⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,150,45,216,196,3,2,191,142,176,230,4,185,203,142,226,2,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨367,1,true⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,197,45,139,204,3,2,229,174,145,180,4,195,183,223,65,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],355,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block3 (.cons rankNineBothNo11H2component_25Block4 (.cons rankNineBothNo11H2component_25Block5 (.nil))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨337,1,true⟩],461,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,140,46,211,187,3,2,167,175,187,202,1,145,187,197,153,1,137,0,3,2,169,46,193,196,3,1,231,168,163,53,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨230, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨337,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block7 (.nil))
      40 [0,0,0,0,137,0,3,2,168,41,165,161,1,243,197,74,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,130,0,238,6,130,19,2,3,0,4,2,3,130,0,255,6,243,18,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨331,1,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,164,46,175,188,3,2,159,209,249,133,2,217,226,144,196,4,137,0,3,2,193,46,216,195,3,2,165,170,198,71,131,168,236,244,3,137,0,3,2,222,46,219,204,3,1,229,177,161,74,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨331,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block9 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,131,7,205,18,2,3,0,4,2,3,130,0,149,7,223,18,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨313,1,true⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,244,46,183,183,3,2,183,135,134,96,129,162,150,62,2,3,2,3,137,0,3,2,204,47,246,213,3,2,253,152,180,166,3,235,164,222,201,4,137,0,3,2,234,47,213,221,3,2,143,177,140,190,1,233,135,218,156,1,137,0,3,2,136,48,154,231,3,1,143,227,249,31,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨313,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block11 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,207,7,167,18,2,3,0,4,2,3,130,0,228,7,167,18,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block8 (.cons rankNineBothNo11H2component_25Block6 (.cons rankNineBothNo11H2component_25Block10 (.nil))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,225,20,245,40,191,158,1,179,149,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,162,21,217,56,228,161,8,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,177,21,151,57,137,180,8,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,137,0,3,2,200,41,224,162,1,238,242,75,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,215,22,233,189,1,2,249,213,185,137,1,207,183,141,144,2,0,6,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,183,42,243,167,1,206,227,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,151,22,224,57,136,246,7,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,207,42,255,168,1,170,234,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,199,23,213,204,1,1,199,232,155,16,0,4,2,3,137,0,3,2,226,23,199,214,1,1,133,132,232,8,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨283,1,true⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,137,0,3,2,226,47,185,175,3,2,139,198,253,166,1,205,149,170,196,4,137,0,3,2,153,48,242,185,3,2,255,249,181,135,4,249,139,205,167,1,2,3,2,3,2,3,137,0,3,2,239,48,194,216,3,1,207,158,164,38,2,3,137,0,3,2,170,49,129,230,3,2,173,232,207,226,1,187,130,210,226,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨283,1,false⟩],401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block16 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block17 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,43,129,176,1,206,226,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,171,8,162,17,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,231,8,248,16,2,3,0,4,2,3,130,0,240,8,232,16,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,196,24,130,222,1,2,137,238,174,224,1,191,193,237,94,0,4,2,3,137,0,3,2,224,24,224,232,1,2,235,252,150,63,237,171,173,152,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,186,25,213,133,2,2,161,154,255,188,1,231,243,155,226,1,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨281,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,242,43,209,176,1,190,179,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,249,22,139,59,169,227,7,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨277,1,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,211,47,206,158,3,2,135,243,213,175,1,177,171,220,46,2,3,2,3,137,0,3,2,164,48,229,184,3,2,133,233,217,246,2,163,157,192,190,2,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,178,49,224,226,3,1,193,200,191,34,2,3,137,0,3,2,238,49,197,240,3,2,131,227,234,224,3,149,193,207,124,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨277,1,false⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block20 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨277,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block21 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,141,44,244,177,1,222,216,90,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,130,0,208,8,145,17,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,243,8,201,16,2,3,0,4,2,3,130,0,252,8,174,16,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,230,24,234,226,1,2,231,162,230,51,145,247,215,73,0,4,2,3,137,0,3,2,130,25,229,237,1,2,229,248,152,33,195,205,174,232,1,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,221,25,171,139,2,1,177,175,171,155,8,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block18 (.cons rankNineBothNo11H2component_25Block15 (.cons rankNineBothNo11H2component_25Block14 (.cons rankNineBothNo11H2component_25Block13 (.cons rankNineBothNo11H2component_25Block12 (.cons rankNineBothNo11H2component_25Block19 (.nil)))))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,172,42,174,167,1,197,161,80,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,169,23,223,200,1,2,139,164,229,105,205,189,243,87,0,4,2,3,137,0,3,2,196,23,185,210,1,2,145,252,252,211,1,247,208,221,201,1,0,7,2,3,2,3,0,6,2,3,137,0,3,2,194,6,223,10,193,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨271,1,true⟩],563,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,150,48,229,167,3,2,189,238,151,43,171,133,167,174,2,2,3,2,3,137,0,3,2,232,48,199,194,3,2,199,130,247,166,3,241,149,149,142,1,137,0,3,2,160,49,187,205,3,2,203,184,132,221,2,141,252,218,228,1,2,3,2,3,2,3,137,0,3,2,248,49,184,237,3,1,219,170,134,36,2,3,137,0,3,2,181,50,196,251,3,2,209,156,193,172,3,183,184,236,228,2,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨281, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨271,1,false⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block24 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨271,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block25 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,183,44,239,179,1,224,217,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,130,0,220,8,207,16,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,255,8,147,16,2,3,0,4,2,3,130,0,137,9,251,15,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,137,25,237,231,1,2,221,194,214,159,1,139,143,220,141,2,0,4,2,3,137,0,3,2,166,25,135,243,1,2,167,218,168,210,1,145,144,251,83,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,129,26,160,145,2,1,211,237,194,21,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨263,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,186,23,223,59,165,210,7,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block27 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,240,44,202,182,1,216,194,95,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨257,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,209,23,150,60,216,199,7,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block29 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,156,45,217,184,1,145,224,97,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨241,1,true⟩],633,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,239,47,130,240,2,2,227,193,141,147,4,181,226,230,199,1,2,3,2,3,2,3,137,0,3,2,231,48,218,144,3,2,213,249,179,20,211,211,235,142,1,137,0,3,2,128,49,133,150,3,2,183,246,166,176,2,129,193,194,195,3,2,3,2,3,137,0,3,2,204,49,146,170,3,2,173,177,242,159,2,251,217,233,248,2,137,0,3,2,231,49,150,177,3,1,169,164,143,71,2,3,2,3,2,3,137,0,3,2,139,51,198,220,3,2,195,232,239,150,3,213,192,211,145,2,2,3,2,3,137,0,3,2,225,51,210,250,3,2,185,142,237,109,207,239,187,139,2,137,0,3,2,157,52,243,134,4,2,181,146,138,94,179,252,253,165,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨316, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨241,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block31 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨241,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block32 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,253,8,177,14,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,160,9,225,13,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,197,9,232,12,2,3,0,4,2,3,130,0,207,9,185,12,2,3]
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨241,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block33 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,153,46,222,190,1,233,158,104,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,202,26,219,132,2,2,163,158,165,8,245,211,132,58,0,4,2,3,137,0,3,2,233,26,168,145,2,2,217,129,246,151,1,239,135,171,75,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,202,27,162,179,2,1,157,165,141,96,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,129,29,215,239,2,1,175,131,187,83,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,169,29,216,135,3,1,129,130,247,145,3,0,4,2,3,0,4,2,3,137,0,3,2,210,29,146,150,3,1,171,212,223,161,1,0,7,2,3,2,3]
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨233,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,182,24,242,60,200,164,7,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨233,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block35 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,220,46,253,193,1,248,232,107,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block30 (.cons rankNineBothNo11H2component_25Block28 (.cons rankNineBothNo11H2component_25Block23 (.cons rankNineBothNo11H2component_25Block22 (.cons rankNineBothNo11H2component_25Block26 (.cons rankNineBothNo11H2component_25Block34 (.nil)))))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,135,27,242,191,2,1,179,166,171,162,6,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,173,27,253,198,2,1,161,232,152,209,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,211,27,169,220,2,1,143,216,141,216,4,0,6,2,3,137,0,3,2,243,6,186,12,216,71,0,0,6,2,3,137,0,3,2,156,7,218,13,185,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,0,0,137,0,3,2,187,7,200,14,215,105,0,137,0,3,2,238,14,217,112,2,143,189,137,141,195,1,233,128,182,250,31]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨227,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,209,24,170,61,146,156,7,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨227,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block38 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,145,47,195,196,1,220,213,110,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨223,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨223,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block40 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,180,47,164,198,1,232,211,112,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block37 (.cons rankNineBothNo11H2component_25Block36 (.cons rankNineBothNo11H2component_25Block39 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,215,7,227,15,172,133,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨197,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,234,25,162,62,150,229,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨197,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block43 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,180,49,251,210,1,248,194,127,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨197,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block44 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,true⟩,⟨193,1,true⟩],721,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,129,26,192,50,131,240,2,0,2,3,137,0,3,2,214,50,136,245,2,2,141,250,216,137,3,155,242,167,137,1,2,3,2,3,2,3,137,0,3,2,176,51,167,138,3,1,195,228,149,46,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,190,53,198,203,3,2,243,235,157,232,1,165,182,198,215,1,2,3,2,3,2,3,137,0,3,2,197,54,174,244,3,2,197,173,136,60,227,190,186,164,3,137,0,3,2,225,54,131,251,3,2,135,191,177,250,1,177,221,133,151,3,2,3,2,3,137,0,3,2,182,55,144,148,4,2,157,190,157,108,139,229,229,191,2,0,4,2,3,2,3]
      (by decide) ⟨360, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨193,1,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block46 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨289, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨193,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block47 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,0,0,0,0,2,3,2,3,2,3]
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨193,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block48 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,137,0,3,2,224,49,145,213,1,159,149,130,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,130,0,140,66,154,195,1,2,3,130,0,133,71,216,182,1,2,3,0,4,2,3,0,4,2,3,137,0,3,2,218,29,199,197,2,1,245,211,227,211,3,0,4,2,3,0,4,2,3,137,0,3,2,252,29,165,213,2,1,191,146,180,225,4]
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨193,1,false⟩],239,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block49 (.nil))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,233,30,216,255,2,1,133,162,158,238,1,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,181,32,144,203,3,1,175,128,129,213,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,226,32,181,226,1,1,225,153,175,154,47,0,4,2,3,0,4,2,3,0,0,137,0,3,2,144,33,148,219,1,1,187,155,191,239,187,2,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,137,0,3,2,232,15,207,124,2,247,220,247,195,74,225,158,168,250,226,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,144,35,149,174,1,1,133,139,207,230,200,1,0,7,2,3,137,0,3,2,206,16,201,146,1,2,191,143,208,149,214,1,217,144,199,213,162,1]
      (by decide) ⟨119, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block42 (.cons rankNineBothNo11H2component_25Block41 (.cons rankNineBothNo11H2component_25Block45 (.nil))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,137,0,3,2,186,15,237,126,1,199,169,247,165,16,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,142,8,192,17,229,172,1,0,0,6,2,3,137,0,3,2,183,8,138,19,254,208,1,0,0,0,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨191,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,140,26,230,62,249,219,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨191,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block52 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,246,49,160,214,1,218,195,131,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,223,72,150,177,1,2,3,130,0,222,80,154,152,1,2,3,130,0,252,80,156,139,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨191,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block53 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],449,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨224, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block55 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,234,50,139,220,1,237,229,138,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,130,0,243,58,233,202,1,2,3,130,0,133,65,172,185,1,2,3,130,0,199,78,233,148,1,2,3,130,0,150,79,216,118,2,3,130,0,203,79,131,98,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨181,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block56 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,130,0,169,12,236,42,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,130,0,211,14,131,40,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block51 (.cons rankNineBothNo11H2component_25Block50 (.cons rankNineBothNo11H2component_25Block54 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨173,1,false⟩],467,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,252,26,231,63,252,201,6,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨233, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨173,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block59 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,204,51,143,225,1,178,155,145,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,2,3,0,4,2,3,0,0,2,3,130,0,157,63,163,179,1,2,3,130,0,250,68,216,165,1,2,3,130,0,148,76,164,144,1,2,3,130,0,171,76,176,137,1,2,3,130,0,158,77,214,98,2,3,130,0,182,77,163,90,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block60 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,171,30,181,90,2,3,0,7,2,3,2,3,0,4,2,3,130,0,221,37,248,67,2,3,0,7,2,3,2,3,0,4,2,3,130,0,156,38,209,48,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,189,9,198,18,137,133,1,0,137,0,3,2,213,18,221,140,1,2,231,233,242,200,77,145,189,210,223,119,2,3,137,0,3,2,236,18,159,146,1,1,211,145,254,131,9,2,3,137,0,3,2,209,19,178,168,1,2,189,233,225,175,38,235,131,255,154,77,2,3,137,0,3,2,236,19,178,179,1,2,211,150,255,230,64,133,170,182,245,78,137,0,3,2,136,20,129,186,1,2,161,223,186,157,82,231,216,216,213,25,2,3,2,3,2,3,2,3,130,0,162,21,134,36,2,3,2,3,2,3,2,3,2,3,130,0,0,0,0,0,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,true⟩,⟨163,1,true⟩],759,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,193,27,172,53,138,131,3,0,2,3,2,3,2,3,137,0,3,2,156,54,135,157,3,2,201,248,162,164,1,255,199,154,234,1,2,3,0,4,2,3,2,3,2,3,137,0,3,2,145,55,221,185,3,2,207,202,156,157,3,169,220,155,236,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,154,58,144,160,4,2,177,172,224,164,2,215,144,199,62,2,3,2,3,2,3]
      (by decide) ⟨379, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block63 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,172,59,185,208,4,2,183,163,234,231,1,129,212,249,93,137,0,3,2,202,59,171,216,4,2,141,235,153,206,2,219,253,162,64,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block64 (.nil))
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,170,65,171,155,1,2,3,2,3,2,3,2,3,2,3,2,3,130,0,0,0,0,0,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block65 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,209,52,246,231,1,221,143,154,1,0,0,4,2,3,0,4,2,3,137,0,3,2,169,32,188,129,3,1,167,206,255,143,4,0,4,2,3,0,4,2,3,137,0,3,2,207,32,141,148,3,1,149,234,165,17,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,197,33,228,158,1,1,255,133,166,242,163,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,163,35,201,123,1,197,167,193,245,189,1,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,211,35,199,113,1,235,198,206,200,44,0,4,2,3,0,4,2,3,0,0,137,0,3,2,134,36,143,103,1,201,197,188,221,57,0,7,2,3,130,0,134,16,175,30,2,3,0,4,2,3,130,0,223,30,239,86,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,true⟩,⟨157,1,true⟩],769,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,238,27,136,54,208,136,3,0,2,3,137,0,3,2,173,54,240,145,3,1,211,209,182,46,2,3,2,3,2,3,137,0,3,2,159,55,235,172,3,2,247,159,234,36,193,223,231,129,2,2,3,137,0,3,2,254,55,181,196,3,2,175,157,235,156,3,201,151,155,185,2,2,3,137,0,3,2,151,56,206,202,3,2,241,224,139,249,1,151,176,196,37,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,167,59,246,180,4,2,143,138,152,239,1,233,130,140,143,1,2,3,2,3]
      (by decide) ⟨384, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block67 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,0,0]
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block68 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,165,53,168,236,1,211,129,160,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,130,0,199,54,153,165,1,2,3,130,0,231,57,221,157,1,2,3,130,0,198,61,195,149,1,2,3,2,3,2,3,2,3,130,0,161,69,185,113,2,3,130,0,207,69,167,103,2,3,2,3,2,3,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,4,2,3,137,0,3,2,248,32,154,144,3,1,233,211,246,54,0,4,2,3,0,4,2,3,137,0,3,2,158,33,198,163,3,1,235,164,253,9,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block70 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block62 (.cons rankNineBothNo11H2component_25Block61 (.cons rankNineBothNo11H2component_25Block58 (.cons rankNineBothNo11H2component_25Block57 (.cons rankNineBothNo11H2component_25Block66 (.nil))))))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,177,30,224,91,2,3,0,4,2,3,130,0,240,35,160,79,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,210,168,2,130,162,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,129,37,205,73,2,3,0,7,2,3,130,0,154,17,243,24,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,130,0,136,18,152,19,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block71 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,true⟩,⟨151,1,true⟩],773,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,156,28,250,54,228,143,3,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,170,56,240,189,3,2,189,243,248,253,1,171,248,154,80,2,3,137,0,3,2,139,57,178,214,3,2,165,214,208,219,2,131,248,222,239,2,2,3,137,0,3,2,164,57,235,220,3,2,187,215,237,139,2,157,236,214,233,1,2,3,2,3,2,3,137,0,3,2,139,58,253,247,3,1,245,143,171,36,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,188,60,175,203,4,2,197,239,248,232,2,227,212,255,188,2,2,3]
      (by decide) ⟨386, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_25Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],615,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block71 (.nil))
      47 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,0,0,130,0,223,46,202,163,1,2,3,2,3,2,3,130,0,231,51,183,151,1,2,3,130,0,232,53,247,146,1,2,3,2,3,2,3,2,3,130,0,196,64,171,116,2,3,2,3,2,3,130,0,177,65,193,98,2,3,130,0,253,65,175,85,2,3,2,3,2,3,2,3,130,0,0,0,0,0,2,3,130,0,0,0,0,0,2,3,2,3]
      (by decide) ⟨307, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block73 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block72 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,255,53,251,240,1,191,175,166,1,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,137,0,3,2,203,33,167,123,1,163,205,165,214,254,1,0,4,2,3,0,4,2,3,0,0,137,0,3,2,241,33,217,117,1,217,173,190,239,70,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,236,34,172,97,1,171,166,153,128,136,2,0,4,2,3,2,3,0,4,2,3,130,0,201,27,152,89,2,3,0,7,2,3,2,3,0,4,2,3,130,0,210,36,138,50,2,3,0,4,2,3,2,3,0,4,2,3,130,0,132,37,228,37,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block74 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],151,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block70 (.cons rankNineBothNo11H2component_25Block69 (.cons rankNineBothNo11H2component_25Block73 (.nil))))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,228,28,196,89,2,3,0,4,2,3,2,3,0,4,2,3,130,0,190,33,235,78,2,3,0,4,2,3,130,0,220,36,211,66,2,3,0,7,2,3,130,0,173,16,233,23,2,3,0,4,2,3,130,0,163,37,246,48,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,130,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,130,0,0,0,0,0,0,4,2,3,0,0,130,0,163,251,1,166,161,5,2,3,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,130,0,0,0,0,0,130,0,144,161,2,189,163,2,2,3]
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block75 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block74 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,219,10,193,32,234,255,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,226,55,252,252,1,214,175,183,1,0,0,0,137,0,3,2,147,29,137,56,164,141,3,0,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,206,56,218,130,2,219,226,191,1,0,0,0,137,0,3,2,204,29,214,46,144,182,1,0,0,4,2,3,0,0,0,4,2,3,0,0,130,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,153,57,223,134,2,235,231,197,1,0,0,0,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_25Block76 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_25Block75 (.nil))
      8 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,188,59,169,227,1,180,231,98,0,0,0,0,6,2,3,0,6,2,3,2,3,0,0,0,0,137,0,3,2,200,60,132,204,1,187,159,60,0,0,0]
      (by decide) ⟨52, rfl⟩ (by decide +kernel)
end

theorem part3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨103,1,false⟩],105,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_25Block76

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],423,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,137,0,3,2,144,19,159,43,202,235,3,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,137,0,3,2,187,19,238,45,144,205,4,0,2,3,0,4,2,3,2,3,137,0,3,2,210,19,172,47,211,141,5,0]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨397,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨373,1,true⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],375,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block1 (.cons rankNineBothNo11H2component_24Block0 (.nil)))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,144,20,192,50,163,139,6,0,2,3,137,0,3,2,183,20,254,52,178,137,7,0,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨367,1,true⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨337,1,true⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],339,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block3 (.cons rankNineBothNo11H2component_24Block2 (.cons rankNineBothNo11H2component_24Block4 (.nil))))
      18 [0,0,0,0,137,0,3,2,199,20,179,40,193,155,1,238,192,68,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,255,20,245,55,142,149,8,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,143,21,141,56,236,139,8,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨331,1,true⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨331,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block7 (.nil))
      32 [0,0,0,0,0,0,0,0,137,0,3,2,133,41,215,159,1,216,135,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨313,1,true⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,237,21,220,47,194,235,3,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block9 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,231,41,154,164,1,190,161,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block10 (.cons rankNineBothNo11H2component_24Block8 (.cons rankNineBothNo11H2component_24Block6 (.cons rankNineBothNo11H2component_24Block5 (.nil)))))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,40,160,158,1,152,225,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,42,231,165,1,226,226,78,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨283,1,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,205,22,172,49,199,252,3,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨283,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block13 (.nil))
      40 [0,0,0,0,137,0,3,2,158,43,216,172,1,235,185,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block12 (.cons rankNineBothNo11H2component_24Block11 (.nil)))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,243,41,222,164,1,138,225,77,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,243,21,172,57,229,236,7,0,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,183,6,197,10,221,45,0]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨281,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,171,43,167,173,1,216,135,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,212,22,158,58,248,211,7,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨277,1,true⟩],463,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,226,22,209,49,147,255,3,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨231, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨277,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block17 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block15 (.cons rankNineBothNo11H2component_24Block14 (.cons rankNineBothNo11H2component_24Block16 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨271,1,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,247,22,130,50,179,133,4,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨271,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block20 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block21 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,239,43,188,176,1,150,158,89,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨263,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,137,0,3,2,167,44,145,179,1,207,249,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,148,23,223,58,252,185,7,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block22 (.cons rankNineBothNo11H2component_24Block19 (.cons rankNineBothNo11H2component_24Block18 (.nil))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,198,43,198,174,1,225,166,87,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,232,6,156,12,129,69,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨257,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,171,23,133,59,193,163,7,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block25 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,211,44,155,181,1,178,140,94,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨241,1,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,236,23,133,52,143,155,4,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨241,1,false⟩],361,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block27 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨180, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨241,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block28 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,207,45,145,187,1,131,172,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨233,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,143,24,254,59,216,147,7,0,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨233,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block30 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,145,46,169,190,1,130,229,103,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block26 (.cons rankNineBothNo11H2component_24Block24 (.cons rankNineBothNo11H2component_24Block23 (.cons rankNineBothNo11H2component_24Block29 (.nil)))))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,145,7,185,13,131,88,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,175,7,202,14,190,108,0]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨227,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,170,24,196,60,183,153,7,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨227,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block33 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,196,46,233,192,1,149,196,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨223,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨223,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block35 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,232,46,197,194,1,225,184,108,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block32 (.cons rankNineBothNo11H2component_24Block31 (.cons rankNineBothNo11H2component_24Block34 (.nil))))
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,202,7,189,15,174,128,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨197,1,false⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,192,25,223,61,237,226,6,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨197,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block38 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,48,253,206,1,222,224,122,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨146, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block39 (.nil))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨193,1,false⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,215,25,129,56,233,188,4,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨193,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block41 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨193,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block42 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,143,49,142,209,1,178,166,125,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨193,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block43 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨191,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,226,25,247,61,128,211,6,0,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨211, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨191,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block45 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,165,49,154,210,1,170,206,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨191,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block46 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block40 (.cons rankNineBothNo11H2component_24Block37 (.cons rankNineBothNo11H2component_24Block36 (.cons rankNineBothNo11H2component_24Block44 (.nil)))))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,129,8,150,17,170,166,1,0,0,6,2,3,137,0,3,2,170,8,220,18,150,201,1,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨181,1,false⟩],443,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨181,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block49 (.nil))
      36 [0,0,0,0,0,0,0,0,137,0,3,2,151,50,247,215,1,219,205,133,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,130,0,186,61,128,215,1,2,3,130,0,219,65,189,202,1,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨181,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block50 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨173,1,false⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,209,26,143,63,245,191,6,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨173,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block52 (.nil))
      42 [0,0,0,0,0,0,0,0,137,0,3,2,249,50,239,220,1,197,228,139,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,198,61,252,204,1,2,3,130,0,131,69,223,184,1,2,3,130,0,193,80,209,152,1,2,3,130,0,149,81,172,118,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨173,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block53 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block48 (.cons rankNineBothNo11H2component_24Block47 (.cons rankNineBothNo11H2component_24Block51 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,211,31,222,92,2,3,0,4,2,3,130,0,218,38,178,74,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,173,39,231,40,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨163,1,false⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,149,27,181,59,194,232,4,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨163,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block56 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,0,0,2,3,130,0,190,61,139,188,1,2,3,130,0,242,66,221,174,1,2,3]
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨163,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block57 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,252,51,198,227,1,159,174,148,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,253,76,160,153,1,2,3,130,0,148,77,234,145,1,2,3,130,0,137,78,181,106,2,3,130,0,161,78,243,97,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block55 (.cons rankNineBothNo11H2component_24Block54 (.nil)))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,130,0,241,28,193,98,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,174,9,186,20,175,208,1,0,130,0,244,15,221,54,2,3,2,3,2,3,2,3,2,3,130,0,216,21,136,39,2,3,2,3,2,3,130,0,0,0,0,0]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],599,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,193,27,134,60,155,237,4,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨299, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block60 (.nil))
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,130,0,200,69,146,157,1,2,3,2,3,2,3,130,0,237,75,137,87,2,3,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0]
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨157,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block61 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,207,52,237,231,1,254,131,154,1,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,130,0,205,28,222,95,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],607,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,239,27,222,60,233,239,4,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨303, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_24Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩,⟨151,1,false⟩],311,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block63 (.nil))
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,167,53,181,236,1,179,147,160,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,130,0,173,53,133,179,1,2,3,130,0,241,56,190,170,1,2,3,2,3,2,3,2,3,130,0,148,71,148,128,1,2,3,130,0,199,71,160,116,2,3,130,0,227,72,179,77,2,3,2,3,2,3,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block59 (.cons rankNineBothNo11H2component_24Block58 (.cons rankNineBothNo11H2component_24Block62 (.nil))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,247,29,158,93,2,3,0,7,2,3,2,3,0,4,2,3,130,0,145,38,221,70,2,3,0,7,2,3,2,3,0,4,2,3,130,0,209,38,233,50,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,154,38,253,53,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0,130,0,169,169,2,198,191,4,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],141,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block65 (.cons rankNineBothNo11H2component_24Block64 (.nil)))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,130,0,200,31,162,85,2,3,0,7,2,3,2,3,0,4,2,3,130,0,165,37,135,68,2,3,0,4,2,3,130,0,221,37,191,53,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,130,0,169,165,2,128,209,4,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3]
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block66 (.nil))
      30 [0,0,0,0,0,0,0,6,2,3,0,6,2,3,137,0,3,2,202,10,242,31,171,222,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,136,55,153,248,1,157,194,176,1,0,0,0,137,0,3,2,228,28,164,64,243,199,5,0,0,4,2,3,130,0,225,28,248,82,2,3,0,4,2,3,130,0,245,31,252,75,2,3,0,7,2,3,2,3,0,4,2,3,130,0,241,35,146,52,2,3,0,4,2,3,2,3,0,4,2,3,130,0,158,36,211,42,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,7,2,3,2,3,130,0,214,130,2,155,244,4,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],111,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block67 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,242,55,233,253,1,138,205,184,1,0,0,0,137,0,3,2,156,29,255,56,209,163,3,0,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,189,56,229,129,2,166,181,190,1,0,0,0,137,0,3,2,195,29,224,50,251,128,2,0,0,4,2,3,0,0,0,4,2,3,0,0,0,7,2,3,2,3,0,4,2,3,0,0,130,0,248,208,1,164,197,5,2,3,130,0,135,146,2,177,189,2,2,3,0,0,0,0,137,0,3,2,220,58,156,245,1,231,239,138,1,0,0,0]
      (by decide) ⟨55, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_24Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_24Block68 (.nil))
      4 [0,0,0,6,2,3,0,6,2,3,2,3]
      (by decide) ⟨54, rfl⟩ (by decide +kernel)
end

theorem part4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨107,1,false⟩],109,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_24Block69

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],399,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,137,0,3,2,142,19,208,44,236,173,4,0,2,3,0,4,2,3,2,3,137,0,3,2,165,19,137,46,248,234,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,137,0,3,2,225,19,146,49,243,225,5,0]
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨373,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨367,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],351,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block2 (.cons rankNineBothNo11H2component_23Block1 (.cons rankNineBothNo11H2component_23Block0 (.nil))))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,137,0,3,2,136,20,200,51,168,217,6,0,2,3,2,3,0,0,0,0,0,0,0,0,137,0,3,2,207,20,237,54,147,248,7,0,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨337,1,false⟩],379,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨189, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨331,1,false⟩],383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],333,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block3 (.cons rankNineBothNo11H2component_23Block4 (.nil)))
      16 [0,0,0,0,0,0,0,0,137,0,3,2,164,20,213,39,169,151,1,161,239,64,0,0,0,0,0,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,20,169,55,220,137,8,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,137,0,3,2,135,40,255,153,1,189,249,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨313,1,false⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block7 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,135,41,229,159,1,176,148,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨311,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,146,41,166,160,1,205,208,73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,193,21,174,56,147,226,7,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨307,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,169,41,171,161,1,179,203,74,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨283,1,true⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨283,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block11 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,187,42,133,168,1,137,245,80,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨281,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,199,42,210,168,1,228,190,81,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,159,22,135,57,171,181,7,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block10 (.cons rankNineBothNo11H2component_23Block9 (.cons rankNineBothNo11H2component_23Block8 (.cons rankNineBothNo11H2component_23Block6 (.cons rankNineBothNo11H2component_23Block5 (.cons rankNineBothNo11H2component_23Block12 (.nil)))))))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,166,40,177,155,1,146,151,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,6,2,3,137,0,3,2,168,6,160,10,167,43,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨277,1,false⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨217, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨277,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block15 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,225,42,237,169,1,180,213,82,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨271,1,false⟩],441,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨271,1,false⟩],317,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block17 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,138,43,220,171,1,216,191,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],271,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block14 (.cons rankNineBothNo11H2component_23Block13 (.cons rankNineBothNo11H2component_23Block16 (.cons rankNineBothNo11H2component_23Block18 (.nil)))))
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨263,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,137,0,3,2,193,43,168,174,1,215,136,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,223,22,245,57,210,171,7,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨257,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,137,0,3,2,236,43,171,176,1,239,140,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,245,22,233,57,180,156,7,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block21 (.nil))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨241,1,false⟩],467,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,181,23,206,51,245,166,4,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨233, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨241,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block23 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block24 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,44,140,182,1,133,130,95,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨233,1,false⟩],367,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,215,23,236,58,161,248,6,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨183, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨233,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block26 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,166,45,153,185,1,207,163,98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block25 (.cons rankNineBothNo11H2component_23Block22 (.cons rankNineBothNo11H2component_23Block19 (.cons rankNineBothNo11H2component_23Block20 (.cons rankNineBothNo11H2component_23Block27 (.nil))))))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,216,6,242,11,172,65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,128,7,139,13,173,83,0,0,6,2,3,137,0,3,2,158,7,152,14,221,102,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨227,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,241,23,145,59,254,249,6,0,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨227,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block29 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,217,45,208,187,1,143,240,100,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨223,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨223,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block31 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,252,45,167,189,1,221,215,102,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],201,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block28 (.cons rankNineBothNo11H2component_23Block30 (.cons rankNineBothNo11H2component_23Block32 (.nil))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,185,7,136,15,198,121,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,137,0,3,2,238,7,219,16,192,157,1,0]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨197,1,false⟩],401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,133,25,209,60,234,204,6,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨197,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block34 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,244,47,180,201,1,183,158,116,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨193,1,false⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,155,25,220,55,207,206,4,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨193,1,false⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block36 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨193,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block37 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,158,48,190,203,1,229,210,118,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block33 (.cons rankNineBothNo11H2component_23Block35 (.nil)))
      30 [0,0,0,0,0,0,0,6,2,3,137,0,3,2,150,8,155,18,191,190,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨191,1,false⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,167,25,130,61,206,206,6,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨191,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block40 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,180,48,198,204,1,232,241,119,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨191,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block41 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨181,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨181,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block43 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,164,49,144,210,1,211,193,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨181,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block44 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block39 (.cons rankNineBothNo11H2component_23Block38 (.cons rankNineBothNo11H2component_23Block42 (.nil))))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨173,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,147,26,234,61,154,174,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨222, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨173,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block47 (.nil))
      36 [0,0,0,0,0,0,137,0,3,2,131,50,247,214,1,191,174,132,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨173,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block48 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block46 (.cons rankNineBothNo11H2component_23Block45 (.nil)))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,0,6,2,3,0,4,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block50 (.cons rankNineBothNo11H2component_23Block49 (.nil)))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,155,35,215,86,2,3,0,4,2,3,130,0,202,39,246,67,2,3,0,4,2,3,130,0,228,39,221,57,2,3,0,4,2,3,0,0,0,7,2,3,130,0,0,0,0,0]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,214,26,240,58,247,241,4,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3]
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block52 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block53 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,132,51,182,221,1,244,189,140,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,172,71,223,189,1,2,3,130,0,251,82,178,151,1,2,3,130,0,184,83,153,124,2,3,130,0,215,83,133,110,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨163,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block54 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],571,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,129,27,212,59,203,249,4,0,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨285, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block56 (.nil))
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block57 (.nil))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,214,51,206,225,1,143,237,145,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,130,0,130,62,249,203,1,2,3,130,0,131,78,139,166,1,2,3,130,0,148,81,255,134,1,2,3,130,0,203,81,245,112,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨157,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block58 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,219,29,197,98,2,3,0,4,2,3,130,0,248,34,193,85,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,130,0,139,176,2,243,193,4,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,174,27,180,60,185,130,5,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block60 (.nil))
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,0,0,0,7,2,3,2,3,130,0,226,59,226,197,1,2,3,130,0,238,64,152,184,1,2,3,130,0,207,74,147,162,1,2,3,130,0,129,78,208,154,1,2,3]
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨151,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block61 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,172,52,134,230,1,248,210,151,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,130,0,247,78,207,114,2,3,130,0,143,79,131,106,2,3,130,0,0,0,0,0,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],153,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block59 (.cons rankNineBothNo11H2component_23Block51 (.cons rankNineBothNo11H2component_23Block55 (.nil))))
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,152,9,178,20,251,220,1,0,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,130,0,216,22,179,29,2,3,130,0,231,22,146,26,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0,0,4,2,3,0,0]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_23Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,162,28,157,64,220,232,5,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,0,2,3,2,3,2,3,130,0,237,53,243,166,1,2,3,2,3,130,0,250,59,189,152,1,2,3,2,3,2,3,130,0,214,68,155,129,1,2,3,130,0,129,69,220,120,2,3,130,0,173,69,234,111,2,3,2,3,2,3,2,3,130,0,228,70,145,72,2,3,130,0,0,0,0,0,2,3,2,3,2,3]
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨137,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block64 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,137,54,194,241,1,196,146,167,1,0,0,0,0,0,0,0,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,153,33,145,81,2,3,0,4,2,3,2,3,0,4,2,3,130,0,143,37,193,69,2,3,0,4,2,3,130,0,196,37,218,56,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩,⟨131,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,241,54,255,246,1,184,230,174,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,216,28,237,64,196,228,5,0,2,3,2,3,130,0,0,0,0,0,2,3,2,3,130,0,0,0,0,0,130,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,230,32,175,77,2,3,0,4,2,3,2,3,0,4,2,3,130,0,135,36,243,68,2,3,0,7,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,4,2,3,0,0,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block63 (.cons rankNineBothNo11H2component_23Block62 (.cons rankNineBothNo11H2component_23Block65 (.nil))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,130,0,194,29,231,96,2,3,0,7,2,3,2,3,0,4,2,3,130,0,199,38,187,73,2,3,0,7,2,3,2,3,0,4,2,3,130,0,135,39,179,53,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,130,0,0,0,0,0,0,6,2,3,0,6,2,3,0,4,2,3,2,3,0,6,2,3,0,6,2,3,137,0,3,2,177,10,132,31,199,176,6,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,130,0,251,241,1,222,205,5,2,3]
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_23Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_23Block67 (.cons rankNineBothNo11H2component_23Block66 (.nil)))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,0,0,4,2,3,0,0,130,0,179,162,2,251,166,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,186,55,237,250,1,146,167,180,1,0,0,0,137,0,3,2,255,28,250,62,200,252,4,0,0,4,2,3,130,0,209,33,215,72,2,3,0,4,2,3,130,0,162,35,176,65,2,3,0,7,2,3,2,3,0,4,2,3,130,0,162,36,129,40,2,3,0,4,2,3,2,3,0,4,2,3,130,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,0,4,2,3,0,0,130,0,241,235,1,133,176,5,2,3]
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

theorem part5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨113,1,false⟩],115,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_23Block68

end OddWeirdSubproblems
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block0 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨257,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,129,0,3,1,0,4,2,3,2,3,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,139,5,241,7,221,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block1 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨241,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,129,0,3,1,0,7,2,3,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,137,0,3,2,216,17,220,136,1,2,131,249,194,229,3,213,214,192,9,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,137,0,3,2,241,17,223,139,1,2,209,132,227,171,2,183,218,180,184,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,137,18,239,148,1,2,159,148,150,47,217,141,155,202,2,0,6,2,3,137,0,3,2,153,5,146,8,209,30,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block2 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨241,1,false⟩],253,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block1 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block3 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],241,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block0 (.cons rankNineBothNo11H2component_22Block2 (.nil)))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,0,0,0,0,0,0,129,0,8,1,0,4,2,3,2,3,0,0,0,0,0,0,129,0,3,1,0,4,2,3,137,0,3,2,215,16,202,121,1,235,184,237,192,72,0,4,2,3,2,3,0,5,2,3,137,0,3,2,132,4,255,4,204,7,163,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,129,0,3,1,0,4,2,3,2,3,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,134,5,229,7,137,28,0,0,5,2,3,137,0,3,2,150,4,169,5,202,8,130,35,0,0,0,0,0,0,6,2,3,137,0,3,2,184,5,251,8,138,39,0]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block4 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨233,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,160,5,164,8,216,31,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block5 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨233,1,false⟩],257,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block4 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨227,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,7,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block7 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨227,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block6 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,166,5,177,8,195,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block8 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨227,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block9 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨227,1,false⟩,⟨233,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block10 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],229,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block3 (.cons rankNineBothNo11H2component_22Block5 (.nil)))
      31 [0,0,0,0,0,0,0,0,0,0,0,5,2,3,137,0,3,2,163,4,207,5,194,9,149,45,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,192,5,142,9,182,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,215,5,241,9,233,49,0,0,5,2,3,137,0,3,2,175,4,236,5,173,10,254,56,0]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block11 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨223,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,178,18,224,147,1,1,219,166,251,23,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block12 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨223,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block11 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,203,18,131,151,1,1,153,218,186,48,0,4,2,3,2,3,0,4,2,3,137,0,3,2,229,18,241,160,1,1,215,165,187,63,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block13 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨223,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,7,2,3,0,4,2,3,137,0,3,2,223,18,246,141,1,1,197,232,133,33,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,219,19,233,169,1,1,231,137,156,9,0,4,2,3,2,3,0,4,2,3,137,0,3,2,246,19,245,180,1,1,169,248,193,56,0,4,2,3,137,0,3,2,146,20,203,187,1,1,211,217,220,17,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block14 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨223,1,false⟩,⟨233,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block15 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨223,1,false⟩,⟨227,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block16 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],225,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block10 (.cons rankNineBothNo11H2component_22Block9 (.cons rankNineBothNo11H2component_22Block8 (.cons rankNineBothNo11H2component_22Block7 (.nil)))))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,198,5,157,9,191,41,0,0,6,2,3,137,0,3,2,222,5,129,10,145,51,0,0,6,2,3,137,0,3,2,243,5,208,10,192,60,0]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block17 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,129,0,3,1,0,4,2,3,2,3,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,160,5,226,7,235,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block18 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩],269,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block17 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,199,5,128,9,189,37,0]
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block19 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block20 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block21 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩,⟨233,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block22 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block20 (.cons rankNineBothNo11H2component_22Block19 (.cons rankNineBothNo11H2component_22Block18 (.cons rankNineBothNo11H2component_22Block21 (.nil)))))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,233,5,244,9,232,47,0,0,6,2,3,137,0,3,2,129,6,223,10,246,58,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block23 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩,⟨227,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block24 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨197,1,false⟩,⟨223,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block25 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],199,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block16 (.cons rankNineBothNo11H2component_22Block15 (.cons rankNineBothNo11H2component_22Block14 (.cons rankNineBothNo11H2component_22Block13 (.cons rankNineBothNo11H2component_22Block12 (.nil))))))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,5,2,3,137,0,3,2,198,4,162,6,229,11,219,77,0,0,5,2,3,137,0,3,2,216,4,210,6,251,12,234,94,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block26 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,0,129,0,2,2,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,164,5,236,7,173,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,4,2,3,137,0,3,2,204,18,210,139,1,2,231,129,158,159,3,177,234,171,221,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,227,18,143,145,1,1,243,141,186,42,0,7,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block27 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block26 (.nil))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,137,0,3,2,163,18,244,126,1,245,130,220,238,27,0,7,2,3,0,4,2,3,137,0,3,2,230,18,214,142,1,2,217,197,253,198,3,143,167,248,180,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,253,18,162,148,1,1,253,217,221,53,0,7,2,3,2,3,0,4,2,3,137,0,3,2,226,19,220,170,1,2,243,163,210,250,2,197,187,178,130,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block28 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block29 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block30 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨241,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,181,19,145,139,1,1,147,161,197,146,226,6,0,4,2,3,137,0,3,2,204,19,238,145,1,2,143,164,241,207,2,201,246,149,47,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,147,20,254,163,1,1,219,220,169,173,183,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,172,20,181,170,1,1,177,193,161,13,0,7,2,3,2,3,0,4,2,3,137,0,3,2,152,21,156,196,1,2,223,218,204,123,217,162,234,76,0,4,2,3,2,3,0,4,2,3,137,0,3,2,182,21,132,209,1,2,145,217,219,191,1,135,219,185,184,1,0,4,2,3,137,0,3,2,212,21,223,216,1,2,203,173,199,42,141,191,243,169,2,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block31 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨233,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨125, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block32 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨227,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block33 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block30 (.cons rankNineBothNo11H2component_22Block29 (.cons rankNineBothNo11H2component_22Block28 (.cons rankNineBothNo11H2component_22Block27 (.cons rankNineBothNo11H2component_22Block31 (.nil))))))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,137,0,3,2,189,18,219,129,1,1,151,167,243,248,242,11,0,7,2,3,2,3,0,4,2,3,137,0,3,2,128,19,234,145,1,2,243,161,172,77,165,154,201,51,0,4,2,3,2,3,0,4,2,3,137,0,3,2,152,19,198,151,1,1,207,167,166,51,0,7,2,3,2,3,0,4,2,3,137,0,3,2,254,19,192,174,1,2,129,193,199,204,2,135,237,213,112,0,4,2,3,2,3,0,4,2,3,137,0,3,2,153,20,242,185,1,2,239,139,213,204,1,137,196,203,131,1,0,6,2,3,137,0,3,2,204,5,140,9,161,38,0,0,6,2,3,137,0,3,2,238,5,129,10,231,48,0,0,6,2,3,137,0,3,2,135,6,238,10,146,60,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,157,6,195,11,149,71,0]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block34 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨223,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,152,20,175,150,1,1,189,153,129,59,0,4,2,3,137,0,3,2,175,20,209,157,1,1,199,226,238,17,0,7,2,3,2,3,0,4,2,3,137,0,3,2,249,20,156,177,1,1,181,168,162,50,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,132,22,136,212,1,1,183,200,224,29,0,4,2,3,2,3,0,4,2,3,137,0,3,2,162,22,244,225,1,1,217,139,187,20,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block35 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩,⟨197,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block36 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block33 (.cons rankNineBothNo11H2component_22Block32 (.cons rankNineBothNo11H2component_22Block34 (.nil))))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,240,23,216,162,2,1,157,177,228,11,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,202,6,228,12,155,92,0,0,6,2,3,137,0,3,2,235,6,248,13,196,111,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block37 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨193,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block36 (.cons rankNineBothNo11H2component_22Block35 (.nil)))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block38 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,0,0,0,129,0,3,1,0,7,2,3,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,167,5,241,7,207,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block39 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩],273,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block38 (.nil))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block40 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block41 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block42 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨241,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block43 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨233,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block44 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block41 (.cons rankNineBothNo11H2component_22Block40 (.cons rankNineBothNo11H2component_22Block39 (.cons rankNineBothNo11H2component_22Block42 (.nil)))))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,206,5,146,9,212,38,0,0,6,2,3,137,0,3,2,240,5,136,10,168,49,0,0,0,0,6,2,3,137,0,3,2,137,6,245,10,227,60,0]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block45 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨227,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block46 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨223,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block47 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block44 (.cons rankNineBothNo11H2component_22Block43 (.cons rankNineBothNo11H2component_22Block45 (.nil))))
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,160,6,203,11,244,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block48 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨197,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block49 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block48 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block50 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨193,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block51 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨191,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block50 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block52 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],193,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block37 (.cons rankNineBothNo11H2component_22Block25 (.cons rankNineBothNo11H2component_22Block22 (.cons rankNineBothNo11H2component_22Block23 (.cons rankNineBothNo11H2component_22Block24 (.nil))))))
      22 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,2,3,137,0,3,2,152,6,180,11,220,69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,196,6,212,12,171,90,0,0,6,2,3,137,0,3,2,229,6,230,13,162,109,0]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block53 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,6,2,3,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,4,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block54 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block55 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,180,19,144,152,1,1,227,192,246,21,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,180,20,133,182,1,1,209,219,187,50,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block56 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,207,19,191,155,1,1,241,157,179,15,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,209,20,137,186,1,1,139,170,178,26,0,4,2,3,2,3,0,4,2,3,137,0,3,2,238,20,156,198,1,1,197,238,181,11]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block57 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block58 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨257,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block59 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨241,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,135,20,174,148,1,1,183,237,241,4,0,4,2,3,137,0,3,2,158,20,196,155,1,1,229,176,171,5,0,7,2,3,2,3,0,4,2,3,137,0,3,2,231,20,237,174,1,1,255,208,250,37,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,241,21,157,209,1,1,181,139,142,50,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,174,22,143,231,1,1,185,211,189,26,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block60 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨233,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block61 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block58 (.cons rankNineBothNo11H2component_22Block57 (.cons rankNineBothNo11H2component_22Block56 (.cons rankNineBothNo11H2component_22Block55 (.cons rankNineBothNo11H2component_22Block54 (.cons rankNineBothNo11H2component_22Block53 (.cons rankNineBothNo11H2component_22Block59 (.nil))))))))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,154,19,243,148,1,1,173,214,198,46,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block62 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨227,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block63 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨223,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨138, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block64 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩],225,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block61 (.cons rankNineBothNo11H2component_22Block60 (.cons rankNineBothNo11H2component_22Block62 (.nil))))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block65 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨197,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block66 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨197,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block65 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block67 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨193,1,false⟩],311,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,180,22,161,185,1,1,167,215,200,30,0,4,2,3,137,0,3,2,206,22,155,194,1,1,149,161,235,29,0,7,2,3,2,3,0,4,2,3,137,0,3,2,160,23,172,218,1,1,191,171,188,26,0,4,2,3,2,3]
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block68 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨193,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block67 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,186,24,162,133,2,1,197,183,187,41,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,254,24,204,160,2,1,233,215,168,16,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block69 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨191,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,5,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block70 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩,⟨191,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block69 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block71 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨181,1,false⟩],191,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block66 (.cons rankNineBothNo11H2component_22Block64 (.cons rankNineBothNo11H2component_22Block63 (.cons rankNineBothNo11H2component_22Block68 (.cons rankNineBothNo11H2component_22Block70 (.nil))))))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,2,3,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨95, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block72 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩],309,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 [0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block73 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block72 (.nil))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,189,5,165,8,164,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block74 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block75 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block76 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨263,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block77 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨257,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block78 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨241,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block79 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block76 (.cons rankNineBothNo11H2component_22Block75 (.cons rankNineBothNo11H2component_22Block74 (.cons rankNineBothNo11H2component_22Block73 (.cons rankNineBothNo11H2component_22Block77 (.nil))))))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,230,5,206,9,215,42,0,0,0,0,0,0,4,2,3,2,3,0,6,2,3,137,0,3,2,138,6,201,10,185,54,0]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block80 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨233,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block81 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨227,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block82 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block79 (.cons rankNineBothNo11H2component_22Block78 (.cons rankNineBothNo11H2component_22Block80 (.nil))))
      17 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,163,6,188,11,140,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,187,6,150,12,178,79,0]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block83 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨223,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block84 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block83 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block85 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨197,1,false⟩],317,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block86 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨197,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block85 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block87 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨193,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block88 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨193,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block87 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block89 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block84 (.cons rankNineBothNo11H2component_22Block82 (.cons rankNineBothNo11H2component_22Block81 (.cons rankNineBothNo11H2component_22Block86 (.nil)))))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,233,6,192,13,240,102,0,0,6,2,3,137,0,3,2,140,7,220,14,182,124,0,0,0,0,0,0,0,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block90 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨191,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block91 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨191,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block90 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block92 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨181,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block93 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨181,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block92 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block94 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨173,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block93 (.nil))
      19 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block95 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],175,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block52 (.cons rankNineBothNo11H2component_22Block51 (.cons rankNineBothNo11H2component_22Block49 (.cons rankNineBothNo11H2component_22Block47 (.cons rankNineBothNo11H2component_22Block46 (.cons rankNineBothNo11H2component_22Block71 (.nil)))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,205,6,237,12,151,93,0,0,6,2,3,137,0,3,2,238,6,129,14,217,112,0,0,0,0,5,2,3,0,4,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block96 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨167,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,5,2,3,0,5,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,143,5,148,7,251,13,189,99,0,137,0,3,2,156,7,154,14,149,107,0,2,3,137,0,3,2,164,7,217,14,223,118,0,0,4,2,3,2,3,2,3,2,3,137,0,3,2,209,7,246,16,239,173,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,216,7,134,15,159,110,0,2,3,137,0,3,2,197,15,152,123,2,241,202,229,247,36,151,140,199,198,130,2,2,3,2,3,2,3,2,3,137,0,3,2,148,16,154,147,1,1,129,189,185,142,19,2,3,2,3,2,3,137,0,3,2,219,7,186,17,133,198,1,0,0,4,2,3,2,3,2,3,137,0,3,2,252,7,134,19,204,128,2,0]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block97 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,2,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,137,0,3,2,132,18,249,119,1,163,202,240,208,91,0,6,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,137,0,3,2,197,18,236,126,1,169,208,193,213,167,5,0,4,2,3,137,0,3,2,219,18,253,132,1,1,235,208,194,169,254,5,0,7,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block98 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block97 (.nil))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,182,19,182,152,1,1,131,196,202,59,0,4,2,3,2,3,0,6,2,3,137,0,3,2,203,5,197,8,130,30,0]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block99 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block100 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,219,19,170,143,1,1,189,192,219,252,172,3,0,4,2,3,137,0,3,2,241,19,161,150,1,2,193,241,155,228,1,135,128,133,255,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,186,20,247,168,1,2,163,185,158,113,213,158,183,241,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,211,20,199,175,1,1,255,228,225,33,0,7,2,3,2,3,0,4,2,3,137,0,3,2,193,21,146,202,1,2,209,228,155,244,1,183,170,170,178,1,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block101 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,246,19,193,146,1,2,153,227,188,196,2,175,192,201,42,0,4,2,3,137,0,3,2,141,20,203,153,1,2,155,229,193,33,189,196,204,234,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,214,20,213,172,1,2,177,175,183,47,215,203,131,204,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,240,20,184,179,1,1,165,171,228,34,0,7,2,3,2,3,0,4,2,3,137,0,3,2,223,21,207,206,1,2,203,141,226,29,141,223,174,208,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,253,21,141,220,1,2,133,226,156,10,163,174,201,71]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block102 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨263,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block103 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨257,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block104 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block101 (.cons rankNineBothNo11H2component_22Block100 (.cons rankNineBothNo11H2component_22Block99 (.cons rankNineBothNo11H2component_22Block98 (.cons rankNineBothNo11H2component_22Block102 (.nil))))))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,192,19,165,140,1,1,147,207,207,136,234,7,0,4,2,3,137,0,3,2,214,19,138,147,1,2,143,163,245,162,1,233,207,141,226,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,158,20,172,165,1,2,205,138,202,196,2,219,129,155,110,0,4,2,3,2,3,0,4,2,3,137,0,3,2,183,20,234,171,1,1,177,178,177,40,0,7,2,3,2,3,0,6,2,3,137,0,3,2,245,5,243,9,166,45,0,0,0,0,0,0,7,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block105 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨241,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,145,21,223,164,1,2,135,212,179,64,209,198,158,54,0,4,2,3,137,0,3,2,169,21,218,172,1,2,165,142,242,139,1,131,247,146,200,1,0,7,2,3,2,3,0,4,2,3,137,0,3,2,246,21,149,194,1,2,239,146,184,106,201,242,155,8,0,4,2,3,2,3,0,4,2,3,137,0,3,2,146,22,227,201,1,1,219,162,179,13,0,7,2,3,2,3,0,4,2,3,137,0,3,2,135,23,171,232,1,2,181,240,179,62,179,150,206,103]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block106 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨233,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block107 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],235,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block104 (.cons rankNineBothNo11H2component_22Block103 (.cons rankNineBothNo11H2component_22Block105 (.nil))))
      18 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,153,6,242,10,228,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,167,23,193,247,1,2,251,210,167,83,189,215,253,128,2,0,4,2,3,137,0,3,2,200,23,210,128,2,2,249,149,131,137,2,207,195,184,131,2,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,180,6,232,11,155,71,0]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block108 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨227,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block109 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨227,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block108 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block110 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨223,1,false⟩],309,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,252,21,133,178,1,1,223,140,148,39,0,4,2,3,137,0,3,2,149,22,211,186,1,1,205,245,193,38,0,7,2,3,2,3,0,4,2,3,137,0,3,2,229,22,235,209,1,1,135,201,222,14,0,4,2,3,2,3]
      (by decide) ⟨154, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block111 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block110 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,252,23,139,251,1,1,157,146,223,4,0,4,2,3,2,3,0,4,2,3,137,0,3,2,157,24,190,139,2,1,147,161,253,39,0,4,2,3,137,0,3,2,191,24,173,149,2,1,129,252,166,9,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block112 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨197,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block113 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨197,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block112 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block114 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block111 (.cons rankNineBothNo11H2component_22Block109 (.cons rankNineBothNo11H2component_22Block107 (.cons rankNineBothNo11H2component_22Block106 (.nil)))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,203,6,197,12,161,84,0,0,6,2,3,137,0,3,2,251,6,245,13,152,109,0,0,6,2,3,137,0,3,2,158,7,149,15,135,132,1,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block115 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨193,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,189,8,167,24,1,139,155,135,142,212,1,0,4,2,3,137,0,3,2,198,8,141,25,1,137,152,221,178,146,4,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block116 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨193,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block115 (.nil))
      33 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,206,23,220,205,1,2,215,194,184,221,1,225,163,178,150,2,0,4,2,3,137,0,3,2,234,23,213,215,1,2,149,164,242,136,2,211,152,236,164,2,0,7,2,3,2,3,0,4,2,3,137,0,3,2,192,24,186,242,1,2,159,184,243,136,1,185,213,161,72,0,4,2,3,2,3,0,4,2,3,137,0,3,2,223,24,251,251,1,1,171,233,159,40,0,7,2,3,2,3,0,4,2,3,137,0,3,2,226,25,143,162,2,2,165,193,141,139,2,131,166,249,138,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,134,26,136,181,2,2,203,231,179,185,1,141,216,240,251,1,0,4,2,3,137,0,3,2,170,26,188,192,2,2,169,221,203,228,1,159,185,137,65,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block117 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨191,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block118 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨191,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block117 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block119 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block114 (.cons rankNineBothNo11H2component_22Block113 (.cons rankNineBothNo11H2component_22Block116 (.nil))))
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,2,3,137,0,3,2,199,10,232,56,1,183,248,245,131,72,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block120 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨181,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block121 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨181,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block120 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,206,43,250,174,1,163,218,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,177,24,173,219,1,1,221,143,128,5,0,4,2,3,137,0,3,2,205,24,251,229,1,1,167,216,215,6,0,7,2,3,2,3,0,4,2,3,137,0,3,2,166,25,195,130,2,1,181,200,215,22,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,242,26,199,201,2,1,249,159,143,29,0,4,2,3,137,0,3,2,152,27,219,213,2,1,195,151,165,14,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block122 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨181,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block121 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block123 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨173,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block124 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨173,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block123 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,163,44,250,178,1,180,225,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block125 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨173,1,false⟩],181,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block124 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨90, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block126 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,145,8,227,15,173,113,0,137,0,3,2,249,15,197,117,2,141,229,204,135,149,2,219,233,130,254,204,1,2,3,2,3,2,3,2,3,137,0,3,2,244,16,238,145,1,2,147,242,129,149,23,133,159,141,147,162,1,2,3,2,3,2,3,2,3,137,0,3,2,202,17,166,174,1,1,203,253,204,211,29,2,3,2,3,2,3,137,0,3,2,243,18,136,232,1,2,163,131,157,184,158,1,197,175,229,152,78,2,3,137,0,3,2,193,19,156,255,1,1,141,210,197,7,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block127 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨163,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block126 (.cons rankNineBothNo11H2component_22Block122 (.cons rankNineBothNo11H2component_22Block119 (.cons rankNineBothNo11H2component_22Block118 (.cons rankNineBothNo11H2component_22Block125 (.nil))))))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,7,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block128 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],313,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,202,18,194,48,223,213,6,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,175,18,196,124,1,189,237,155,194,171,6,0,6,2,3,2,3,0,6,2,3,137,0,3,2,181,5,130,8,237,24,0]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block129 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],285,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block128 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,163,19,196,50,219,250,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,212,5,217,8,149,31,0]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block130 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block131 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,138,20,232,148,1,2,133,248,152,65,243,185,185,17,0,4,2,3,137,0,3,2,162,20,128,156,1,2,191,247,231,209,2,153,187,136,209,1,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,133,21,161,182,1,1,193,137,203,28,0,7,2,3,2,3,0,4,2,3,137,0,3,2,245,21,239,209,1,2,239,162,195,50,137,244,214,225,2,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block132 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,167,20,141,152,1,2,167,217,158,129,2,145,205,244,82,0,4,2,3,137,0,3,2,190,20,186,159,1,2,165,140,221,195,1,131,164,209,104,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,163,21,166,186,1,1,155,133,249,19,0,7,2,3,2,3,0,4,2,3,137,0,3,2,148,22,193,214,1,2,245,213,154,167,2,179,211,165,134,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,178,22,194,228,1,2,187,136,229,148,1,157,229,141,207,2]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block133 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨263,1,false⟩],281,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨140, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block134 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block132 (.cons rankNineBothNo11H2component_22Block131 (.cons rankNineBothNo11H2component_22Block130 (.cons rankNineBothNo11H2component_22Block129 (.nil)))))
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,239,19,212,145,1,2,235,154,214,247,2,141,153,227,131,3,0,4,2,3,137,0,3,2,134,20,217,152,1,2,177,202,141,221,2,151,244,204,241,1,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,232,20,179,178,1,1,143,133,246,40,0,7,2,3,2,3,0,6,2,3,137,0,3,2,255,5,139,10,132,47,0]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block135 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨257,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block136 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨241,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,230,7,239,20,1,231,167,180,196,185,5,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,196,21,133,171,1,2,249,215,197,253,1,143,175,192,246,1,0,4,2,3,137,0,3,2,221,21,167,179,1,2,187,179,163,57,189,141,210,25,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,199,22,190,209,1,1,229,154,245,30]
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block137 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block134 (.cons rankNineBothNo11H2component_22Block133 (.cons rankNineBothNo11H2component_22Block135 (.nil))))
      15 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,163,6,141,11,255,59,0]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block138 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨233,1,false⟩],311,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block139 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨233,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block138 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block140 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨227,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block141 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨227,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block140 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block142 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨223,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,6,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,177,22,236,184,1,1,225,136,210,36,0,4,2,3,137,0,3,2,203,22,228,193,1,1,243,132,203,37,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block143 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨223,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block142 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,182,24,216,132,2,1,163,204,191,27,0,4,2,3,2,3,0,4,2,3,137,0,3,2,216,24,218,149,2,1,173,220,177,31,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block144 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨197,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block145 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨197,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block144 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block146 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block143 (.cons rankNineBothNo11H2component_22Block141 (.cons rankNineBothNo11H2component_22Block139 (.cons rankNineBothNo11H2component_22Block137 (.cons rankNineBothNo11H2component_22Block136 (.nil))))))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,137,0,3,2,191,23,155,241,1,2,235,144,236,119,173,246,235,196,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,224,23,251,128,2,2,181,184,197,129,2,131,173,196,231,1,0,4,2,3,137,0,3,2,129,24,185,138,2,2,199,153,157,210,1,241,206,219,241,1,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,190,6,133,12,248,73,0,0,6,2,3,137,0,3,2,214,6,227,12,190,87,0,0,6,2,3,137,0,3,2,134,7,150,14,174,113,0,0,6,2,3,137,0,3,2,170,7,186,15,141,137,1,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block147 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,176,8,180,22,1,221,227,129,157,174,8,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,210,8,158,25,1,229,195,217,135,182,1]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block148 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block147 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,157,43,209,172,1,207,178,85,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,219,8,136,26,1,183,216,177,200,168,5,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,136,24,202,213,1,2,217,145,226,171,2,143,233,205,132,2,0,4,2,3,137,0,3,2,163,24,243,223,1,2,235,180,254,133,1,205,151,172,35,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,154,25,203,133,2,1,149,152,155,21,0,7,2,3,2,3,0,4,2,3,137,0,3,2,161,26,154,173,2,2,251,131,183,36,221,155,129,255,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,197,26,240,192,2,2,245,199,225,246,1,147,147,231,215,1,0,4,2,3,137,0,3,2,234,26,219,204,2,2,151,179,198,8,161,230,236,59,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block149 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block148 (.nil))
      21 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,145,8,181,28,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block150 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨191,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block151 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨191,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block150 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,176,43,196,173,1,138,165,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block152 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block151 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block153 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨181,1,false⟩],383,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨191, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block154 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨181,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block153 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,149,44,162,178,1,167,135,91,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,236,24,222,227,1,1,131,139,165,22,0,4,2,3,137,0,3,2,137,25,224,238,1,1,249,177,141,26,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,180,27,147,214,2,1,215,194,219,12]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block155 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨181,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block154 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block156 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨173,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,184,23,153,55,243,200,5,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block157 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨173,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block156 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,235,44,171,182,1,163,162,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block158 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨173,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block157 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block159 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,158,8,250,15,152,115,0,137,0,3,2,137,16,216,117,2,201,194,154,164,144,2,239,232,183,146,198,1,137,0,3,2,160,16,132,122,2,179,153,204,134,120,165,220,215,239,4,2,3,2,3,2,3,2,3,137,0,3,2,157,17,184,151,1,2,189,249,190,172,43,163,148,212,211,55,2,3,2,3,2,3,2,3,137,0,3,2,245,17,251,180,1,1,245,239,177,215,25,2,3,2,3,2,3,137,0,3,2,160,19,247,240,1,2,197,192,228,220,25,227,195,191,137,180,1,2,3,137,0,3,2,241,19,253,136,2,1,203,130,205,13,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block160 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],439,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,135,55,138,149,5,2,249,242,139,240,1,239,225,166,224,2,137,0,3,2,172,55,206,167,5,2,187,136,244,135,1,157,228,252,74,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨219, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block161 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],317,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block160 (.nil))
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,45,237,187,1,178,142,101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,143,9,196,26,1,255,152,142,215,186,4,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,180,9,241,29,1,167,150,170,160,195,3,0,4,2,3,137,0,3,2,189,9,238,30,1,157,152,240,240,144,5,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,151,26,242,252,1,2,195,181,203,209,1,181,237,189,172,1,0,4,2,3,137,0,3,2,181,26,142,137,2,2,217,246,211,244,1,239,205,204,186,1,0,7,2,3,2,3]
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block162 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block161 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,183,27,222,181,2,1,167,252,167,22,0,7,2,3,2,3,0,4,2,3,137,0,3,2,201,28,210,228,2,2,233,242,187,159,1,159,158,188,28,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,172,10,212,22,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,246,10,158,22,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,0,0,2,3,130,0,216,11,128,17,2,3,0,7,2,3,137,0,3,2,210,14,237,113,2,207,205,171,198,179,2,201,200,207,136,93,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block163 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block159 (.cons rankNineBothNo11H2component_22Block152 (.cons rankNineBothNo11H2component_22Block149 (.cons rankNineBothNo11H2component_22Block146 (.cons rankNineBothNo11H2component_22Block145 (.cons rankNineBothNo11H2component_22Block155 (.cons rankNineBothNo11H2component_22Block158 (.nil))))))))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block164 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨157,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block163 (.cons rankNineBothNo11H2component_22Block162 (.nil)))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,204,34,209,246,2,1,197,242,128,181,162,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block165 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,137,0,3,2,220,18,175,48,245,175,6,0,2,3,137,0,3,2,234,18,189,49,213,247,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,222,18,189,129,1,1,159,146,252,154,227,6,0,6,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block166 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],311,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block165 (.nil))
      23 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,162,19,247,136,1,1,253,148,196,211,182,6,0,4,2,3,137,0,3,2,184,19,198,143,1,1,199,246,139,207,202,9,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,195,19,251,50,172,251,6,0,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block167 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨283,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,161,20,185,151,1,2,185,246,160,201,2,143,222,255,147,1,0,4,2,3,137,0,3,2,184,20,226,158,1,2,251,239,174,51,221,143,200,231,2,0,7,2,3,2,3,0,4,2,3,137,0,3,2,131,21,190,178,1,2,209,213,169,221,2,183,253,241,40,0,4,2,3,2,3,0,4,2,3,137,0,3,2,157,21,190,185,1,1,197,146,168,31,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block168 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,153,20,138,52,185,234,6,0,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block169 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨277,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,189,20,220,154,1,2,247,253,184,159,2,193,163,144,195,2,0,4,2,3,137,0,3,2,213,20,154,162,1,2,213,195,203,66,211,188,176,51,0,7,2,3,2,3,0,4,2,3,137,0,3,2,160,21,173,182,1,2,159,161,139,144,2,217,130,199,207,2,0,4,2,3,2,3,0,4,2,3,137,0,3,2,186,21,192,189,1,1,235,199,131,38,0,7,2,3,2,3,0,4,2,3,137,0,3,2,172,22,154,218,1,2,165,190,209,25,131,180,186,179,1]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block170 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨271,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,218,20,147,158,1,2,205,250,180,171,1,155,178,208,245,2,0,4,2,3,137,0,3,2,242,20,230,165,1,2,247,151,139,238,1,193,199,180,43,0,7,2,3,2,3,0,4,2,3,137,0,3,2,190,21,178,186,1,2,197,220,182,200,1,227,155,204,251,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,216,21,217,193,1,1,201,130,164,42,0,7,2,3,2,3,0,4,2,3,137,0,3,2,204,22,132,223,1,2,231,207,156,216,1,209,206,133,125]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block171 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨263,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,211,20,191,52,250,201,6,0,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block172 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],265,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block168 (.cons rankNineBothNo11H2component_22Block167 (.cons rankNineBothNo11H2component_22Block166 (.cons rankNineBothNo11H2component_22Block169 (.cons rankNineBothNo11H2component_22Block170 (.nil))))))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,208,19,173,146,1,1,245,178,233,45,0,7,2,3,2,3,0,4,2,3,137,0,3,2,151,20,196,164,1,1,255,143,164,10,0,4,2,3,2,3,0,6,2,3,137,0,3,2,222,5,239,8,180,32,0,0,0,0,0,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,235,22,204,237,1,2,169,180,153,35,159,238,177,246,1,0,6,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block173 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨257,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,231,20,188,52,134,197,6,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block174 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨241,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,2,1,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,241,7,129,21,1,183,202,135,154,226,7,0,4,2,3,137,0,3,2,249,7,217,21,1,141,214,204,188,252,5,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,250,21,235,177,1,2,243,254,166,68,229,161,200,110,0,4,2,3,137,0,3,2,147,22,183,186,1,2,137,172,161,219,2,191,186,200,136,2,0,7,2,3,2,3,0,4,2,3,137,0,3,2,228,22,204,209,1,2,251,232,179,31,221,222,234,219,1]
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block175 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block172 (.cons rankNineBothNo11H2component_22Block171 (.cons rankNineBothNo11H2component_22Block173 (.nil))))
      16 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,6,2,3,137,0,3,2,174,6,169,11,176,62,0]
      (by decide) ⟨121, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block176 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨233,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,192,21,203,53,229,178,6,0,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block177 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨233,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block176 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block178 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨227,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,216,21,247,53,216,174,6,0,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block179 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨227,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block178 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block180 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨223,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block181 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨223,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block180 (.nil))
      34 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,137,0,3,2,233,22,152,192,1,1,139,248,136,33,0,4,2,3,137,0,3,2,132,23,189,201,1,1,145,195,250,26,0,7,2,3,2,3,0,4,2,3,137,0,3,2,215,23,193,226,1,1,211,234,145,27,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,244,24,134,143,2,1,161,252,167,11,0,4,2,3,2,3,0,4,2,3,137,0,3,2,150,25,223,160,2,1,207,186,134,32,0,4,2,3,137,0,3,2,186,25,179,171,2,1,213,247,142,19,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block182 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨197,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,222,22,245,54,184,255,5,0,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block183 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨197,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block182 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,191,43,158,174,1,152,254,86,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨129, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block184 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block179 (.cons rankNineBothNo11H2component_22Block177 (.cons rankNineBothNo11H2component_22Block175 (.cons rankNineBothNo11H2component_22Block174 (.cons rankNineBothNo11H2component_22Block181 (.nil))))))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,137,0,3,2,128,23,232,217,1,1,183,191,145,21,0,7,2,3,2,3,0,4,2,3,137,0,3,2,250,23,230,250,1,2,153,224,212,54,175,158,229,73,0,4,2,3,2,3,0,4,2,3,137,0,3,2,155,24,150,139,2,2,151,149,160,166,2,161,143,236,245,1,0,4,2,3,137,0,3,2,190,24,132,149,2,2,173,220,211,5,187,134,202,39,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,201,6,163,12,240,76,0,0,6,2,3,137,0,3,2,225,6,132,13,251,90,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,6,2,3,137,0,3,2,146,7,186,14,238,117,0,0,6,2,3,137,0,3,2,182,7,225,15,199,142,1,0]
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block185 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨193,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,137,0,3,2,197,8,166,23,1,255,142,161,237,210,7,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block186 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨193,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block185 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,229,43,132,176,1,250,228,88,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,137,0,3,2,232,8,159,26,1,135,159,136,169,170,1,0,4,2,3,137,0,3,2,241,8,140,27,1,253,162,147,166,99,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,196,24,136,222,1,2,195,133,222,131,2,213,135,150,50,0,4,2,3,137,0,3,2,224,24,230,232,1,2,185,167,188,132,2,143,138,219,86,0,7,2,3,2,3,0,4,2,3,137,0,3,2,186,25,220,133,2,2,139,168,247,21,205,152,195,153,1,0,4,2,3,2,3,0,4,2,3,137,0,3,2,218,25,254,143,2,1,135,209,141,9,0,7,2,3,2,3,0,4,2,3,137,0,3,2,227,26,150,185,2,2,201,159,254,71,255,230,221,8,0,4,2,3,2,3,0,4,2,3,137,0,3,2,136,27,208,205,2,2,231,229,204,209,1,209,251,136,13,0,4,2,3,0,4,2,3,137,0,3,2,174,27,247,217,2,1,203,203,252,128,2]
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block187 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block186 (.nil))
      25 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,174,9,217,25,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3]
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block188 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨191,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,252,22,198,55,128,136,6,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block189 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨191,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block188 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,249,43,249,176,1,250,219,89,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block190 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨191,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block189 (.nil))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block191 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨181,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,6,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨192, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block192 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨181,1,false⟩],277,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block191 (.nil))
      35 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,223,44,227,181,1,183,214,94,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,171,25,229,236,1,1,225,154,192,15,0,4,2,3,137,0,3,2,200,25,158,248,1,1,243,158,180,12,0,7,2,3,2,3,0,4,2,3,137,0,3,2,165,26,137,151,2,1,185,215,144,16,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,210,27,248,205,2,1,163,170,196,29,0,4,2,3,2,3,0,4,2,3,0,4,2,3,2,3]
      (by decide) ⟨138, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block193 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨181,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block192 (.nil))
      28 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,137,0,3,2,149,14,205,106,1,197,205,211,153,23,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block194 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨173,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,223,23,164,56,157,229,5,0,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block195 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨173,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block194 (.nil))
      36 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,182,45,246,185,1,233,134,99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block196 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨173,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block195 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3]
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block197 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],169,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block190 (.cons rankNineBothNo11H2component_22Block187 (.cons rankNineBothNo11H2component_22Block184 (.cons rankNineBothNo11H2component_22Block183 (.cons rankNineBothNo11H2component_22Block193 (.cons rankNineBothNo11H2component_22Block196 (.nil)))))))
      29 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,4,2,3,0,6,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,6,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,4,2,3,0,6,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block198 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,188,54,195,231,4,2,183,197,255,139,1,129,136,253,74,137,0,3,2,222,54,213,241,4,2,173,180,233,134,2,187,174,186,47,137,0,3,2,129,55,148,254,4,1,237,243,210,47,2,3,2,3,2,3,137,0,3,2,146,56,173,175,5,2,243,189,169,91,165,188,166,213,1,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3]
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block199 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block198 (.nil))
      39 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,137,0,3,2,131,9,154,24,1,221,181,164,248,167,4,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,166,9,203,27,1,245,239,183,190,149,1,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,137,0,3,2,203,9,137,31,1,141,233,235,254,174,6,0,4,2,3,130,0,166,7,208,25,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨175, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankNineBothNo11H2component_22Block200 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block199 (.nil))
      31 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,170,46,198,191,1,212,144,105,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,217,26,248,134,2,2,161,167,190,59,231,245,167,167,1,0,4,2,3,137,0,3,2,248,26,211,147,2,2,179,228,144,52,229,160,159,120,0,7,2,3,2,3,0,4,2,3,137,0,3,2,218,27,242,181,2,2,249,175,145,37,207,174,197,28,0,4,2,3,2,3,0,4,2,3,137,0,3,2,252,27,133,194,2,1,141,242,208,26,0,7,2,3,2,3,0,4,2,3,0,4,2,3,137,0,3,2,145,29,232,242,2,1,181,136,208,192,2,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,143,11,242,19,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,159,11,128,19,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block201 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block200 (.nil))
      26 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,0,0,2,3,130,0,246,11,131,13,2,3,0,7,2,3,137,0,3,2,246,14,176,118,2,133,195,227,137,255,1,227,184,134,158,134,1,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,163,35,206,220,2,1,215,159,128,170,197,2,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3]
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block202 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩],165,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block197 (.nil))
      39 [0,0,0,0,0,6,2,3,0,6,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,172,8,162,16,226,119,0,137,0,3,2,177,16,174,122,2,131,167,162,200,34,149,145,240,249,241,1,137,0,3,2,201,16,240,126,2,209,242,215,201,131,2,183,166,135,193,209,1,2,3,2,3,2,3,2,3,137,0,3,2,201,17,186,157,1,2,239,150,189,134,149,1,137,195,229,239,89,2,3,2,3,2,3,2,3,137,0,3,2,162,18,147,188,1,1,231,181,220,95,2,3,2,3,2,3,137,0,3,2,209,19,193,250,1,2,251,202,138,40,193,203,212,119,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3]
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block203 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,129,0,3,1,2,3,137,0,3,2,152,54,254,196,4,1,201,164,245,52,2,3,137,0,3,2,218,54,202,213,4,2,155,183,229,229,1,189,244,175,134,2,2,3,2,3,137,0,3,2,192,55,134,255,4,2,137,159,238,193,2,255,186,167,73,0,4,2,3,2,3,137,0,3,2,134,56,198,150,5,1,211,231,219,45,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3]
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block204 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,3,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block203 (.nil))
      40 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,2,3,0,4,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,2,3,2,3,2,3,2,3,0,4,2,3,2,3,2,3,0,4,2,3,130,0,246,6,185,24,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,130,0,178,7,253,23,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3]
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block205 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block204 (.nil))
      32 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,137,0,3,2,245,46,150,195,1,247,146,109,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,130,0,128,8,187,23,2,3,0,4,2,3,130,0,152,8,252,22,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,154,27,254,144,2,2,159,204,155,29,217,149,193,204,1,0,4,2,3,137,0,3,2,185,27,151,158,2,2,141,251,186,22,219,221,156,157,1,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,137,0,3,2,192,28,173,206,2,1,179,255,147,24,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,2,3,130,0,155,11,216,17,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,0,0,2,3,130,0,170,11,236,16,2,3]
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block206 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩,⟨151,1,false⟩,⟨157,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block205 (.nil))
      30 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,4,2,3,0,0,0,0,2,3,130,0,186,11,238,15,2,3,0,7,2,3,2,3,0,4,2,3,2,3,0,4,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,149,32,135,137,3,1,249,154,244,172,184,1,0,7,2,3,137,0,3,2,155,15,243,122,2,187,215,142,173,81,189,231,141,165,251,1,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,249,35,250,196,2,1,233,199,185,255,133,3]
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankNineBothNo11H2component_22Block207 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],153,5⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block164 (.cons rankNineBothNo11H2component_22Block127 (.cons rankNineBothNo11H2component_22Block96 (.cons rankNineBothNo11H2component_22Block95 (.cons rankNineBothNo11H2component_22Block94 (.cons rankNineBothNo11H2component_22Block89 (.cons rankNineBothNo11H2component_22Block88 (.cons rankNineBothNo11H2component_22Block91 (.nil)))))))))
      24 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,5,2,3,2,3,0,7,2,3,2,3,0,7,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,4,2,3,0,5,2,3,2,3,0,6,2,3,2,3]
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankNineBothNo11H2component_22Block208 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankNineBothNo11H2component_22Block207 (.cons rankNineBothNo11H2component_22Block202 (.cons rankNineBothNo11H2component_22Block201 (.cons rankNineBothNo11H2component_22Block206 (.nil)))))
    20 [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,2,3,0,7,2,3,2,3,0,4,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,7,2,3,2,3,0,7,2,3,0,4,2,3,2,3,0,4,2,3,0,4,2,3,0,0,137,0,3,2,142,39,208,197,1,1,195,186,203,249,206,2,0,5,2,3,0,5,2,3,0,4,2,3,2,3,0,5,2,3,0,5,2,3,137,0,3,2,205,5,188,9,236,26,219,203,4,0]
    (by decide) ⟨69, rfl⟩ (by decide +kernel)

theorem part6 : (⟨[⟨3,1,true⟩,⟨5,2,true⟩,⟨7,2,false⟩,⟨53,1,false⟩],139,5⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankNineBothNo11H2component_22Block208

end OddWeirdSubproblems

open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  exact ⟨box_closedBelow_iff_raw.mp part0, box_closedBelow_iff_raw.mp (part1 part2 part3 part4 part5 part6)⟩
