import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
  cases a; cases b; simp [boxEqual, slotsEqual_iff_eq, Box.mk.injEq, and_assoc, and_comm]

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
private def primeMask : ℕ := 0x7d775575d5d75dd5575d775755d5dd5555df7555df7555d57df55f55755d55775775d5dd75d5d575755d5d77557d75df55d55f75d7d75d575f5d755d75555f5575dd5dd5d55df7575dd7d57d57577575dd75d5d77d575d5577dd55755f75f5d75d57d77dd55d55f7d57d75dd75f55f5dd5577df7575dd7dd7d75df75f5df7dff

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem primeMask_sound :
    ∀ n : Fin 1024, hasOddFactor n.val n.val 3 = false → primeMask.testBit n.val = true := by
  decide +kernel

def mayBeOddPrime (n : ℕ) : Bool :=
  if n < 1024 then primeMask.testBit n else !hasOddFactor n n 3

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
    (hcuts : ClosedBelowCuts B cuts) (fuel count value : ℕ)
    (hlo : 1 < b.next) (hodd : Odd b.next)
    (hc : checkBoundedBlockWithPruning fangOddSplit true B
        (cofactorPalettePruning (twoTailPruning B)) fuel b cuts count value = true) :
    b.ClosedBelow B :=
  checkBoundedBlockWithPruning_closes hcuts fuel count value hlo hodd hc

end OddWeirdSubproblems


/- Direct assembly of AndrewRegnier’s staged Antigravity/Gemini certificates with Codex. -/
namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block0 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 180 0x303030301b90201080005019b0105100101b10201000003030303070000000e000e61010498c3b29f0d98fb97eb01baa88ad10c9ce0bbb53e8dae9b09bec593e70dfee186cd071dcabf449303020089000000003000055001af02591d2518491b1808403018490c0501ad020300000303000001a702011e000701010718011c323e018725171711019860481701010e1100051c0103030800000001ad020000030301ac040200000107008117000d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block0 (.nil))
      20 274 0x6d3e8c1449bd1f50ec7b6cf1eaed2eb3d92c7c526a2a0f9458695d307269706b20302008901a2d7f1c701ffee93b326c9f2a9369da5ed64e8b6e301c1fed8cf01f0c9e9c507028ba210f44b00063101030307c69fb7df0bf3cffbab03c3a69d9110cbb7e7f5089b8e89db0cc8becda7049894ef8d07099fcf23cb2b00062f011d8bf7c69933d4a9dfad1dfacccbf71fd7f6d7b309fe99c3fd20c6cbdd910aeceec9db0740ddac5e95030200892d00063a01000002030005180106000303000a1401090a010203020006040106000303030301ab02010a0008370103030ad9f3eb9d03bed2e68108a9bdd3b303c8d1a3df08b3bc919101989b8bf5068385f9a7071bb3de42ea030200892f001f0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block2 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 455 0xe8f81bd16dbe9c11b829dc334e8d5cf398f89d10edecf9941dbf1d51385839b4682a5d717abb79d0a0196f10fa82e00053f010504010201000503850121a1deaf698ababb018cfee8c13cb6ace560aadaeb5ef08af314928ef70182e4b8f93886bcfd12d7beff0a51b10bca2f000a02be0103ede3f5018bfab905d0eddb099781a701f0a4c903fdcea10afa8b8d08c2c1c303d3aeaf019be4e50a20e107ac0302008901af9bdd811a9fb7f0b5108eb1ba8f3ab3f4ab23bbd6be850f99c9d1b90588c39b930733be099b0302008959a8eb870294f7aaf301a295c6e902b3eefead01c18d9aa302fcdbda8f0289f9f6850702e8b418af018400086e0108dcadfbb313e1dfe98f06e4a3dffd02f48fa9911af6fd9fff15fabb93e77c858ddb08fcff8ad518fef384c920ffed81c30a01e5ad13b803020089030315f7a5cdb11683b684a5439be79fdf43c098c4bb16b3f7dff516c08896e943d8b9b2a30713daf240be030200896a000601010840016ff589b319cdbf8f018babddfd25a78391019785a1ff299a99e740ddd7db019af8b8d515c9f2c96fe4d3c30a48cf0b9f0302008900003600081501030303030007040106000303030500070b01010100810400190101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block3 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 187 0x12ccb7a1010198bb0fb20a00057a0105040102030603000b7a0102fdbd8b01c3aac702e0a1a502a5e9d903c2e0b70288cdf303a5c4d107218d07b1030200890303030305000000309aabcd078d8fa9f104aea9e9831088e3ef09cbe3a381048e98a1a501afb2e0b70701e7e013c50302008922eaa4dd0113f5a840e903030089000000006a0009260103030200051801010700810400061401050100070401060003030400070a0103030200070b01030100810400130101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block4 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block2 (.cons rankEightThird11component_25Block3 (.nil)))
      17 290 0x3030303030500056f0102fdc7b70124c807c003030089030303030500000005cedfbc9b06fcf7ec9701de9c849505e8e594894a89ac8701f8a1dc8308c595f4810701fff813ec030200892ded96a92ff1a5fd30f3ade736ffdce33881e4cd3a85f4a13b87fc8b0715ffaf41e90302008967000501a8010301000801aa0126d4e3f31e96f5af3f91cabd25d7fef146d2d3ff0fb1f9e73e94e5bb30accef514dca1e906f48ba30a018a810f8a030200893200080601010302000764010504010203050003036f9fccf54ce5d7b9018cb8a4db258ac4a764dd91c917ec93a142a39c8d57bee0c30181f5e9af019791ade50a46b70b8903020089000003033e000e22010303030300070b010301008104000c1301010300810303060700140101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block5 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 147 0xa019401039feec502f485c96dfd8b03caea9701c4e1d90198f8dd02f3989f0720cf07c42000073a01f801ea0300083a010bb3f6dde309dbd296ff08efbff3cd03e6d29fa102fabffbef01a29bb58b368991d90701e4aa13f803020089030301e301e100820303053700050101081601050002000a22010c0e01030100091201030302000604010600030304001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block6 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block5 (.nil))
      13 331 0x303030304000632010701c901a7c1e50102a3b914fb0303008903030f001001a1010601000601a1010b01b90101d5d3e3b19f02b68282c2eb02e699928bd101d79df4dcb50287b584a59b02e7e3a3b6e70397fab2ffcd0728af07f0030200893300065a0102c801f7040008400111c1a4d915878fed0afeb5b715cff6f30bc79cbd0df5e3f50f8d87d103ed89bf0584ad9b11bbcf890a029ac914ed2e00076601a901ed03000c01a10106019b010300020006540106a297e30101a8a9109603030089000f000504010203060003030303030900057301039eeca901a8e3fd0290a7e703b8aee35ae2cd02a9eaa10391ae8b0724c607e12000073b019e01f30300083b0103c6c9969f0995f3cbeb06b9c7e6d10197c387b509c399a29b048ac1d7e701ae95f2cd0701ffef14c4030200890303028301e80082030305380005070103030200110101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block7 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 276 0x30301d181eac368bd82df349aceed01eb9ae9c101b6f8b5cf4eb3cdeb1a9199f90717d605e003020089030300002e0005640103060003000501b2010501ae0109cec1c90101dae012940303008903030611000501e00107f0d5d8cd05e098def104d7faa2830ba3ceeeef0a9bb0b28104bc83f899088af3b8a503b3e5bbab0782d4fbb702abc6febd0a01d48c1288380008560103000000020306001c99df9f16fcd5912baae59b0301c08611e51a000648011292849f15e0e4fb33f6cbb1068681b5249be7eb13dc84a327eac8c731f1ead90da3c2ed17aae4ff0a01abb011a3030200893200061a0110c4eddd01019b9010d403030089000f00070a0103030600010300810800270101050401030305000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block8 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 203 0x60e010d01be01056b010287a6db6288d70282f1d501fa87c9039af0c701f5d2c30396bbc1071fab07be0302008903030327000b7a01688be8e73e8397d370f7ed890182cff5cd25d2cf8339c897cb018bbbf9ef6cbced812ebed3a50fbfc6b70a4bea0bdf0302008900000303000005d3e1dd089d8ec109c1e4f305dcb39f078189d10186ace909cab6b502ab839b0aef8ce703cfd9cd0a1ec307ba03020089010400816e000a270103030200060401060003030303030700070e01010300810203060700140101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block9 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block8 (.nil))
      12 589 0x2fdeda8706e3898310e5e1d90ff4f3ad19f7cc833bd0eddb2dfcfdaf08d2c48137ffd68512d59cd70a01b2d310d5030200890303030000370005040102030600030315ddbfc573ea82c964a8bc8b079f959774ed9ed96095ebb155ea91dd50d4a4f346a8cb9f4192deb50a60ae0ccd33000a02800104dcd3ab079fffc505e0b5970326e507ff0303008923ea88b5cb0c92dcdd8713b1b7f0e518d4f8e7991ff3d3faf7089ca8a2b30fbb83b691073cfb0a833d0005029a01aca0b78d02cd82c3b1018ceac5c301ef90eaaf2ef8ecc14fdaf8e502b0d582f70703aadf1ac2260008029901198c85a8f11a81adb5e51abc81bc9f1d9bf9e2fb1dd6cde9b51ea4e8c7ad1ecbf5f6a91edfbccde71f86c9fce31f9a90d4a10a028fc815940302008933b4dcc10117ab9d469646000c0299010602910176f49ef11bcdfbe530a38e9f27d1b4fb3ca6c7b557edb5ad65d0eca96cc2c7e77aa5fee3018197daa10a55fe0c9e0302008932000601db010897f1eb0893c6a702eaa8c502dda5f90882989775f0bf07fdecd3069ae2dd02d4cef171c4fb0a22cf07e20302008909bdace9df0cc8f4d5ab22abcf8b910394b9cdf518f79483db1c82dbefa709abc9a58d0736b309de0302008902d4c19c991bb5d5ad4fb8f5f70387ccb9b31abdd1fd0182c4939101b6c7b3db0702fce819e00302018300064e0111d8a19ced1f84a4fc9115909debe31c809789cf128c8ff9a11afee7e3b91fb893d8c5118ae0d38b15c48cc8970796d9c2dd0a01f2ab14c60302008927de99fd0114e9de44930303008900000000030350000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block10 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block9 (.nil))
      13 531 0x3030200085d0102d98f8e8eafcb0485ac9891f3b502c1c99eded78902f888fbf3e0a901b4a682c0c3fd02e0c38cc487e702b1b7ade4d6e303ddd4b7e89acd0299f1beb4fea103c68ec8b8c28b0a0ce004ae030200894f00050e0107040106010006510105450101d7c79d012c98089409000602a001083e0104afb0c50be4f2cb11a3a6990302b5aa15cc12000610012fd1ecb9011acad047d0030300890e0006060106029b010602e40106010005028f013cdbb3e372d3acff14a095cd3cd8eda157d4e9ef02a0a6d7149dcf8b1d9ca3a52f99cbd938989ff30a6ab50ce60302008931000601da0108dfa1f103ed92e501b48b9f0693adfb03daa6b503d794ad08c2ffa9019e8ce70689f7e308bfeda10a2aec088f030200891c8cc4d48d1ee5958cb10dd0af88c315daa0b1af04c5baadc1079e8ae5e51b8bc1a1f70743a90a960302008901afcadcdb0ac38ed70188c8abd53ac3c9c901b8c8e6c713c198c30191c6b5c10703d7a41af701830008490106acbebb0ac9aeb50bb5c4e70302abf415bd0303008903034b8af6d8fd07b6b2dee131f5d4e1d34bf4d4f2ff2a8ab2f5f132dfb2fbd510f590fec70719e2fe47a0030200894500065801065001209be0a0ed04abdb9684b30197ffb0f3ff04a583d1cbbf0191a7ecbb8b059ce7a29ed101b7819b999505c2c0d0fcdb02aee4ebeca764f6f9a48d0a43dc0a9a0302008900440005040103030303000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block11 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 276 0x60e0112028401029b8ae503d2fee902c4b4eb039788f70288bef903c0b2fd02b1e8ff0720c407d0030200890303030001caafe3c30ad6e1e7df03e391e9ed0894d5f6c101a185f8cf0aadb7fceb03b9e7fef90701e3de1497030200893a96f4b30113c99142f960001001820144b3d8d9119983ed01829bebb7739bfef359ced4bd09a295f526b3ffd17aa4fdbf0ce6d59b60d7d3890a4edd0bfc03020089003300055c0106a5e4e301d59dff04f2dccd028ccca105aa8aef09d1b3d759c48b01e3aea503f782d90580ecf30a1fd907cc030200891eeffdd30102dcd41998030300893e000a310103030200060401060003030303030003030a0005010105080102030600010300810303060b00180101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block12 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block11 (.nil))
      12 691 0x139e95b935b2a7c5298adbf71a80bfcb0dd8f3fd3887b8bd2fed86892bdfecef23c5babb1fb8a1a10a01b9bd10fd2e000701a4010000020005040102030600030327b7b6fb45a7b5f7549fb5b535a9daa944a1d9e707e8c98f6291d8e316e0c8cd7189d8a125d8c88b0a64850ceb33000a02d10102dcebf9048de08d09cfb297048fded309d1b0dd07abee9501aff4f1039b909f06f1c6fb08dce2a90a28a308920302008906dd979bf513accac2b919d4a495db1ae0b789a7218890dcc908f5bd838d0f9d96d6af073fa50a9b59000603ba0103dfd380b3b301b3deefc18f1de4e787fd019ff180919109f6f7d7ff01e0f78cd5db4afd849cc90703bb871b832d000c7a0101e501db008202b4b193cf1bdcd390db19a8898fa10aeccd86c508b883858b059ccb839303ceef829702e88181d9019aa580dd33b7809f0a0299f815c73d0008720148a7c0d7e51cf594b7e9079bfea7eb188d95c7f702b3ffb7f920c5e197fd0aeccb87ff07189db247c029000c02bc010802b4011ab6d5cf58e292db77f7f1a133b3b0c552c98f8b51c4f9931191909770dad7d930a6eedd108cfa9f0a59a30cbc0302008931000601ff01019bafd502c69999039bcdfb079c8ac707f1bfa901fb8b81099ca8ed02d0bfe309f1ddcf03a5f4c50a23f807f4030200895faf81e109a5e3ac950dc8fdc1af1fe580cb04c2ff95e50d89b3c09911accdd5b30738bd09f50302008901cfb1fca70398b4cd9302acacf1c94590d48d02fa9b80c301a28bc9af3683ede507038baf1a9f018200086f010af6db8dd308908790af16d994d1dd0ea598d9f11ceea69b9f05d9a49d871a87d29dfb14a2b1deb508d7f0dfa902f2d09fe30a01fbcc14f703020089030309a6c296911ddaf5b48527f58f82ff1bce9adcdb25e8b4abd53a9ce7c9c944b78198c30715cfce45b8030200896b00060801030302000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block13 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block12 (.nil))
      13 553 0x303020008590102878c83e3dff54eebe4dbc18b01e6e6c7ebe1b70395c69eaca8972585e09beac302f5a0e2b4a9d902b4d5eac4acdd7cb5cbbc8df30294b0aeccae9f5c908fc48fb50a0d9f04b9030200894b00050e010704010601000603d201056c0102a3b3ecc0b14bd5bed3a502e489aadcdf6191a495bb02f9c5909ef501a1e6e2b1e935f7cbbba3072df008a803020089300006420108400104f0c5fb0787def50f9b8aa70302c1931680120006100138d5d487011bccd448fd030300890e000a0292010203030304000602d2010601000501a90127be85dd55cd9ac16cd4e4f30d94d79f249ca1d11bfee2e952abb6b53386ad9b69b380e74a8df7cd0a6ebe0d850302008931000601c9010895f2930485d5dd01acc79f032cbd08a30303008921ace0c6b308cca7908f0e86c2a4fd0b8ef5c29110c990d6ff1bbdc780db20f7e295c90745f30aaf03020089018eb8a4e501a7d7f0e90384f0daeb2fbdb6f7028cd6a0f902a5f5ecfd61fcceff0703e9a51bb8030200896c0006550101fd01de008212dc8b8507a4e08b08edead90302b7af15f203031a00067f0149b4f899c32e999c95df20cbae93ed18bca888c10aeeba86cf3996ec82eb2bc8fe80f9071ae18848cd030200892d0006590106510103c2f990f4b33284afae8d0585ebf5a7e10488ccc59f9103a1cbc6d5d510d6e58faf0396bcadf68b05c7ccafe504d9af92a9b901c8bab0e3930a46a70ab30302008900000303030003030303034d000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block14 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block7 (.cons rankEightThird11component_25Block4 (.cons rankEightThird11component_25Block6 (.cons rankEightThird11component_25Block10 (.nil)))))
      14 316 0x303059ff6d307e68f9d08a7addf03029dfb13d403030089000001cdf9bed5a301bae4c19ddd0194bac6aed132a386b1f10bf98bc2e501c99ca5879f569eb4b9fb4389b782b51cdfbc93a909cabedbe30a10c504dd0302008959000610010001000801d0010601e0010501920101d1e3a1db955480f392d901cbdee2f2bb01bfd5e5a18702b7b3d580e901b9d1a6b8ad02b1af96988f0734cd08c9030200893200066c0103ac02930400054801076c01029001db008208fb8ba69301cb87e2ef06fc97819d02feaeb7b108afbdd5df7fba92bb06b0c9b0e90702f09c16d8030200893200061001048f028b0082030306090007220100000000020301e601c900820c00053a010820010b1c010601000708010501000504010303060300060101050a01050100070a0103030303000504010303050300120101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block15 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],157,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block14 (.cons rankEightThird11component_25Block13 (.nil)))
      14 715 0xda6998926cbfabd0aabf78704b7b38339fd97ed01bd91813782f5eb0715a405ae030200892dd29fbf3cecae8b44b9b5b10f9bb59516e8bcbb37c32682cb8707cdbee92dcfd2ad0f9ac68f0a0194fc0e98030253000a01d00104e3b7910492b3bf04829995033e900980110005048101aacd81f11aa4e8e2e516d8b8f39f018e99d5fb1bd4e5a6b514bc85c7a910efd5d7e30761d00ba427000501c30189ee9597779bcbc3038f84aed90399b0e1dd029087bcf3039ec6fb9f02959dd6b50705abb61dee27000a02990102e201f20082030311aeb0948312dbb29f109ffc81ad0e8393dc8105b5a9ab8f0296c9e9f70cf4dfc9ab12a3eab98504a6f598b909d68088930a03b2f417e93f000801d0013b8c8cf30125affc4f80030300890e000a039e0101868da487748df2f9508f90dd5cd88efd38d9ace126d9fbd350fd9cff3efdebf11aff89d508ffd8c70a199405dd2e000544018b94c58ab103fe9ee6ba8f0195d384b1ab01dad6abf4ab03c0eaeed3e704b3f59083c548f28ed1b901bbfcb0819703a290f2e0d304959b9490b10a629a0ba83f000601a7014adbbe98cf44ef9f92b13996e185f54ef5a39495439ce587d93db0c681bb1aa78bdc8714baecd5e908e2aec9ad02f68fc38f0a17e4ac3f82030200893c000601e001030002000a61010596d9ed05e789a307d2abe10302a8f2148403030089000022c594e29d01bbf9befee35d928093ef0189f6b084cf2b8ef199db01c4c39bb6a170f4e8c7c541c189928b01abc1d3f9977c8df4c3dd0a119604e8030200895700051001052d010601000501830105790105650102a497b10136ce08de03030089030303bc029913000544010546010ef5efad07daf0d10ddfe1a30bb3c58f11b8b5e10cd18bf90a9db78512d5fccb10a2a7d705b68d9d0a02fea6178f030200890000030304d8029300823c00081c01030300000000020301f301ce00820303030303000303061700100101000100
      (by decide) ⟨78, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block16 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 319 0x303539f85b30bd1db8f6d99adfd1bdfd7917da7a9ff4dc98de735d9ffdb29e2b8d511f3aac905fbe3c30a51ed0c9a2f00054f010501e6010303029001fb0082018fd2b1a9e171dbd6849501d7be9699af7dda84a8cb01e3bcc4bde50181d9beb4dd01c5c5e9989901e7bbfec9f741eccdddb363e2e38f910a20fa07df4500067d0108a4a3b10102eac119d803030089000002effa94a71eece4dd931c95b581c90c8996dc8d09b1e780c31c8583b18b048387c9af19add3d5c101abd7ede516d6a3f9f70a01e6d814bf0302008903032590c9dfad3cb9b880d124dec391a323fab5f58f0c9fc185e123c8afa7850bedbab7d70713e9cd43fb03020089000000007f000a2001060401060100071601030302000e2a010303030303050005040102030600010300810303060003030e00060a01010400810400130101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block17 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block16 (.nil))
      12 437 0x30325d3cc8516fc89890fd0a7cb5ec08ed75794ad9924b2c5f148bcea9d1d86e4b3419188df15db82f50a5ce90cdb03020089330006029701030302c10287008214c4908587599cb7f4f30ffc8cbce906ec85acad0194e4d8d4a37aecc8feeb02a481e48f31cc9dc6e101909cd58c8501bfc4f0eed70a25af0888420006590104cdd6d18b03f6a8cec703cad1cda501c4c7c5d90198f0c4b741c2c1f315ebc0d1073adc0a8e0302008902d9bc8fcd02c5988df102bb868d8301fe9a87ef01f488878101dfe485a501d5d284b707039b8a1ae15300086e01098fdea3b178cdd2a51bcad1a9df03859fb6bb1dd7a38df50dfdfed7ed15c092bce909f2b6afa711b4ca94a305e6ee86e10a0285cc15ac0302008903031396bd859b2d93e6899716e38ecb951dfcb1d78907cbda998721c9839d830b98abdf810716bdca46e60302008900006c000b7001060e0107040106000303030303070005540102c8ad950121e907e3030300890303030008cde3b88105a5b4c7b50992a78f8f0a9baebdab03868d85850adff294b903cad0dc930701ece414ca030200892feef5d10114acd644a1030300890000000003035200110101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block18 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block17 (.nil))
      12 825 0x30365c6cddf41d6c1ab67fdd7916cebe9f522d4c7db0adf94e36fa2f3a73186aac9258bd18d57adc0af0a72f00da52f000a03f60108a6a0f107b9fddf05bdf9f5032e9f08b7030300890cced39bd113d1fe97c505fff295bf1b89f3899b0db7e7879514bb92838906e98681830748d60ac90302008901aa99c9b75397ece327d6feb901c3e3f0bd0198a3829341a1a5bf15e0b7950703fcde1bfd66000744010502870111f2c2b5a317c9ddf4bf1ab5abd48d0fabb091e11296fdf1af15fbe5c69717ee99b0cb18e7b3a5e51ad9e790991bd38185b30a02c3de16a903023a00080491012c8788ca812ae2af81b52a90829d8f26a1f5c3ab25cfc8df8524aaef96b923d8c2b293071be9944a84290006028f010a03dc01099194a77f9ce2d915b8dfbd1e8cd5dd5fa6a2c12ab4a0f34383b79f0e91b5d14fab82b51ab980e70a12dd05af030200890282e5b1d5b10395fc9f898f1c8699968b02ee88cdc2ab0594b6a8a9e70187a9b5838502da8ee4def903eda5d292d773afcc9fd30286c6b9d3b10a498d0acd030200894a9088af0111da983b8703030180000a039c0106380121f19fa310a6a9ff07c0efad0ba5dfe102c0a58f2fa9a79729bb808b26c3ecc520d5c5b91ddeb1f30a01c0ec11a80302008932000502e201050401020306000303308bffe924d69dbd58f99ca736d7f5a36afaf48d63acb2c55fc591e123d3d1af1fecb0cb57f6d0990a68820d8c0302008937000601d10104c1e4c70397afe90187e5a30329f008a70303008902e5d8a3e71df1fbd2d319e0b7aa89779db6cd2095858e8317f1fcbcef13e0b894a50741e70ab503020089030303ae9aa4fad15ba38982c501a9be97e6bf018fb3b6fe9b01ddcec5e29502fa84e3aa8903c89ff28e830703ccd41bc7710006440106520101e6b5ce8506f3bf938917f9bff5cb0aa1e4c4d71ba7e5a799158698fff103b5f6ec9d098da1e2b314bbf7cedf1a93a2c4f50a02a59215fd3800065c012ee8e295011998d048f403030089000000001200064f0102f9e1c7e08701ae9b8592f903cc979392dd059cdcc9c2fd0285cfc4a8e13a8981dbd301def498c0ff13add5f3f102b1a9e3f3d565e3a1a6c70a42980ab90302008900430005040103030303000a0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block19 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block18 (.nil))
      15 421 0xb02be019ec3f901ba888d01c7ea97029ab6d302a898dd02c3dcf102d1befb0738e408f4200007019e01ce029e008205000b02c901a601e400820194c99bcf0893a6b8db07b8ca87a103989fdec502bdc3ad8b01888aca972dae98dd07038dbe17c92d000a02c30105c4029d008206000e02bd0166eebe81d701ad85a9fda96a8fe79ccd01c0cda19eed7dd7debe9101c3eecab9e301cab19cefcf41a4ee93a101cdd2c68ac544c697ae970a108a04df3c000a63010801ad01085b0101ab92fdddb5e702e6bad98cc99901e8b0dae3d7fd01e193d2aafe9d6389d4828d81029eb1afb1a0b30398ece9bde4df5fbb8fe5e09103d68ac6c486f5019cd8ecec82a70a0de204c4030200894d0009019c010501980105018d010501800101cdd98acdfb4eb0ecb8f701c9becbaeb501c189ccefa902bc97abe4e701bcef8dcfe302b7fcecc5a1072fd908bd030200890303033500063c0107340102d8fea1dd078dcf8ec104b7c4f303feea8b9f069992c1d101aaa3aeb503c4cbe4e70702cdf416b8030200892c00060a0108160103030000000002070005010103000303060500100101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block20 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block19 (.nil))
      10 590 0x359edcc324cdffdf43d1dfed11dfc9c130e3a9cf2092cceb3f96acf90715b105200005320153ae90d5558cce9955fbecfb5b97a5c75c86c4a93dc1c8815de581ed3eb0e6e35ed4a0cf3fa085c50a0195d90ebb0302008932000801d0010685b89b04a980d503fcf5c70340cc099703030089119697eebb18a680b3b70dadd9d5f505dcdda4e917e4ecc7a701f49f8ca313fcaeaee10765c10bc10302008902d1fcc7a70105c6ca1eb903034e00054301050287010bfbd2bdc105e59caaf50ecbbfa1cf13eb98e9eb04eebfe0c55fc6a9bd16bb85cdf909c5e9a09707beacc4d312ac8c96f10a03c49818a5030200893b000635012881c3a4cb2cc89bd8872eebc7f1e53cbfd18c993ee2fda5f743a9d5d9b345cd81f3910726ee8850c7030200892d000602aa010601d20158b19ced018fbdd0936d9196df7bb88bbf598bd28b01909885b12992d995609f8cbb3df2d38774ff86ad0a1a9405eb2f0005019901849dc0a7db028faed597a525d0fef6b903b986dde3d901cfa987c2ed5aba9cb2b7048df2e289f3039983f6f9bd01afa6a0d8d13ab7b5c89b0a668d0bc503020089579980c50118dda840a10303008900000303030055000a01860104d88db3d102beb1efc501b1c48dbf04f9edf99b03ed80979502b198bf8d01d3a4d38901a4aadd8746b6f18317bcfb810a1c8806940302008939000546010078ded38d9f33d1d3e1e16acfd1b2e501a08fc5eb8515f5c79489019280c490cb75e2c0dbd730d5c1b09967d3bf819d22c6bfd5df0a11ed04f4030200890303030303000045000504010303060300080101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block21 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 183 0x50194010501b001028cfe9b01c3ee97019fa6950385928902e0ca870297ba8301f2f2810721b207e60302008916b5ba8b0102efb019ee2f00063d01068fa5e7bd0397a4dfa1079997fb9309acfca2bf02b387feb10ab6eeb69503bcfa92870701e9e414d003020089369586cd01148bd544b503030089003c000b1e010604010600020006070103030303030500092801030305000203060700051401010300810303060003030a000609010203060300180101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block22 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block21 (.nil))
      15 248 0x6f9ed930101c3b811b7030300890e00053e0105040102030603000b018a0102dcd9a101e0d9d502e681ef02f8d38b77aba50381fbd90180d3f3072ab808ae030222000a73010cfbd0e7099ea3d307afcd8914ccc5cd12ddef83088dfbcb0f80c1ef069fa5810d91eba504b0ceb70a02a98a16900302008938d29c970119c3f449b23c000b5701060a0105550107610105410101ecf2e70125ef088f030300890d0008520114c797df16d4bbd107c6e99b0302898e15be030300892cd5cffb0116e49a47a3030300892400072c01072401050100070401060002000507010606010001000501010305020005070103030200150101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block23 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block22 (.nil))
      14 197 0x3030200080e010201000516010303060300062e010501a501030302000812010601ad010601000f01920106018c010601000701960105018901057c0102aaafe702a8a2d369e28963bacd029fee83029de0ef5fa0a5072eef08bf030200892200054c0107440102db0284008204e7b1a7b6d104a8d4b58ec50189a9b4aabf05cd8becd29b02ade0ebee9501ef83f9c68904cfd28882830702c88b16bc030200890303033d00050a0108160103030000000002070005010103000303050500100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block24 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block23 (.nil))
      13 267 0x54601050195014ff6968bad01e7abeaacd102b386d4bda30183cbffd18f01cfa6e9e1e12beed59b8577c9bfabd70741bb099e2c000749010701d5010701b101e4029b008201e59fb997bb0498cbf0b0b705b2a28bfcf54cb59387e901e68baed4a70499b7e5eda305b38e81b9e10703caa018b9340005580105170135899bab0127b0ea518c030300890e000d018201054d01083a010286e5ceeb02eec8c5a701ccb2cbc557ccc4f902e1c5b5971d99c1d302a792b1f1071cb80699030200892a00074201061801070401060100050601000003030400051a01051c0105c2a3af010392e917de030300890000030312000814010303000000000203030306000303050f000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block25 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block24 (.nil))
      11 244 0xd018701bdb5e30141f709cd030300890c000f01b1018b02a600820499acf4d39774b7c4f1c305a1f5fca0d901b38efc9bdd05e0cdb3caf302bbd883e99f699dabf8b50703eed619b333000901b0010a01ae011901ac0105019f010701920101c7f78cb7930284989d87ef02a2a8e5b09d01a7e0e8f6b101c5f1b19edf028292c1efbb02a0a38a97e90743fb09b52f00074901084b01074101048302a0008220c8e7b28503c6b0dbe7890299a88eb1cb0aedcd90d704ddde8efb990283ccf4909d56c4a6dadf0703e7b918f5030200890303033a00050a0108160103030000000002070005010103000303050500080101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block26 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 77 0x30302000e3a0103010005330105010103050000000006000b3c01050100050401082001000100050401061a0107180105080102030600010300810303060b0009080103030200250101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block27 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block26 (.nil))
      14 294 0xa01b80101d99cd972bfed01fdcdb702c6aef354c4bd02eadfd178f59b07299808bc1e000c3a010ebbe8ef05ced6fb0e90ae810db9b8a515fb8fab07b7c3b30d8dfdb70ff99ab915cfd4bd18baf1bf0a02a0aa16b403023000124001064401050100053001050100070401060100050601082601048688cd010284fe15cd03030c00054d0103050003000801940106018c0103030303000501860129e0e4d6bf01f69bc0a18b02dcb8ee86b10195aad3de9501fbc881c3bb31e3c6ca87019880f4afad0724a9089003020089030303000fb0d8ef01038fc71afc3f00063b0138e0d5b9089cece7cd078992d0d712f5c793098adbf09d06e3a7c2b105cfcdabbb0701fea215c10302008928d2de890115ecf647ad030300890000000003033f00130101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block28 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block27 (.nil))
      11 260 0xb01bd0189f2810132fc08ed08000901bd01075c0102f9028f00820599bcf4d3bd01aeb0e29ba1029a8bafaf9301dde9d1c6bf02c9c49edab104a0f9b98295058cd48696870702e4e917b7360005520105170138a0b2cd011ed5894d09000563010c01a3010c01a10108cfa1cd02f3f9e908cdbbab08c9eee70ea3b0a908c888c50ea1ca870701d4c71296030200892600052701050401020306030006610105550101d39ab7012e9408dc03030b000a3a0115f8d39b0caeaf9713e3dd950fb9f18916ef9f8710bddcaf0da4fb8317f38aad14daa98106f3b8ab0a02c38d178a030200890303030305003800060601000000000303030303000303050d000a0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block29 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block28 (.nil))
      16 149 0x303018ab8b0cf75f791db6bd6c2a12e92e5c523f2968b0fb0f7970590a7dd071ef706bb03020089030300002c000932011b560105b0fec30103b68d18e00a00135601090c01082801070e01054001050100070401060100050601000003030400051a01051c0104c6d4f90102f08417c7030300890000030312000814010303000000000203030306000303050f00140101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block30 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block29 (.nil))
      14 221 0xd019f01cf90d7019bb5830181c7990282a89d01e8bab301b4dedf019af0f50740d009e90302220011018701fe02ad008202cc87f4d8e104d4efd1af9516e292faaf6ed7fc9dcb01f38beac8e503fbf3c79f990580a7b5cab30703e2e019fd330029018901082301076f0101d9a4cb0142b609d1030300890d00065001095801fc02a700820580cafdd2df02eac1f2b2ab04c0de83929103c1848e90f50597a09ef0db03819793d0a704d7b3a4b08d0703e18e19c0030200890303033c00070c01061801060601000000000400060101030003030505000a0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block31 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block30 (.nil))
      15 156 0x51801070401060100050801060c010516010b01a701060100190187010203030306000303050900082201076d017fdee70141930a81030300890c00054f010a5901f102b3008201fbd6f0ee8b01a287c58fc7759fefa0a504aaf398e4d903fe8bc2f5b703a4bc9796f302f7d4c1a7d10703d6b31abf030200890303033b0009140105000200080801061101060101030003030505000a0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block32 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨131,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 220 0x303020306001481cd970c9db6f90489e7d30302b88e16d703030089020301e101da008203032600061c011fa185ab1fb5c7d50abcc2c7030296c2168303030089030303001a0006440105d998b50101fc8d159e0a0006440110a190d905b5f0bd20af05b5daf30ae51edabb951b8c85e119a4eb8715d6b5d313ef9af90a01f5ce15922a000544010518010bebb4e10101e3c314d903030c000c300109d39dd50795e18905f782e30cd683d70bb7a5b108f9e8e507db8abf0701c1f113fa030200890000020306000303062f000706010103008104002f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block33 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨131,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block32 (.nil))
      18 742 0x38a1c1afcf0380d5bdeb2be196b3a112e0c0bac53bc181affb06a095be972f80d6b3cd07108f04cb0302008904db8595ab02c8b3f3e701bf8ba38501c981dcb93fd98bd7019ec6a9ff04eef28893159dd99d03e5c9b7b105cddfa6bb0a2db807d90302008965000805970169b2a0eea52b8fb1f0db2aacb6afc72494daa6a723b1dee59360f1d2a1c95ec8dfde8d20a5f0e0c31fc2f59faf5d82e8dbe50a1dd0069237000c01ae012093f6af993d88ccf0fd28c6daedd739aca3ead324eab1e7ad41df88a9912d9d96a5eb070fc304c00302008901b9dbe59506bfaee8d905d1b8d8bb3df3f78706b1bd8ae95df5b2c104d5d0eaad06d1bec6a303e7dada8f05e3c8b6850a2be207c761000a01cc0132d2edb39b3782adabe53fe1ad9cf9059cf9fa990dfbf9ebad12abb9e3f72cc8b9b7b330f7f9affd39d6f9a1913e86b999db0a1bed068337000c03a30104c181d0b0b9038f8babe7c72b9ee2d5e3059ae6d1d2c302b6fa88c0df018583e3f7ed01dea29b9bc12cabf6d2cf04c2a6a7d7b706cda3c099eb0390b0838ec5059bad9bd0f901deb9dec5d30d13810588030200895500060186016c96bcbb3a91efb701ba95a5f52487bee901a48af5a77286a8a301f289dee10726bc07aa24000a018b010f9be4c385c101808fd08ac3bf01a9d9d6cbcabb0185eee9b8989b01afb8eff99f97688f8af2e8952ccfcde88889019dc3b9afc6870eefefa2d8837fe3daea96810a118f04f2030200894a0006430102010006060105350103030189f7cfe104f592956ba493af2dfd9acb0194ac9be50fa9de9975d8dfb30720a806fd25000a4a010203030306000000030302f2c2819f04c587bceb01aeb5f9d106a686acb5038fb4e99b06f185fca304e1faa4e703dab4b98901cba8e1cd43e2f5ef0a1faa06f803020089440006460110fe829bf125c0c6ab8f4ec5cec9cb66f58cf1ab018ffa958fe70cc097b9850187cfb094b90495b2bdd72d9abadc9341dcfeebb10a13f805c503020089030303030342001e0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block34 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],133,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block31 (.cons rankEightThird11component_25Block25 (.cons rankEightThird11component_25Block15 (.cons rankEightThird11component_25Block20 (.nil)))))
      16 515 0x309aa9a5c11bc7fa84bf01ebadf1adbb019a92d3889b70edf4c6975c9bc5a59501d9b7ffca8901c4e5d0a987019bc0f1e7830186eec2c6810a1df705f803b90302008943000903c1010504010303050028a08bfd27f3cee127ddb09326d7f8bf26c1d9f126959cd525fefe870714e705c903020089049595eb14c1e2a74abfacc51ff6c9f955f494970598d4bf0ad298d33b969edd40cfe2f115c5a0fb0a0191d30edf030200895b000a01c80104dad1a501d39deb05b7e9f903438809ad030300890ba1cddb850dddf3c4890efc86b8cb16b0f7f3d717cf8ae8991a8bb0d19d1ba9c3c5df0769b20bdc3d000501ba01d0e1a5a3039abbe4bf1e96fc8d01fba6b9e102a093d9af02e9ee98cb038edbb8990705e1de1f8327000c4f010b93e98305b6f0ed07ffa5cf0303e0fe18df12000801c1012af2a2ecf546ccc887b9318aaed4db3dbac6a4a727f8acf1c943d2d28c8d2e90b8d9af0729aaf1528a030200892d0006019b01060193010db2cdd311a2a5ad1981d4e156fcd0815edbffb562cbd78f79e9e5ab7dd9bd850185b8ecb90189a8c4930a1be905f90302008902ee94e49fe5039dee8df3db03fda0e19bc701b1af989fa70290e1ebc79302c0bb959b893b8fddb58d6ae987898301ca9bdab0ef01f9f58484e50a6cce0be10302008950b5a2fb011aa6f641bd030300890000030303000303030303018f00140101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block35 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 256 0x30d69dcf1195ffe13999c2cb036daf0ee8030300890016000504010650010303030300057f0103909bcd0384d9f101a7f9830185b3ef02d6d38102cb91a56eb0b7071ef707fc20000601840103000104008106000801b10102030203060002030600010300810303060003031d94eed9458ec1ed16d7abb709dca4f3608d8ebd4ebbc5f5039ee1d12084afbf59cfcb9b76b599890a45960c9e0302008945000a350125f5849b41ca94974fb4dc95328aa4893ff4ec875bc9fc8369b4c4810742db0c8d03020089250008080103030200062b0170d9e0951c80c3d964b485bb4be8d08721bc81e93fc2f5ad1596a78f073ed00bfc030200892500210101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block36 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block35 (.nil))
      12 338 0x3036e8ac3eb38abb0a755cfa6c524d8ebf941fce29743caaabf0c9dced360eea0dd29c1c4f10deb96fb0a61a90da70302008933000601940108aecba504d8f3eb07c6fbf903279708b90303008903030ff7fa990103af821c8121000801e2010986c4ff05d0d9cb03f5e3f115de81d514838bfb1b8d8f8310cda0c719b299a90ef2aaed17d7a3cf0a0292a416ac2e000601880135cedfb6f522d280d9b936f891aadb39caf592a712a885e3c93af4a7868d13d1b7d7af0717c9934a8d0302008900002f000a7b0101070081000003030800060401060100066d01055f0101a4bba4d08301c6accc9e9f01d7a5a085ad02bcf996f08102cdf1ead78f02efe392a5ab0380dbe68cb90724a608a203020089030303000303030007aed78f0101fe8b15ef030300892bf3bea50115eaf948c50303008957000608010613010303030303050005040102030603000c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block37 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block36 (.nil))
      13 402 0x30307c3e38d538be7b111ade9c32581f6af4ae5f8c13894d0d92eebfce55df8d2eb54cffef71c9ad4fd0a6eae0dee0302008933000601930107a3e3df04ae97ab02f3b19102b6cbf57be5db04c5b2e306aa99a7038accc904efb38d01cfe6af0a2cb708e62c000601fd010fe1b28f0103e8e21d9703030c000649010a87a3b50aa4a5db14d78cc90302b78417a312000701f301c98f8093218a8884ef30aac4c79d14dbafd5b123fbec97df06f3e59cbb1694a1dee9071addb04d9a2800054e010b01ce0102d6e4a7f2a302e8e58e80dd038ce6da9dd1429fa7d4f166a0f3f1e578a1da809f01e4a6bed6fb01f6a7a4e5b5029aa8f182a902aca9d790e30a469d0b87030200894200050c01060801057801077c01057801030303030305000564013bade5e98f4e9de7849b57d5e7d1e10190a5eba3850199ddebf0cb01accded8bd701b685edd99d07289c08bd03020089300006360101f901ee0400081c010882b0cb010299c416b803030089030302e902980082030306001a0006060100000000030303000303060b000e0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block38 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block37 (.nil))
      11 535 0x3031fc285910b9dd8af850ae2f683ff0882a881db07c7c5d6d506f997f2cd06d28180c906beb5c7c706979ed5c30683d39cc10a14ec05d8380006018701000100051001028101e0008206000703c80105040102030600030345d0cc910587e28515cdacff179aeedb27e0b9d51da19dcd48ebcfc92de6e8c759b19ac33eacb3c10a7bd60ea30302008937000601cd0102d5b7cb07e2c78706b58ee5068cbd9904df84f705c58f9f028494b30497d6fd56dc9102ea9edb0a31e5098703020089030311e1f5bb0104a3db1e8603033e0008500102df028f0082030301e001d8008207e39e858d09ab81f1b116a9b3e7c302cbdfacaf0fca91a2c108bdd3ead91191f58ee515bc85e0eb05dba784f70a85b7d6fd0a02dcc517fc030200894a00063501399acab88f32f894df9b1282b9f2e13ae498e88519eebdfbcb13cc88a2d72e9fadb69d071dfa814fbf030200892d000601c1010601b90169e2eec9018b879ab73997f2930190b5aff33ec687cf5feab3bd01938cbad11ff8e6bf62c1be9b0183e5ea890a149405e103020089049ce395f4df01bff4c0caa14de8fdd5a502ccb0b5edc501daa4f2f8c903c58885ae8b6ee5bccf9702d9c8cf84d901e7bd8c8fdd03d2a09ec59f0a4eda0bb10302008938d4f5813cd5a7ff44d68dfb27abc6db2facacd733acdfd54baf91c94fafc4c757b0aac35bb0ddc10a1387e93fb503020089000003030300030303030301b500080101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block39 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block38 (.nil))
      13 535 0x3030200085a0102afdbb28beabf36ade99a94c1038ef6dff8e8c501cbfff88788e57ef6eac4dce902ab9ba5f486eb43fffdad82f701f0a4b8dcacf901a39bab9a80fd02cfbfe6c9aaff0a10af04f8030200894c00050e010704010601000603bf010558010295af890138db099f030300890d00053d01073501028686c0a502f3b09aa903aa8587ab05f28295b706a8d782b9079680dcbd07ccd5c9bf07038d8118bb29000701db010502eb010601000b01d3010203030304000602d3010600000041b1b59117e1e7852a92dbff4a86e1db0e869ed532e888c94598fdc30713c105bd0302008915dcda9b3fa79ed534d6dfc7030188ca0ebf030300893f0006018201038b93d906c5abf7079de3fd0336fe09990303008903030c98e39d0104dcf01ec121000622010501df0183029300820efc89ef09bbb3c108aebbeb030380f518ab17000801bf011cb6fac1e913e784e7bd0fbf89faa73198a8eba32cf0adfe8d24a0b8a3e11ff8bdb6cb07218a9150dc030200892d00060199010601910175d2b4ff559d8a8114b2b4854dd584a50ceaaea97cb383ab49f181b729bbd6b978cf80bd5899d5bf0a16a205ed0302008901f496b6fa9903d7e9b9c6e702e8feeda88328badce9e303efe0e282ff019da39397cd0386f3fff3a134b6b187ef03fbdcb6a18b01a99ee7b5d90a56f50bc8030200892398cfc7011586b940b2030300890000030303000303030303018d000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block40 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 533 0x7d9cefb28f5cdf739c3cdb518d3eaa929a1e9e7089bf8e318e9f8a107148605fb030200894d8fe8dd1896c1c14de3edf34f8bf89f34cfa4d12c81dfe94fdffdb511c58c9b35a3a9e74792b8cd0a018cac0fe30302008957000a02a20105e0fbcf039f98db0598a7a10486fec506808d8b04a9cb9303beaa9706a2d9d905b7b8dd01e7e89f0a418e0a812d000602c001179f928bb309ecdcb98f0faed1cffd1883f0d991058fc5efff1093b09ddb15d5a5b4c90766a80cc60302008902b9eeb6cfe50396b4d78fe901f48ee3afeb68cfbceff702e7bbd18ff922efe9cffd02a1dbfdefff0705cc9a21995a00084e0107029a01d902ab0082030309e38ae1a907caeaacfd10bffa92e709f798f5e312eca8dbcd0485938e8510d488a7a10cfaa2f3ef05c6d88d8b01ecf2d9d90a03d68a1abe03020089430008370121a5f6aec301f1d1eedf2de0bfceed0b8cd28fc136fbbfefcf17c79bafeb07ed898ff90728b2f557eb030200892d0007010100010005019e010022e895f5011f8d06af0303008902c4ff8fe2d303d5ceb8e0ad0298a2a8ebe101c9a1cf97810bf5bfa2b5019cc4e8a08f438b9ab2ab01d3dac3b08516aeb3bbb901a6fddcb9930a79b30cca03020089030318c2e1c28d0ddaf98af355bc9f9cbf05f08fa99f4dd1b5baeb42e9cd83d101fadab8b554c3e9819b3ef49892e7348cafdbcd0a1db3bd46890302008900000000030303000303030303000000019e00
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block41 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block40 (.cons rankEightThird11component_25Block39 (.nil)))
      14 251 0x30306f8a4a70898868908b880830302ef8316a2140006018f012ddcb1b7b742ebc9bfc96d89f9cfed79cdecd28d0194d5e2b116a3edeac30194fefe9baf07b6cfa3c131d4ffb3e546e497bbf70a159d05ad38000901a7010531010601000501a10105019701074d0101deeff3013fa209db030300890303048202b813000c2a0105d797cb0ec48fa50a86dab70303d8cd19da03030089000003031e8602db008220000852010303000000002985a1c1af01ae85eaadd15afaea86957cbb8bcab529b08ba2f901aeb0d48f9b63d5dc98e73a909c85890195cba4ddcd6c85e4c9ef0a138f0595030200890303030303000303064d000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block42 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block41 (.nil))
      13 465 0x3033fd7f9e330c4e2ff28fb97cd48d4d3a1418b87ef03c6f8d731f7f18b4990ada52aaea5d941c6e1f30a018ab2108903020089340006018301057d01f08aad03a2a9e30392e3a1033f8e0a9903030089030301a58eda8d1681f08ab108ecb0e2c33784f3af0ae5b5cbc107fea6fbe512acd7d3f70763960ce40302008973fad6f6db0181d6f0c8d70188c4fdb1d501b1d9caa7c901b8c7d790c701c6a3f0e2c301cd91fdcbc10705b69e21ea70000a520105029401dc02b10082030303810292008207b6fbd79706aa8ac5c305e3d1fcd902bcfec7dd01f6c5fef30e86bac8bb69d4ed9f0dc081ffd1239ca4b50cf9c9b6e70a03d9971afe030200894700083701198ad0befd3aeff3fce12dfe85dbd31c9bf094ff0faa81f3f1318fa5b1d5249db790c70729c0f359c003020089002e0007019d010801940158c39e8b2ca7acf54991cac9459fb7e96289d5bd35ede4a7178abda36090cc8d07d8e9e150def8cb0a218a06be03020089548dd082ed03bba4be829301efbf82f0df03c5b9d885bf01f9d49cf48b0193e1bfabb103cac4a5879502e4d1c7bebb0198ec8cad8732f9aee4ad0a0181910ce903020089538ebaf3011fa39847b3030300890000030303000303030303018e00060101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block43 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block42 (.nil))
      14 474 0x56c01075d0101ddc39b013ef60abc030300890d00053e010934010185de9eef02f6abc4fb688298812cca8aa504abc0ddab0eee83b7048de4d6bd0703d1c11bd926000901d50105039c010601000f02800102030303040006038001060100051c012190b3dd18e2eeb308a0fa91030185e810b2030300891600064d010547018290bb01f4bdb704a9d3f50180dae903b5f1a704d4e4cf02a89ea30191fb8d04ddb4e103c791cb0a3e8b0ab3030200890303108bc4ab0105aafd22bf03033e00064a0105028d01ce02b70082030304dafef39d01a1e7ae81128c9bcbb307e0d4fbdf068489999103ddf9c0a902caf1d3f50281addddb6ea5f1a724e1fb8d0a03cbab1bc20302008941000837010281f3f3bf38eff0fa8b36c2afbdb128b1a6d1952683e594bb21a8e29b871efba0dead0727bce25ba1030200892d0008019d010801930103c59a996bc8bee759ff88833e9bd1e32cd29aff23edbfcd5ff99ba15794bfef45cb898b3ce6add90a23db06cf0302008902dea3e0828f01bdafc78cf102b78fcac2b5038dfefbaed54c96c9c49902e6eae5eefb0298c2baefc777cea1faa901f1aea5afed50ba8cbacf0a018bb20d89030200893cb8c3910121e1aa48e6030300890000030303000303030303018d00080101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block44 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block43 (.nil))
      15 332 0x30301a7c6dfa1048681c7d502e3bebbef37ecf58b04b8eae9a504c1a7849d01f3e4d1d9039ee3f8b751a1c5f301fca0ecd10a2a8808c7030200893b000801da014de58bcf38f19fb10f89c6f551d6cf9527eef6d912fb8abb02a6cecd870291dae0e901e7f388ad01d2ff9c8f0a288806ea3100074e01061501050401020306030006019301070185014580e79ea501d9f0bf90a901b3a38089ab01addcdbdfb701878f9cd8b939f49ecabd13a6dfc3bf073bb00af52c0007019601063f010935016280d48303c895f29f04fba0c1ad0290a09c8103c3aaeb8f5ae089ab028dead8b90703befc1cf1030200892b000a14010600020008080106520103030200053d010741015380b9bf54acc5c15784ddc56cc69de56f9eb5e970cac1eb78d389f779ff95f97cd7adfd7e83b9ff0a23ca06b7030200890303030303360005040103030603000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block45 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block1 (.nil))
      15 102 0x301000a1401090a01020302000604010600030369aff6af778ac4bb0281efc4c1238ffce501adf4fceb01bbcfcaf73ec598fd0701c4930fc1030200892d00060a010301008104000b0101050401020100090a010606010303050003030507000c0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block46 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨113,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 451 0x1e1aad7b339f1c3869d25acd9ff9105ebabab9133d98f96b529b6dad2ef2e9aecaffb23f8b7ecb50fb3cee5a905919aa1e30a04c0eb18ec38000502a30105180106000303000a1401090a0102030200060401060003030180a1d085010287cf11fd0303008900001290b883a90792a2b6fd01d397d0e70685bdabe346b2c5cd089ed099a102dfc5b38b0701a6e40ea60302008904d3b0a39f43d8bcc0eb028fa3ddadd174a1cccab502bfecedb79b26e0c498e701f2abe585cd07098fbc25eb6d00062f011aa5ccc2d912e183a5ed0efeded7b729c3c6c0f325e1a1f2bd1e9cd8d5d11abab4879b073feca6648f030200892d000801930101b9bdd3d5559989992386e3fb7fada0c74d9afba901adc0beed7bae99cf0701f49b11d124000661010cb7a4d9bb02d79dd2b707c1cad2f5118af7cde902c0c3c6a70c959dc7a310ffcac7e107019ac00e8303020089028bc0fbfe9d01b0f2b2a5810183cb8db8b301cbf0e5e8df019ec9c0fc9143faf7a2f516d3d2b6a70708b9c2258e030200895f00083f0103037b96e1eb709af0a708b7f0c501ac8ea9f944abaa9739afb8d3019696c6f10701e5cb11a7030200892a00060d010103008103030607001c0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block47 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 87 0x303030304000614010301000a5601064001051901030302b702ae00825dd59b011cab08860303008903030317000a010109080101030081020306000303050b0005070103030200060a010102008104001b0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block48 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block47 (.nil))
      15 269 0x20302030600020306000cc2f9f512bbddf915b88ffb0cf9adbf0ff5dfc115eec3c518eaf5c70765bf0ed4030200890030000704010601000e7301de02b5008229d7ab86ed5ea6eaee9178cecae1e30296bd8a97cf02b0e4ea8ba102e5b4a9f2c502ffdc89e697071fa6089d3100117301b702a5008203d3a98ba10101db8e15e3030312000a019001054f01054c01064001054201cf02b100820387e38baf9702cdddf1fdc302b0dba5a4d90182cbd98fdd65c98cb6f32bc3f3859f0ec1a6acb5071e9808923100083e01063a01030302ab02a100827ede86a1019bdc9ad506aefec4ef0785f9828b028fd4eca502acd380d907bff5aaf30701d3a815c4030200890303033700180101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block49 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block48 (.nil))
      16 174 0x3030200147b0105c0c9acffb904fccc9ad9cd6f94aec6d706fa8fbdd59302ecd7d1c29d02a8dabf9cb105f2959989bb071be6079e2e00127b01082501050100056b010501000504010203060009fed1cf017af50fda0303008900120007040106000200063f0106380101a7e5cdcdb7089381cac0e307b8a8b3aab9039891a8a4bd02bdb8918e93018885e2e1bf2daccbcb950717d806fd03020089030303350007070103030200170101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block50 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block49 (.nil))
      12 277 0x30305000303060700075601066001083a01258fd7d89d05d3a58a97810184cfe0f6b302c3cff3b2df059adaccd29103a38ffcd0f505fa9ad5f0a7071ee607b62e000651011001c601060003030505000801bc010501b001030304a402d9008201fff7a7028ccc930292f6c902b8f58d02bf9fc302cbf4af02d29ee5072c8408fa29000a77011387ecbeeceb0ac1e2a68da711a3d1eeadc50ddb9ccdaef914bd8c95cf9707e9e9cfbf0bf781fcefd306e9d9b1efdd12d8f1c58ff10dcbc8fa8ffb0a1e8107b20302008902de88db9104bee7bd850199ddcdff06bbf9f3db0396f084d504f7cee6c901d2c4f7c30702b4a217d803020089030303007500060601000000000303030303000303050d000c0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block51 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block50 (.nil))
      13 487 0x30352b3e2df24d896ab0deab09102c984ccf502b296e6db0284bb9aa701edcdb48d0717b606842700060180010601c0010502850105040102030603000d01fd0105b902fe00820291e1df0137fb09cd0f000a01fd010790eff9979107bfd3b1e98507d7858e91ff08e3afb887db08fae194b0d50fcd82f4bccd09a9c4cd82c90fe4b4d0e5c709c0f6a9abc30ffbe6ad8ec10a269107f64100073a019e02a6008202e5f6c0f9a3049ed6efe8bf02d79e93b08d02b9edb89de172b4dbe5af02ab958ad4cb63dcae9c99070387dd19b40302008937001201d20155adecd1df4dac90d5a13da8d8dca531e999bcc521e5e1c3c919e485c78b5eb5de849756b48287d946b0ca8edd3eaeee929f0a18a206a937001001d2010501c601057f01030304ee02f1008201d38ba30131f809a9030300891500065e010ea0fea2828d6bca8492b104a79af1fac304e0aa8babaf089bfaf993c106879fb8b3d90f939cd4e3e509c2f0a69beb12ceedc2cbf70cfec19483fd0a228307d94000065d0102f1029e0082030305fd02d900820e00064f01030100054f0103030000000030b1bfa7a31887a48bdd638fa198d1518188abf120acd1f4e50882b6d99f6dbdfabbfb5593dfa0b524bfa8e9a90c958dcde30a15d30692030200890303030303000303054a000c0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block52 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block51 (.nil))
      14 410 0x3030200084b0101f281d0d9d949dab6daa74ab0d996c34fe2ecf8a350b98fb4bf01f9b6cbf08d01fbb9b3a4e1539299a5af53e8bbe1cb01fce5f89d990a13da053a000702e60105010007040106000200050b01075e0108400173f489928904d1e9afe4dd03b7cfe78e8702acdeeb86830192c5a2afad04f0bac9828103d6a180abab072bb7088b2e00080294010601000f01c50102030303060500070280010801f4010601a70105ce038400827af599013d9709e003030089120008018b010d9fadf2e8f70380ed8892a310c18f9cc6f904b58fa6a2fd11f5b1bad7d30b8bdbc8f39b07d6f0d080ff05fcbb93c7f102c7d09ad5d56d9ade9cc70a2a8e08864000073b01c902ab008202fa9082f5f569f8eaa4b904a9bf85dbdb02c0cba3c7a701b8bfd79ec903effaa6ad8d02e7eeda84af0703b0ce19e6030200893800064f01030100054f0103030000000049c89a83994ae4b089e74d9cdc978360dfbd80e36397e98dff64b3ff94cd6bdd83bca16cf999c2ef6fb1c5d08b70cddbd6d90a1ae606b6030200890303030303000303054a000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block52 (.nil))
      16 546 0x602a2010803990105cb03a6008201e39a9ccac101959dd1d3f501e5f284d4cf01eba1d4e8eb4cd0d6f1c501edf9bcf2f94fa8befbd30739b70ace33000b018c0106018e01fdd6f5b7dd0ebc8ba0dcc10bebe9cecef30be997b1bd9f0998f5dfafd105d8c8f1f2e903f8b2bb94b50388a79fe59b01a890e986e73885cdd7cd0a2ba308e13f00073c01d202c5008204a7c79c99c702e9e1d5b3b304aed7e5f0a904bcf8f99ded01ba9da1fae304c489c2f4cf01c1adebd1c50703bcc41c89350007510113029a013dcf98e3d341ceb3ffad49cceab6e129e5b79e8131e3edd5b535e388f18f4ddeac97ab51ddc7b38559dbfdeab95ddb9986930a25b706fe030200893b000601850108670104bbcae905d285e707cbaacd0302f5d017ce030300890000000026e498aba4a10888edbcb1df4ac889fdd1db5eeaa58bbdbb21b3cfadd8b702d8a4bee5f54aa087e3c0e92bc4dcf4cea76e83f9b5eea34fa8cec6fbe10a19c605f0030200895f000501bb01070401060100050801065401030302000846017893e2c0f302eea3dfcccf03e9abde92bd04838f82d5d104fe97819bbf01abdaabc79b02a6e2aa8d89072bee08c02e0006630102bb028800820600065b01030100075b01030302000652010ac0e8f6ffe964fda6a4e29707b6b488d0f352bee98ec8d37e97edaea2af4fb4b4a099dd499fcac3bbf11abc91b5b39f469595d58cfb17b1dcc784a90a178105d603020089030306000303054c000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block54 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block53 (.nil))
      14 487 0xf01ff01ad03b7008201ccaf8f0138960b8303030089120008018b0102ce89e7dfe101d7b5b2a29508c1eb9a83af05ddedf9cacb0cc8a3e1abe50bf9969382dd0bd1cfabee9904988bf5e3f703f0c58ecfb30b82c1ddc5910a29a1098d4100073a01c002d2008204b4bbeaa993038ab0aa81ef02b5aac9ee9d02fed9f0d8b102a9d490c4df7fc8d09dbb2ac2f089e90703a7ec1d9633001a02a00106fc94af02ded4ecf102c8b382b50196a4aed5018082c49974f1cefb328c8fc726fb9aa910d9afed05c8bacf0a2afd07a131001002a60108029a010601cb0105b503ae008234f9f2c1ff3e97ccd2cb42e6b9daf15ebfc88cd5638eb594fb6cac8fa5c770fafcaded0738f40ae82e00100189010c8bcaa48ae36087ea87ff02d4f4c296cd0e9280d2eea171d1c0dcef03b88d8bc5d704dbaaf0fa8b05acf9e3d4a506d097c988d907a1e6bbe2f30a2ad508f63f00073a01cb02cb008201bddebb85f960e3e9928d02d68fb488973f9fbeacd302b4cb89a2dd01d7d0b7aef103ccfc82a4fb0703b6ad1ccd03020089370006530103010007530103030200064a0112c4bdd1ed3cc2eb8f9334a4f983df4ed0b5aebf46b2c3a38b1496a3dab157d79abe9525bafaf5bb1d9d88ea87479bb6a7ad0a27e8078f030200890303030303000303054400080101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block55 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block54 (.nil))
      15 229 0x1501b201e9c289d8bf01dbed9bc38b03efcda8c8b103c6cede889501a599e2edbb0197c4f4d88703aba581ddad07268809c72e001601b0010701a8010d01b001058c98b8e101a697a9c7069496abdb01b98a8aff0a88bcef02c187fdf904d183e3ed6b82d4d305d981d6e701f380c7cd0a2ae907873500065101050100070401060100050801064d0103030200083f0101d18d8e8c9b02fef2b89c9701a2d1a7b49545d9da848903cfe094fc87179df3ac8303a1a4aea4810728ee09940302008903320007180103010007180103030200060f0102030303060003030509000c0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block56 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block46 (.cons rankEightThird11component_25Block55 (.nil)))
      14 548 0x501e3010904a901048d03df008201b2bca7012af60c82030311000a770107fec683cdc90489caeef69d028f8da4cac702d4ecd6c4c35aaf8c98ed0ab1839989a5098a84e7c1c108b6c5ceddcf078fc79d95eb06bc8884b1f90a22ad09f640000502b601eea585cb1b87ed87048399a0e503dba1d79902f1d38af7019eb5f2b334e7a6910702e0f31fe72600074b010701da01087a013c98f8a701bfd3d2d9019be2d3bd01a7c18ddd0183d08ec102878ae8f3019bb7eb9f029ef2c5d101fb81c6b553d5ece70a2eb007f5350006390103030303000502cc010602be010195ea84cf018787c7db1bb3d6a101b7d1c5c54bfdd48b3d9b9797019a8ccbdd0725c209892500064a0106570110e191a4c53787c5cadb0183d4ae978771da98bb9f01bea78187cb01e4cdb5ade1018f83c1f3c101b5a9f699d70281f6dee68302a89d938c990a2b8207be0302008942000701d301050401020306000005000501c501020319bae8e92cfe9abd36dff3a732b698a33c97f18d10e7b2e11ac98bcb0735d507b40302008901b29bdddf4f80f5ab1db3c1917cf7a3f54ba9efdb01acd995a77b8be18d0702f7d313cd4b0006310103030cc781e1b702c596c4e30da19cf6b90ed5d3a0bd09d4ddd2930fafeeb5bf0aaef8e795070cffcc29a12b00062f011ef08aea8109f5dfe1b51881ebfd8f0aa5aea3ab18b1babf8503b78fb6b911c39bd293075afd956d95030200892d00060601000000030005040103030500000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block57 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 157 0x303020008760157b0b1f593738097bdef32c9c1a29d0185b8f1fcb145829be0df60d281a9bb209bab8de907128b04f8030200892d000e4b0104ced0e19b08938df59709f5acbf9506a4ad97890886cbe1870bcb88f5830dada7bf81071fe28b48ea030200892d00061201050101030700030305000c2701030301d1020100000303070001e89ba5990106f6a722ce0303008903031d000d0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block58 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 239 0x1c902141f3c01493131754a101f020c050200000303030318000801010630010196f389cd03e8d9aff175aeeb8332a6adef01db99c18110e28fa501b9d5a2b7070a95dc28db26000501a80105110115100d01b34952141c530e0a0000000303080001070081000001c50201000001c12100080a0101b902010000030307090009010106670101e9d6a7f701e1b2dda301dda0f7f901c4b697fd01c0a4b2d301b880e7ff01b3ef82d50706d5ff20fd0302008901dedc959cfb0380e7ba93f71af4fd8fb54a9edcb4a9019ba4aeefe702bdafd3e6e3038eb5a6a2a1070897bda6039d9a030200896100050101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block59 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 316 0x30303030107008101f702010c000801cf012ad4a0e0ad3ad686b5d142d6f9a0a372dcaaa08f7add9d8ae1018adf82e0850192dff5cad70712e30584030200892e001201a30104c3e5e0a508b793a4a903c2f9e7ab01c1a1f5b70aa8e8f6b940b5fcbd09a7fcfdbf0721e5894a9b030200892c00086f0102f75f01b225476c5b0703055d120c0000003b024b13256c072801a8180e5248170101102400093b0101e502285b254e1c011910060e0b4830610e0501e30227163f0c0808677701880910090c05040027000506010700030304000c6c01062001053c0e0907310f14344948303a270e0f00050c0108000107008100000000030301df0401000001db020100000303070001d3ccf19d01d08ea48151808db346c4a5df01c293ef9101bed5a1f53fc78ba70707989623a20302008903034800110101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block60 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block57 (.nil))
      13 293 0x3030303000000000800073301ceac8bf301d9a7f3cf01dee5e7bd01ffd99ed102859792bf029092fa9b0295d0ee890709c7e327fa28000a01f90101b90201000006000b7301d1d796f701f4bbf8a3548898f901bcb6bcfd1c82ddd33ee7beff0281ffffd5070685a71fe10302008902c8918fd9c502fce29cb4c903978ae2e28b6db0aff3970187d8f6a0d901bcaa82fbdd01d6d2c9a99f0707d8e0db0395c35a000a500105010103070200070b010107008100000000080008340102cdc9ccc701ccf08cb302e2cae1a9038ccd8aed7698f5e303a1ce9fcf018b9a8ac50701a0ca0edd28000634010c3201579ebcbf4aa8978b43ed84b11d8a949516cf81bb09d8dc87039dc9ad070190cf0e9c03020089000000290005040103030603000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block61 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 148 0x1cb020100004106102542113d0190241f2b2002010e000000563a04511a01c1113503010a25000a2f01c1022d120d0d2f019e19140c010a050f00052101065e0114680101c9020300053301c8040200000123354403192f0901280a1000051d010800601f48531801830d1612010a0e000d2c01030301bf0401000700090c010608010080030307000303070900120101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block62 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 261 0x30301df0201000058201258081e095867704602181701011019000801a401d302010000050005010103010012010106330102e8a9d4af02fff898bb038bdfbac103d2cb86e503deb2a8eb03f680ecf70481e88efd070afd9529c129000801b001030301db0400050601cf0201000001cb02010900061b0101c30242017f340519018e01301c131304030e0502000003030700030303030720001101010663010185a5a4ff01cdde99cb4094c3f10299bfa1d5018bf5cbfb01d4aec0c746e4eaed0707bebf22a4030200896b9ea291e91ce5a0f7bd039beba6aaa701b0c0a2dba30189a3e28e8d3aeae0f3e113cea0a6cb0708eadcb903a5aa030200895d00050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block63 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 270 0x6500102810201920813421c554c0194484107010c0502000001f3024b4f02070901a718300f090d3901020e0501f102043330291c1c2c030544018e4007030e0501ef02050043000506010700030304001401d00101fd020c070d24018e061305018b132d0601020e05021600052e01ef0201000005000a019c01251e4d0c1329250b1447410603020101101100062501082b01fb04010000130e01887a01a4016a01b6040d07010c1500070e010800010700810600065301030301ed0401000001e70201ab16112c1201e83e0a771a0a0502000003030700019b8d949f2ae4e1eb01e3ebc8d101848db1b54bf9989b01ccebe5e70194d7cccd0707bcde23fa0302008903034d00130101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block64 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block62 (.cons rankEightThird11component_25Block61 (.cons rankEightThird11component_25Block63 (.nil))))
      15 217 0x5010103080001060081000000000297027c2526384a0e08506e0101010c05029502030000030308000000028702012c000801a8014bfcbad6cf5699faefdb5ba8dafca17a819bc7c57f8ffbd48b0189adbbed97018ebc9bf9dd0713c3059103020089030330000a01010a37010297a9b3f70b92c6f1a30983d0c3f909c394cbfd07b49e9ed30396b1c3ff0187bb96d50724bce44bd6030200892d00083c01030301cd0201000001c3024d350c0b690b133030310a0501c1021f20411f3d1a440e0e010a0504002800070601030303030705001a0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block65 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],131,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block64 (.cons rankEightThird11component_25Block60 (.cons rankEightThird11component_25Block59 (.cons rankEightThird11component_25Block58 (.nil)))))
      21 264 0x30321c8d5e938c5e8bd21ddcba72287b6a30b9f998d229cabe10bb48ecb072f89078c0302008901c68491df64a4a3ab01b7ac85910199fbebf501ed83cddb018ba3dfa701deabc18d0702c9c512e34f0006310103030f8cbdcdb70ee28fc0e306839eeab9058494c4bd0db8d78e930d8ea981bf04afb8ab95070bb3b527c22b00062f0127dbc2de8126dbf0a5b5269c87898f239d8fdfab22dda6c38521ddd48ab9219deaee93074fe7f568c80302008900002f000567010604010618010b1601030100090a01020302000604010600030301bb06000b16010a1401b902010000030307000c210101b7020005080101b60402000003030080030307000303071100240101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block66 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 121 0x14018301052e019d040100007019240841018f481522071c0f02020e00001700062801092401028b0200000303028a04020000150c1e01b5272f012a04030a19000508010800000300064001fb01000f4001053401180a010606010a1601030301cb0401000003030080030307000303071300280101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block67 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨127,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 128 0x1a018101080100062f01a30201000007202412012f2530410701cb070c0000000246241020026807376c243611020e2500096401028f022006251a142e07282441240d0c05028d020300000107008101ff022e0112180190010520221206240b020e0502003100180601070c0101cd0201000003030303070b00300101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block68 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 146 0x303020018018d0122030153582d01ef49080a00084e0105460102a5040100000291020206282803154d1b40183010060101011005028f02350a2e2a292705051e720a05028d0205000052394b0a082d06541d1231240d3802021000000003030800000002810208173f0a2e1e3a0a562805040c0502005d00180601070c0101cf0201000003030303070b00320101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block69 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,true⟩,⟨127,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 164 0xf0a01077501056501c30201000002ab0700065f01080100057101052e01970245450c08332e01201f420a05029502030000018336677d470214023118304205020e2400096a01028f021f14124e097a33740130180e061605021005028d02031900060a0102810201000006001006010303020005140107008101dd0201000001d9020100000303070001d50233080e68171b2d640b0110010c050225002f0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block70 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 159 0x3030200110601053901070002cd02018b0c152942560e60181105030c0502cb02030000030302b302010000029f02045c019121340b206f2a370a0502000035000901010301e102601e0523101f01901818180b1f021705011005020000030301db020120002c01010631010182c5e3c702f2c7a5b334f486a902cfa4cbed11d1ace30281d2eecf02f9d3cfc5070fd2a72da2030200892b00050101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block71 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,1,true⟩,⟨127,1,true⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 195 0x180a010701000501990103030303080003030800097701910100053c01039004020000403b065944021901b13e190a0000007709195b0c0d23111c130f020c220009470108010009370102ed020300053601ec040200006d06354213066732022a640822030e000000143b292332482a020836103e01020e26000d4b01030302cf0401000002c3020100000303070001abb5c6b73fa2ade36ee0e1b901c0c797bd24f5cb930183f2b2bf01b3b0e6950708f1c5279a0302008903033e001b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block72 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 110 0x3030200110601096c0174390801ae12604818252315030355040201021214000c2801a10100064001a0040200002c5646421a7d1a2d01bf01104e02010e1500090101051501f90401000400091b0102db020005080102da04020005000506010700030303030600210101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block73 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨31,2,false⟩,⟨103,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 169 0x303030304001106010646010616010300810300091801df01000618010a1601071201ab0100061201010600810000060005080185040100000303030307003e9287cfe75089c8eed35985a9be8914dbad9acd1dd78dea832fcecf88ef38caafd8a507179b05cc030200890303390016010108340103f4e7a5cf098c92cadb49b79da10581888cc507ccdddf8b01d5d8849704a1add6dd0733fce852c1030200892c00070101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block74 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨31,1,true⟩,⟨103,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block68 (.cons rankEightThird11component_25Block67 (.cons rankEightThird11component_25Block66 (.cons rankEightThird11component_25Block70 (.cons rankEightThird11component_25Block69 (.nil))))))
      19 223 0xe06010a01ec0102c90200050601b102010000029d02435c761f161f0e49020b0b030c05029b02293b1b1c090c54130190303016150103021005029902050031000501ad010b01010f01a70101bdb8e0ef02d9e1aefb44a9b68101b5d780a50283eba7ab3cc7d5b7018adbfcbd070cd7f528e2030200892b00060601064e0103eb0401000006000a54010184b3b38e91028eea8f8c8502d485bd8aff2c919184db71acbf83d501fbe39b81c902c0fec980c3070ccb9db603cbb6030200893400081d01030300800303070008000606010303070003030707000e0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block75 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 216 0x228885c752bbeab303cafda92ddbccad45f5bee30f9ec48f27b8b6c50740c40cd20302008903030000030302ed98ee94fd09a9bbe89ae107d4d3c2f5d307bdd5a7e6ff05e8ed82c1f12b90e4cb8902bf9cb7f7d508bc9c83f5fb6ab492d2c706e7b3ded0ed0a19fd08820302008901baad96df0cbfdda6ab1282b5ae910d939cdcf512d5f4e4db1ddba4f4a7239dfcfc8d07029de51acd03020089019b000c4a010601010300010400810600061b010613015fa1d48d0136e00c97030300890d000501010b0a0103030300000003030609001e0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block76 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block75 (.nil))
      15 524 0x503cc0105018d015cb69d02e9cd8172a8b3019e8cdf02a4d89101b3fef502bacaa70720b508bb1f000803e4010303049b8acbcb0680cdeb87029ed8bae507cfa2999903edace8f705d2f088b301f0fad8910701e2f516b3030200892995e0bfb92c84aa99cd15a1fb86d71dedd89593078ba9829d09f9f2dcb123caebc9bb0713c08d4aa458000c01fa010801f2013e96a5e9318283e75bb9f6cd034d9c0da50303008915000601d90103030883a5cf0795eadb029e9da108d7ccc503dfff8b0697cd9302f2c497019fffd906fcd6dd05aa929f0a1f8b08b70302008912aedbbde519e9e2d5e91dc7a6a1eb11c9e5e9f715a7a9b5f91ce2b0cdfd20bff499ff0702d5fd1bfd03020089600006710107d8cba7a90ef381aafd12c09cace70bfa82b7e30fc79db9cd0afcadbc8516e1d3bda10ec9c8bdef1aaeeebf8b1296e3bfd90a01d9cf16a8030200891bf0e0b0c32da1c2d8df05c6cbeced09a5cae5c111fdfbf9cf23aedea1eb2c878fb5f90712d9ef4a830302008969000608010303020006018a011d9d929312c8e8af0d9ed3bd42d9e5f13dafd0ff19e4dac732dba79b14bac5d52db192a90f90b0e30a52ec0e8c03020089003200050a01070c010306000300060101030002b59cb9f4d3019bded9a3af029ed3ae9add01f1c196e6f102f4b5ebde9f01daf88b8cfb02ddece084a9071abd08860302008903030300010400813d00190101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block77 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block76 (.nil))
      14 640 0x2030203060002070005450101fad2a9c30cabc5e5df11c3ffc3ed0cd4ab88c111ece4e6cf06e1c581b70a9cc0eaeb0bf9fedfc50fb4fac8f91192b8bdd30a6fac0fad37000701f901070401060003035fad9ac111a3ebf55693d4cf43e0c8eb1cdbf1c554ca92bd3ac782f92dc5bb9713c2abd306c0e3f10a55a60dcb31000c01fb0106b7ffc5089093cb08bbb1990302f9e01ccb03030089000061ac908dc903eecf9db69d05b5a0e48ac720b9b084c301e78af6d8ed04f4ae8481c106baffcad5eb0719d607ba0302008913bfcca1fd17cd90fbe10c95aba8d318bdf9b5ff0d8693e2f118e3c6f4891193d8bcd50dabe1a0fb05dbf2e9c701f3fbcded0a01f0b116e70302008918ea8ef5df1ff482d1ab23b8fcbf9108a3afd1f50be8a9bfdb12f29d9ba716b797898d0714d4a24bd201ae000c02c6010802be010b98ccd33ed1c3af219bb2dd4da0fef12feaee9f5290e88763a3e4fb34dad7b545edd4a917a4c6e30a52a10db803020089310006028901030302c7b5c10394b2f507efc9cf6d91eb05c8a8c505fbd1bd0695a5f901edb89702878cd306c8cef10a218f08c303020089159f9cfccb0890cd908701c9a599e51dc0f3d49916f9cbddf709eafbf1b303a3d3fb910702eca71ca35b000801a00102fea4e9deeb01ffc2f887a701c091ff9bc505f6cc95b4f905b79b9cc99704b8b9aaf1d303f988b285f10718e107af030200890ddc8ae6c716f5e4c4b30dddfeb3a90de1e5cced04c9ffbbe313f3c7faab0de3d999cf0adbe1e9a104cbf388c501c3fbd8970a01e7ea16c7030200891adeb2e88d1fded3f0b10a8590b4c31985f3cdaf03acb091c108acd199e52386b5ddf70713f6954ae903020089019c0006080103030200130101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block78 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block77 (.nil))
      16 388 0x303020012028a01030301b5b0fb0182b7f768fbb5029590a901fbd3e701c8dae301af9ea1072ce0099722000601cc01028701fb00820303060900076201058ca6d6dd07c9b887c104ec98dff304abfcf29f01ceddcad1048beefbb501aecfd3e70702b9a518a40302008922d191b9ff2a86c8d2cb15c7d09ef12be7f5e8d517a8fdb4fb1edeb4cdc70a9fbc99ed071af69950c656001001e5010203028401fa008203030a000901db01064e01050401020306001ca9ab932faeb1af38f0f4bd33a1f1f13ce4b4ff34c8b287118ba5fb3e8af5951acde98908efa3830a0186ed10ba030234000525010501850106010005018b010303030303050005770101c7e1cf01269108ed030300890d00066c0102b1f0d1d306929fa4af03e0c3cddd06bde9c5f1048c8def9f07ecbcc1fb05bae0eba907028afd17b50302008910e1f782912ce0e2908522c6c3d6ff15dcb580db0bc296c7d527c181d5c91da6e39cc30716f8df4dd60302008900005c0006060100000000030303000303060b00140101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block79 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block78 (.nil))
      12 568 0x3030200050e010704010601000604b3010701fe01029ef6b895e701d2d9938cd314eaff98895fd292dccd01d1a381c883018585dcbeef01f6d6cbaaa50731cb09b503020089030303000ec791970104a1c01f9e03030089430006620104a196f8d107a0fbd8c504feb888bf06b8faa89b0496b6d89507969bb88904f3d7e8830702db9118f529000501b901dbd8aefb198ae8cdf70688dcddb525968dbaa9129481c9e71cc391e8e309c185f8a1071deac152d303022a0011029a01a602810082030307000602ea010601000502800132fadda338f6dcbf3bf4dc8d4de8d9e150e6d9af36aee69756e2d8cb39ace5e559e0d8993caae5b30a78800ee303022f000602ab010502a701d286b1019ae1a503d2a6df03d2e7bb068aacf50283aeed03d387e904baf4a7068acda306f2b9e10a30a809b0030200890e9cf281010493ba1f8d3a000801800104a388bfe4bb75f2bfa1b705aecbc09ff501b6adbff6e905ef86c0f5a702c1f0c0b2a36ba5c090e107248f088d0302008902f7f0acd713b38cb98304e8e4bf9908cacce49d10e89aeab31497dbc7fb0abbc0f6df05cdb3ce9112d98efcf50deb81d4a70a02d29918e7030200891794f4de87011d889652a5030300897c00066f010667010203029c0280008201d7df9bf4ed0487c3d682d324b68cad9f0496a3b6c5ff3395ecf0cb02e2faa6feb1049dd3a6e7d502ac8cc1fcfb02eaaa97a08778e3b2b5ad0a4caf0be50302008932909db30112bfb141d203030089000003030300030303030363000c0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block80 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block79 (.nil))
      11 522 0x3031da98f9506a4ded94ef096bb09e3858752aebce926fcacc13baa8cad1bba94a32fe7f48f0ff7fc850a78f30fb20302008933000606010602b90105d2b9b70487dce306d0feb901f0e8bd04ba8a9305d281db02efadbf01be83b105b8cf950487a5870a36e409e2030200891180b4e7fb06f18b9af701e9b6b4b516e2bdcda911dae8e6e707cbbf99e302c3eab3a107568c0c9f03020089018ea0d1d7dd0185dde9fcc102aaf7e1aef30291afaa9d9f63d2cb8fd15b8fe3b4b50280a9dae6e70704dad420b3018b000573010702ba0104f3a7a783bd03fbd0fdaba156e783df9303c1e1d096bf1cf7d6cab104f79ef6b29501d2b4fce6870728fa08b90302008903033bd8f2810eb58fc9b52eb6f58f13f2fbab0790cea78502b4d08bfd06d0feb909b1abb7d70783acaa9310ae86e3b10a02ffc119ec6700062f0128eaf9e68b22e4cba7c71fe1b488a50dcea8ccd90acb91adb704c4e2eef301c1cbcfd10720facc55dd030200892d00060199010601910166a9f7ad3fe3b5d372c2929f0988f6ff3be7d3cb15a191f12dd1c7d5078b85fb39e9e2c713a3a0ed0a1697069b030200896798baee9b02ad8a99a2e501c299a5c4f902d8bae8e49901edc9f586ad03b3bbd3baf772e8f8a1b302b8dad6d5fd01cde9e2f8910393dbc1acdb0a56cc0ca4030200893dbdfc850114fcc744b1030300890000030303000303030303018d00060101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block81 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block80 (.nil))
      13 543 0x3030ac2d1a709e0b789079c868303029adc14fb140006019801020303e5029a008208000704810105040102030600030324c6d1b90ac8b3cd259fb4d726d0fb9341a7fc9d2ffebdd527a9deb14ad5bedf4280dfbb16809fe90a76dd0fed33000a03b6010601f60101f8878304dac19f02f5bead04f0ad81038baa8f04f7d0f705ede4ab0392ce850488e1b901adcb930a37cc0a87030200890a9caff30104e3c921ae03033d000801ad0104c6fedfc48104a389bfc3b504918eefc38f03a5af8fc1ab0393b4bfc18502efbf9fc0b902ddc4cfc093072bb608d92f000601f401028501f000820f9dccf1950ae2d3c8d912badaf4bb0589eefb870ce1f6a6e909e5a5b6c108a6fcfead11bdace2a30fff84aa8f05aaac8e850a0396d11ace3e0008300110e4dddce717a1d79fd302a6c0818915ddacc9cd6295ab83079f8eedef22d79fcfa50722f8fd58a3030200892c000801cb010601c10166f995b14dc1dbcf1ad2e88b6691cbeb33a2d8a719eb9ec572b9c3f959828a97269396d30cdbdcf10a18ee06b30302008901fb818b86b76ffbd8c4c902b48bafe6ed03c6b9b5878d01b0aed083b125a99dc1c30197bde782af0cb8b4c0c101d0c88be2e545c2d9a0f70a61850cd203020089030304a2e08ba938d5b9d5d709dbabbab30db99d98932aaeefd4ef12f1e8c79d1de2ffa5b106a5f897df239bcad4bb0bdec3c6e90a17c0a946b5030200890000000003030300030303030301bd00080101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block82 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block81 (.nil))
      13 562 0x5019d010901db017ca9f10135e20aa2030300890dddccdb0104cfbf228716000901e4010504990105eea5ebed61bcd79104c7c88ce301fa8ccecf05e09884a153aeefc504b9baa5970703a0991b95270008310119ccd8a2af2492f3bebb29b6818cc118d5aae0e51df8b8aeeb28bed3caf72de1e198fd0724b4aa5a8d29000e02a10105760103030303000603a3010601000537012195e18f49eedc9b119fd1e13eaefb8505dff0cb20f0c2d32eb8ebd7359d809942e5a99d49c9bddf0a759d108c0302008931000606010601d00105f0d7c105cfa98f01efe3850337f10a9b030300890ca784a50104e6e021f0030321000801a30102839792b38747a1baf301c9caf1eee956b2b0e6ad029fb6819aa31ce690a28f01e5e9e0d685072ce308ea03020089030308f0819b93108eaa9bef3eccdc9d02fad5deb106c9ea9edf04feb4f4c70de8939fbb08cdc9b4f511b7a7dfe90c9cddf5a30a03a3a31b83680008310129f1abaad10ffb86b2c51b99c7f6bf2e9da98e9b0988c2d2951fc5c5da892ae4879e830724848559d1030200892d0008019d010601930172b1ecd750a2faa90c8595cd338edfed63efab9141e0b8e35f83eacf3cf4f8a16dd5c3c54bc6d1970a1bba06c00302008902d08e8ad58102d3f5f8d6ff02dbc5d4dafb0398c3b4fadb03a09390fed703a3faff80d503baea938cc903bed2818ec703c6a1dd92c303ca89cb94c10a6b950ceb0302008930eac3df0119faa447c0030300890000030303000303030303018f00080101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block83 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block82 (.nil))
      15 439 0x30304f0b296a101ca8abad506f1b494ef03f8faca8b02a5e6dca502b58bb79d05f9fcc8d961f7c9b704a6e8daf30689a1a3d10a1f8a07ba030200893c000801f6013bddd4d0cf74eef9b6b162fab1a9f557ed829e9545f8ba91d97f89def7bb49ac86d2870182bdabb7e970c8e3abad25c2f6b98f0a1a9705f938000a01f8010001000902c3010801e80106490101b498a6dfc901aad3b3909d01a5f0f9a8c70189a29ebac30184bfe4d2ed7afaf183c17698b79beb0735830ae50302008931000601ab0103af02db00820303060900094d010caea78307de92ed06e7dbcf030395ee1cc50303008927969fdef51a99c9a1b913db9e82db1d98c2caa716da97abc909ddc0ee8d039f95cfaf0722f0c45ed603020089430005010105520106019e0111fddef887018bceaf8ef9639de0ecdd3beaddaafd13ba8f88e1018d8adf9fd313f8f4b8ff018dc9c4cff16598f6add55180cf9cc70a17ca05df3a00094d0107510103030200084501029df8b6974ee0d8e90cf3c68d01b78f80ad75a1edd10282ccb8a33d85808f01caafcae10188c2b8850295ed82d70a149705be0302008903030303033c0005040103030603000e0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block84 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 536 0x3edb7c1015ed011ec030300890d000702d4010504880106e104a2008239f0c1c39945d08990ad14d0eafef737efc1e6b306f0a3d4fd33a4d4d8b512cfeba29102a5b6c6ff4faed180db3f849ca5c90a2fa80ba93d0008600104ae928e9507a0d0c9d912a1b9a7bb07e9e1da8712eacab7e902cdf5f3ad0dceded18f074cc80e990302008977f8eaa39327b4c183ef01a8cdd7d49d0289f7b2b6b13899f2c6df02bacc9fe7bb68eedff7e9070497fa25c858000c01a101028ec5b68bb30196dfc5b98f5aeccd8ffd028dc59db99101d1d2a58fff59ecb4bddb1df9bc94c90727fd09e50302008904cde8d6af069fcd82bb0788bf98c10bfdec9ce50ce6deb2eb0df2cbfaf30eb8c2def70edbbe90f90fa1b4f4fd0fc4b0a6ff0a02f6b11dfb03020089258085b685089bbd9b891282ed8dcb1cbbe4bcd726a394af9909becc949d13a5fc86df072096a563b10195000601b8010801b6010601ae01778c8301cbb0bd02f3f9b101c486d102eccfc543e5bf01c0b1db0294d6954090c90194b5830a28e5079a0302008902f9b9eafd01f59ff1bb03b9f5c9ff01aafcdfff02efd2b8c301ebb8bf8102ecaffd8501e89683c303acebdc8702a8d1e2c50a0196820e9e0302008903032d85b2e8ab0591b5aad501999b87a92dc7a9c4c929cf8fa19d01db91e3c741e2a3d1c319eea693ed15f68bf0c139f1ef8aeb0a24aad44fa40302008901a800050101000303030003030303030000000d00
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block85 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block84 (.cons rankEightThird11component_25Block83 (.nil)))
      15 439 0x303089ba5e52dc6dde9409cb9eb2e8ec1f740e49df92ea6b8d12587c5fd40fc94d337dda1ff12c9e0d50a64fe11c20302008933000606010601f60101dee98b039a95e504c4f1f70332ed0b8e0303008905e1c2b3ab12efdc85e70fc0e3ef850f939ce6b90be4a4cfd70586b4a29301d7bc8bb1074ff40df7030200892ae0b2e7ad029fbcfea8d146f4cdc9a37f9d838d8f01f9cba8ede1019bb19def850295dfc3cfd70704afb124ee6e000c7a0140d3818f8d0492ebe0c3b103e4d7a0bdc301cfdca09aaf01a1c7e094c1459ee088e5178aa082f7072a8909ce030200890c97dfcd0acff8c307e2fdc1030389fc1db40303008918adb3d3bb09feea9cb702e7c5c0f5088f919be977ecc0a722fccb89a31be5a6ade10721eddc61c503020089720008019301080189011ddbe0fd5286fc8357ead28f2395a2ef28f8f8fb5da494810bdcb6a54087d1ab45eba7b717a3e2bd0a26ac07890302008902ae80f6eb03bfaae3c50283b3db8901bfdbbcf903e4b4bd01958ea1973ff3e9d301d19dd6ad15a6cdf101a6d0bacb0a0195d80dfc030200894c93c2d50124a0b44de70303008900000303030003030303030183000a0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block86 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block85 (.nil))
      15 652 0x501c0010901d70169fd87c2c11f8ef3b3f501c1ad89bccf01a8b7eda0eb018380e399c53892cf8af912dbc583d3072dd30bd02b0006049f0103000eb0c8910103f69226c703030e000a04cb0102b7edd1c74dc9ebb304d399f8a9048f90c5ed0399fed2e301afdaeccf3ac8f9c50702edf11ee1030200892bee82818d01c1989db11cde8babc32ef1c680af19db918ec11fe1cfaae50acb9ab8f7071fb8e26682030256001202ae010203030304000603dd010601000702960107ec05bd008203030309000506010703bd01d8fda703e9938902f0f183032ec20bc60303008907fa8c84c706e3a1fab30697ecf5a902d3aed6ed0287f9d1e3718fc7cf25dac2c507498c0ebd0302008901c085f9dff101d5e79f98e501e0d7f1f59f02a1fbe29ffb02acecb4fcb502c2cddab5a902cdbead91e30703ffd926a6030270000b018501cca996b2d1018ef1dddac501f2ffb3eebf02c5fed3e69b03aa8ca9fa956cd4f1a28901d0e2c7b6830726c709fe030200890b92cc94a50ace97fea90aabfdf3ab08dee1b1b708bcc7a6b9088ef9ed9107f89390bd07ecdfe29307d5f985bf07cac5d7950a02e9851ec70302008929c583bcb5011f83ba65ab030300897c000801cc010801c20170be8101c1d0ff02e3f6fb01bbdedb02de84d740c5d501b8e5c90289f8c73dccc3018edfc10a2ab507ac030200890daec184e72390d9aa994ed589f4fd42c5a3a99d6e89d3f4810183ebec99b30286b8fdf9df029c9b969f9102c7dfc6e9f502ddc1df8fa70a01958b0ec203020089030335eef4f2f907ed8fb68743c985eca30e9a94b68349f68aec9f1bf4a5afad37a8c7a28109a6e1e58f4582d89bab1780f2deb90a248dde50eb0302008901ad00060f0103030300030303030309000a0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block87 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block86 (.nil))
      14 321 0x303030317e007cc00820a000801f3011892b490a74ec6aff6d918b680d3bd509bfb89dd1a8bcbe6c150bfc7ccf35186e0d39f35fec981d151aaad96b536a295c4e70a26c407ca37000548010811010504010201000501ee0106019c01018e82a4a9ed7296aedd9108b488fee36cc8fe88cf02e6d8aaa1019ed3b8cdc534f192ef970727a40c8f2a000701ae0105620102e3bdd4fb03f1bdabf70294be97b576bf9ca903e1be87e727bfdee30392becaa10702c285208a030200892d9d9aa6c904bbf0e39d08a4f081c71f9aebb7c32383ead5ed2ad5e992c12ebee8b0eb071bd6c16ab20302008900005a00080801000100061001030100053c0109400103a3d5f7029887c96aed01edd6ad068dffb10582b18304f4a0cf03e8d2a101d1b5c545e7970a2bf00792030200890303030303330005040103030603000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block88 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨103,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block65 (.cons rankEightThird11component_25Block74 (.cons rankEightThird11component_25Block73 (.cons rankEightThird11component_25Block72 (.cons rankEightThird11component_25Block71 (.nil))))))
      23 125 0x1106010738010530019b04010300050701f5020000030302f40402000002d7020513024850231b017712063c0b020e0502d1020300000303270006510103030200110101112101447655060182322e243e22163e0c010e000012000f1c0105b90401000500050401030307030007010106080103030200050101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block89 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨103,1,false⟩],113,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block88 (.cons rankEightThird11component_25Block87 (.nil)))
      14 705 0x905de018201000805cd010ce80b81008201b6ecf7a10189f2bfd502e4d0a3ef01dde0fd8b03b8bee1a5038bc4a9d90183ec8df3070cb8ca75922f001403ce01219ec2d0bf1bc681c6c11094ffb2c52ebebba2e5238db98ee91db4f884eb37fad890f732a29786f926f194f2fd2198d3e8ff0a27b408e53700060483010604c5010601000502fa010203068188d125a6a1c51bb1e4bf1385899b0990cc9528b5e5891ec1a8830744a0089d0302008901b3d4f9b7509ed8e31ec3c8b97db582bd4bd9f29301aceddfbf7b92cf950703dde2154a000b01b70109ebca9acf07b7e9c3db069df998a10be69bf3c50accabc88b0898caf19706fedac5dd0710c3ea2de82900062f011acf9a9aa90be0c4f9fd04a99aa9e708efde88e301b8b3b8cd23dca1d8a11ca4f7888b0773daec799c030200892d000701c8010504010303060300050e012bdd12810082030308000639011db00add008203db918ad90281f28ded0195a2cfb70bc885d8f30adbb69abd0982979dd10895c7df9b0702d2e829e203020089330006730105cef9b5ad03ec88ced102fad09ba30aaafde78f09b9c5b3e10cbffa99f907d6d4cd850bcec1e6cb06e59c99d70add89b39d0a0286d121a803020089168ea7caef1dcbdee0fb21aabaac8107afb7eea50b8e93b9ab12cbcacfb716aaa69abd0716c9856ec00302008969000801cd010801c30109ee89e948bf9f972bb1c9f32a8c9fd30cfecaaf4bcfdfdd41bedff132f7f59f15ea9ffb07a3b5a90a29a708810302008946b3d88bbf529fac93c169f6d4a3c502a7b195a3e50fc9bad3e91bb58edbeb62bb878bf76ea6db93f90185fe83a3fd0191e9d7abff0a0189d90fea0302008903033a8997c4a12de3e284df1598f785db3491c195bb1bc6d696b70fa1a0d6f511b0c0b1e9058b8af2a738b080cba32c8acb8be10a21ace058930302008901ae00060f0103030300030303030309000c0101000100
      (by decide) ⟨56, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block90 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨101,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 793 0x30100090a01020302000805cb012fa0cfc90dd9fc9d38d5b3c70fe09ac33adbd1ed1994fec108b1d4eb072f9207cd21000502bb019adac4ff6cbfd1cb55b297f167fcc3d550ef89fb22d496c70bc6dced0702c9fe148f220006310103030ed9fffcb103d6aabfa50d8c9880df09f0c889bb04aeddaaf508a2e08de902e0f5afa30701d0e210802b0006330101ef8181b2d7148fb8af8301b9f2c899994fd5d5e69d01f5b8e5d0b31ac79cccdf01c0aaacb6f5070bb5af2aab2d00062f010fae8feee112f492bd9514d793e4af1fa99bcfcb218c9cf6e524d29fc59926b5a0ecb3074ff5cc7081030200892d000601e401000005b4bfbb22c181971280fbb52b99f3a91ad9edc737e6afa327a6a9c1072bd507ba0302008931d4d9bd6aad9fa1388bff9344facabf12d9aab14bb1f0951990d0870702b1d813dd490006600102bcdae0d30faac687af0dfff286dd05fffa82f104d5a6829f01fffe80fb55aa80a90701c1b20fd8030200890185baeeccc567bfaabfc901e28fc2cf8b01889cf6a8970282ed8eb7d901e4f1caaadd4ca5ee8e9f070ac9e429c25a00062f0119c4eb97e30ff7a298ff0b90bdd9cd15cec49da110e7dfddef079a96df8b02b3b29fd9074a84bf6ded29000a01c00103036bd0f08372fd869f76d391ad018cd7d4810190addf8f0197d9f5ab019bb080b907029fb113ae2800065f010ea3daa1ed69bbd5910293d3c6e30a90e2f0cf0bbafae2a10e8faac5c50fb9c2b7970701b5e80fb3030200892de887f8fb12d1eb97f70586dce7b501c6dffaf0a901b994ecbfe7019dfecfdee30190b3c1aea10709f8dc28df5900062f0118ebb08add10e5b18bc120b5e2abf308a3e5ae9f17f496ced10fee97cfb51fbec8efe70745cd856b28000542010601950136e2f489e33bdbb7ab8d45ccbdede13ec1d99ad148b2dfdda54daba2fecf14eb9dde9b19e3e0ffc523d4e7c29928cdaae3c30a02dfec15e738000c44013c9aa5cfab49ffb3bdc50992a580a92cf5aeb0a948bfca8cdd56a4d7faf74ccc80f6c35ab18ee4dd19c480a7c127a98e95db0a02bcef1586030200890303060003030600010300810303064b001c0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block91 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 53 0x30303030500030700070d01120a01030302000501010b0a01030305000000030306000102008100000104008114001f0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block92 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block91 (.nil))
      15 234 0x801a001051a01b902e600826f958f011fda08c203030f00053901060194019002d2008208f0ca879333b5f7ef6299b09d02faee82b103a9d1badf048798abbb04b5fbe3e90701ddf716c5030200893000085301084c010b8298d910d099a505bbc89f16a5ca830b90f8fd10def9c905caa8c30754be0e9e0302008900260007080105000203060500050601050002000608010601010301000b5101030100053b01030302ed02d3008277ce95ef01a7e6fbcbfb2ea39295810188fa9a93a50fb6b0dcab01b6a5de92b73ce1f4dbbd071abf088c03020089030303000000010400814000170101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block93 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],263,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block92 (.nil))
      15 443 0x203020306000203060003cdb0e30171c60fc00303008901030081001c000704010601000e01ad01e802ee008202c6c19b01238208da030310000876010fd3b0baf5e17ae9b3b0950ebf91d5cdaf0c96d48afccb04eab0c799e508fab3dbc0dd0b82b5a5d49901ce9097ddf703d691e1f1b30f92b8b9fb910a1ad907cc0302008901ecc9c4ef08b7c8a2fb07a8cdd2814eedeca508a8e79bab068af1f9b704fbf7a8bd0701f59317846c001201d601010300810303050008000801d4010701ca01d602ea008201b7b3c9de9b02959ae4ca97018ed2e482953d9198ca8902a1c0b3fe8714b0b2ee8301f8dfcea2810721e308ce3200087b0106770101d3dbf0b2b30e8785f7cc8f14a0dafb98fd0ee3cda0a69114fda2a3f2ff0f82baadeee70c8586b2ecdb159c8fb1bbd5129edbb6b9c9068a9ebce8c30a19df07c20302008906edcfd7bd08c1bccfa129cbcb9305a592b2bf068f88eeb107e2f5e69508cceca2870701ecb616e4030200897100105001063f01063801058bde8a818702ddf7bfc0f301c7849aa0e901d99fae80ad42ac88e0a305b094b1c08f0499a18ca08507199a07bb03020089030303350007070103030200150101000100
      (by decide) ⟨131, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block94 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block93 (.nil))
      16 188 0x303020010018501083b0103fc8ae1c1c10393d9befef505e8c4bcddcf03afb0d595eb06849bd2f4c5059beab0b1f901dece9090d30722e5088c2f0018018001082001050100050401020306000f9bacc3010189c310ce030300890303051500065601055201063f010638016dd69deaaf0396b2a1e6bb04aae0a3e4c104d7f2ffb8e505eca181b6eb01c7fbd592f702dca9d790fd071dd307e703020089030303030300380006060100000000030306000303050b00160101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block95 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block94 (.nil))
      12 287 0x3030303050500050401065901066301083b0103e9f6cefac504c7a59389c904f5fcb5918b01a3a7c4fe9701d1fee785d902afadab94dd02de84cd9c9f0726c708a72f000601de010b019301070c010601000701ce010501c201057b01030305ae038f00820285f2f10131a209bc11000a5a0101b6a5e5c7830aaf8c95819f0eebbfacdead06ae88eecd810aeabc86aa8f10e5d5d0d0f7028fadcfc4ab03ce94828e8506cbe0e7a1b9088ac799eb930a25c808a2410005580184fff0970102d8f2198703030c00054901054f0103030000000044f39febcd0fcaeb87b310a6a3e4ff1681e9d1df16dda2afab4ce18ff1914ef3ba89f519cb85a5db1aa6be83a750aaabc58d0a17f306cc030200890303030303000303054a000c0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block96 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block95 (.nil))
      13 624 0x30347d7fbc302bbf3a1df01ebd1e9ed019ee7b0c14ec5f8cf02c2e19eeb01f2bfe6f9071a9b06b1030200892c0007029001aaf6a18fc13a9485b4dbbf0bc8f281f4bb41c7ebf9b99b12fcd8c6d29742e5e7da9e9545a1df9be889758aeeafb48746bfdafccd8376a8ea9099810a13fd05c903020089440005028c01050401020306030010028401dd03ac008267d0c30136e80a9403030f000a029d0106cf9ba9f2d90d83f0ca95ed08c7d294e7b70cb8bfead0f307fca1b5a2bd0281a3c3b9f50eb0f6d5c5d10cf297998bbf09f4d8a0979b08b5f8e3dd890a2d940840000803a201ae02b7008203e0df9be2f702f2ebd094a302bbf1eaacf903fcb18ce0fd03c5b7a6f9d302d7c3dbaaff02a0c9f5c3d507039ed71af035000d0299010b0297010a8fe7fd9705c0bf81e959cdf4d38d0fd8e59dad06ba93a6d101eaeaaba343bafc8f8f3eebd393e135cd819d8530fdd8a1d70a1eb0078937001002970108028b010601be0105e9039f00820299858d0284a1b101f9efc301bbc4af01b192c1019caee50191fcf70736f109ee030200892b000801890105a98fd38bb50e96cede97f902aaa7f49e9b0ccfdee683e763b7fc8a8906d78cd8e7e109d0f78796cd0b8dec9eae830e87d6ccdcef0fc4cbe3f4a50a2acc08ce40000739019d02ae00820199f8aeebdb02b199f0e1d777ddcf8cd533a88fcec9038485f399c7118dafefc302e1eb93bac10703878d1a8d030200893600064f01030100054f01030300000000569dd2d0fb41a7f0fa8517bcadcc9954c3f5adb92ad8b1ffcd15e2d0a8d75e91f7c793499c95f09d1fb0d2c2b10abaf0ebbb0a1b8d06ef030200890303030303000303054a000c0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block97 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block96 (.nil))
      16 411 0x3030200084c0110eaedbfe14ab58ac39f01bdc9c4ca9b1ff296e5fb019386d0ecf701ccd0edf0b50ad0dcf7a9449af9fae701b7afb481e301f0f9d185a10a18d406883c0006520105010007040106000200050b010762010840015cc3b8b19102b7dce3cb8503a5a9b997ff03c289a2e5db04afd5f8b2d50196838bccc90283cfe199c3072d8409862e0008029b010601001301c80102030303060500070283010801f7010601a80105e203b2008201c1f8d50136a20aa8030300891300080189010bbdce9581ef0af18bbc83fb0acaea8fc58108e5a284cba508bf80d88cab0390cc9f98b307f2bdff8eb702eaaaf2d9b907cc9cd2cfbd02c489c69abf0a2dac09804100073801b002bc008249ccbbc5c15284bcb2f502dbadbfb9cf02f4d5c281eb73e4bfe8c57c9cc0d5f90385c5c3dcd30703a0b01ba503020089350006530103010007530103030200064a011bfaafa9a119d9fbb5df159993cedb4bd8a498bb4797bcb1b744f788bdf537b4d188e935949d95a730d3b5aea32eb381bae10a21c507970302008903030303030003030544000e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block98 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block97 (.nil))
      16 546 0x602860108039201058703d9008213f2ccdadd01bfb3c2abc13f86deebf30195af838e9f15829fced101c0c3959fb54096b1dfe70730dc0b9c3100077c010903a00105808c88b68504dcf9a4db890af18ac1cdcb0a87d296bcd703d0ae95ef9903b8f6fe87f103ad9bb2949d09cd889afab309c1accf86df0395e49aacf50a29fb09e60302008901dec2d38b71f6b8c7038ffaeba54a969bd902e89aceb701fbceb3f30499d2e6d1070381a91dd90302008970000d02a8010601d901aadde99b028ed9cda501d6d195b948a3a7e9109aeffd02a6aca5977e92fdd3628ee1dd2a86a9f10e828dfb0a2eed07e803020089340006019a01087c0101df9cb0bb01f48883b76cf69ff501abb998e924a7b5a7399388a301d590bee1071eaf07c30302008929000801ab015cf5d68dfee92ccb9bf99713e880afdff3499cc4929cd35cd7f9a683af0eeeb3fddd3ac18defb1f1449ee8b9a59f57da9dcd8bfb61b7f896ffa90a1ffe06c90302008943000501ba010704010601000508010653010303020008450102d6fc83afcb04a1b8e49f874ce58ef6e572a9abe59901d7c7dc9cf703a284bd8cb30487a2edc491072b8809c12d00066301029c029700820600065b01030100075b010303020006520160ce98838cf142cfa6c2b48f06d1c3c182cb4bcbedfe89ab0fce8afcd7e75fb0f3cab6851999a4d4d8b968fc8da2b6d72cfeaaa185930effb8e0acb10a1ce706ac03020089030306000303054c000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block99 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block98 (.nil))
      13 458 0xf029701d103eb0082019adce1f6e115c7d0b5953699868caf33c9cba7cb549b80fee50195bdecad9901b68fa284b3072ce00bd43000087a010876010ac5dee4c8a908c6bbaffffd01dc89999be707b3dff4c2e349addddecd0391818dd9850a9fcba296a107fc8feff4ef03b5998bb28b0191ddd990d90a26a00a970302008948fdafa701caadf493028b8696c918a9e58d598287c301dab2ccaf029b8aeee50702df9b1eed6a001601f401018cea9287018490d89972dde4bd0283a8d3bd01f1f5dfe101e99ca5f301b583cadf01acaa90f1019af79d9501929de3a70a32c9088f36001201ef010801e1010601980104fc03e2008201908bd9012ed20bb803031100057901067b0187f8a9e0bb0387afe6adb7098fa98aa3f5098dcfc08ae903858dd8e1a70b8fda88d4cf0384c595aea3058798a1ab8d098cbeb9a4e10b8f91c5a1cb0a28a209fe0302008902b8e1deb5058f83c6f901aab2fb9b049db6f4e738e6a989038f8891cd04ba9985ef0702f1e11ea16c00074701074d010303020006440119fda59d1ddbeadb2598f5d76181cdb768bed8b36c9d9df10182d4bee50186b384a3018df08f9f0191ced4dd0a31eb07fb030200890303030303000303053e00080101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block100 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block99 (.nil))
      17 257 0xc700133bfebae9ed12ffcd6a798af28f6ac998beb2fcadc9f94cb28c4b291888725819d8a81e50fee9edfdc990cab89d8d5f705a4dfcac9b301e1cac3c3910a2d9808b0030200894500073a01050401020100117401030302000e01a60107019e010d01a6010cbeb69504f5f1a2b704cdf29a93028df9d7f301e5facfcf01d1fb8bbd59fdf2d145feaebf1dffa69b09ffe2890a35cd07f33200064e0105010007040106000200084301083a010392ea8499b302e9aca2bf8f5efb90a1fd03cde6adf39101c3b59bd5ff0199f7b9fbdb02faeaeabec907268d0aa0030200890303030303370007180103030200060f010203030306000303050900120101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block101 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨101,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block90 (.cons rankEightThird11component_25Block100 (.nil)))
      13 375 0x30303030400062d0119fc0cac00820600066a01198109eb00820293d593ed0101f1f421d203031300054d010902c801064a0125eda5f09f30d1c7eee10abbaaebe503e3a7d48519abebd18924908dcfcb298af8c6d733ef9ac5990dd8fdc29d18bd9fc0df0a2fcc08ed0302008903030303030003030544000701f10102030a91adf119b3cee507f1879f03b0b9fb2495a2b5019093a921f4fbe307439608a50302008969abb4b50103d69b15f703030089000003030ca3f2beaf0381858abb0af9bab0c108a4ca94e503d393baeb06fa9286f702a8dbacfd0710a2b12e956200062f010c89b6f4c90d9990899d0de0fcd3c711908891c311d7f4dbed12e7cdf0c113afbabaeb0771f0dc7a92030200892d00065c0100001ebac3ebcb05ea9dab8509d6a1f9e928b6c6f0892ca2cbbeed13d2a4fea71f96b2ead306c68caa8d0ab290f8f126eebc889b0a05d2861be603020089020306000243000506010303060003030607000a010105040103030500000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block102 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],103,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block56 (.cons rankEightThird11component_25Block45 (.cons rankEightThird11component_25Block44 (.cons rankEightThird11component_25Block34 (.cons rankEightThird11component_25Block33 (.cons rankEightThird11component_25Block89 (.nil)))))))
      24 565 0x1dfabc0b7e9fd01a992f7b4f3833ce1e5af858f01dafad89ab5ef6ec9c694c7fb38b0fd91d18101f3eec8cd97a501bdd5ffcaa0ab01caedb3e8c4b351a4edc4b2b70194d4eae5cdb91b8ca4c1bbbd5ebca1e2d6bf0d0be203955a000663010601f301060100076301060002030605000903cd0104c4acb4bfcb02c9c3f0dbb508c1e1cfc78906dea5c6a0a902e8d4bed7fd6debfaf3e708e8d6b182e306ededed9ecd02f89ce5d6a17db4a1f28b0a0adc0389028041000702fa010510010501000501bf0108038001030358a5eca701ed87899344d6a9c91db7a48d67e7f2c309e7e1af5498afe5072c92089f24000c018301030100070183017ee5c99bb1019be7d78dcf01d5ebf2f28b018f98cae7eb01c99ce6cca701e69ef4bec50188f184d4f901a5f392c79701dff7aeabd301fcf9bc9df10a1fee068b4000062f01060003030e9685a3018b8fc2bf45d4c88d01b4d1cde16f96d3af01ec9090cb01a6d59699072cd507f329000676010801c5010303060000001b97f9fcad20e1d384d123c6bfc8e334a3cae1cf3788b7a5e13cd290ae853fb6fcf29707109704d60302008901d587b5f9049a81c28d05bcbec8974782bcd301e9bfc2dd01b6df989504aeb9cef102d99c9e9f05d0f6d4fb03fbd9a4a90a2dcd07ec030200896c0008460108c086f5f7299b99d1896ad1bf87ad22d68dd1cd648cb387f10ddeb39b835af890f5ef04ca9189814680b6bfa566dbc99ab70a1ffd06a103020089030303030340000e01010504010203050300160101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block103 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block102 (.cons rankEightThird11component_25Block101 (.nil)))
      19 474 0x701d7010716011b8c0788008206000502b40109038e01020307de8d9902868bad13d289f702ca84b3149682fd0ebe81912089ffdb0748e8099a030200893cb7d2af04f39ebb0186ac8ac17cf9f4e56197daeb29d3a6f70df18cfd0703fdde18ad030200894e000667014ca59d8706c88cccf309c680a4e90781b6f4ad09ffaacca305df929c8f08dd85f485071487cd33a1280008330112a98e8bb109e4b1daa505c283c1df139acfeebb0ef8a1d5f506b3c5a4e90291978ca3070190ebaa0187d0030200892f000501010769010501000701c5014ceea6e2f4ef0ccef9f4da9133dbfbe598d51dacd3cfa4f544b9d5bfe3b9049aa8d1c8db25dbc0bccaa739a281b4e9c90cc995beee8d208fd6b78daf0a0c800399410006760105740105080103030203060002030609000514010801010301000701aa01030302000601a10129b5c190d8f932d4b0eb870ca6bfaaf5a30dcbd2c1e18319bfbdbbeb9f1fb9b2f8f0ad149891ca9c811a928787a18f2685f281abab2bffe7beb0b90a2f8309db0302008944000c500108c9e6929303b8eadfed20dea4ffb11dddd0e2f113bbd9fea50eaadecbff178caba2ab11fbaff08507d9b98bb902c8bdd9930a0896e9209d030200893c00080801030306000303050700120101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block104 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨89,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 609 0x79f86f31886de8f20bac9dd22cda1912b818cdf0bc4b5db13f8a1a907389e08bb030200893fc4a18508ecbe8967df8acb3df69fd722caae996691899d4ae597df070389d716b14700063f0104a7bfd10101f98811e70303008917e3f8eacd01d2bcd494f159e9f1ce8307f6d2f8ef65a380ce8149fccbdca501a7a8f9b1b7070dcfbb2f8f3900062f0119f293aa9b0adeb5b2970394c6b69512e8cbce890b9edcd2871ad2ce9a831388df9e81075fac9d7cd529000c01e6011e8bebed1bbee5d10190dee32bb8d3cf118acce10ebdc6c5269ec7970734ef08a7030200896d98a8bb0bc2e1b754f6bbf524b2e2e96de6bda70c90f6a355c4d0e10702f28e15fc47000631010303049daf88b504c3fb98f904d7a1a19b05cb85d2e705deabdb890684f7ebcd06989df3ef0701ea9311bd2b000633013fcda0a6f355f18afacf618380a4bd01a3eec09fd101af80b5c9bf01c5a4a09d9b01d0b695c789070ce7882e9f2d00062f010ff8a2bca505d3f186a90fe5c08bab0fbffba9b719d1caaeb90fad98f8bd19bee7fdbf0759d1b87aac29000801d201030300002fae978abb399ed3b3950a81c0c0d9228ceec49935ede795cd3fdea3bea7388381eed341f3be97ad12d6aba4f11cc6e7cdcb0a03c58f18df3c000c44013dadc791e3249fe898cd39f3d5ccb10fc4bef8a12598acac850c8acdb2ef0596eaa88b33f8b6d58501dcf8e2d930bec58fd30a03988a17f1030200893c000e0a010606010303060003030600010300810303060023a7da9138b6e78507d9e7df0be2c8db16aa8f952bb99c893680e2c3070288fd14980302008900000000010700813e001b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block105 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 281 0x20306000203060008000c028c01030305dae38af503fce4b5b9038de58adb03f3bd80a70384bdd5c901f0bec7a101a6bf808d0181bf9cc337bfd5af12bff1e50a029e931acf3800064601085e010000030302e3bec48720a2c3f30294beede976bfc1ad02eadbeba303a1e5b1eb27bfeb8f059681dbe1029bdc95855ec9b1d70a01fec419f103020089000000000db49ba910ffeb8f16f0e9d50301f2e619d30303008900005800066201030308a2d29f0101e085198803030e00053401a6808306e487df0b8ab7ed08e280810d88b08f12e69af715d590ab178ccb8519fbc0b91bb2fb930a01cfb418ca0302008903031accd1bb1a9eaa8508dfb8d70301c3cc189803030089030303030300010300815300390101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block106 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block105 (.nil))
      22 227 0x20100072a010182b5ee8b012ce70997030300890e00055901060e0106019e01060601051a0103bc02d404000a0192010601900102030603000501860107b2ebd70ebfaed90be18bb30302fa9d1cce03030089020302b402a31c00074e010662018fd4829950a0c1ad0184affdf703bd8ce9b303f19ca5fd71cfa5b504d9bb9f9101a5dee1ff058dcadbdb01d9ee9ec90a02ece21ca6030200890000020302a802a0410007100105140102f902c5008203030303030003030600000003030583bfb09b02b4dce4d566f4a1c70302d6b41bff0303008900000303033100280101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block107 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],191,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block106 (.nil))
      16 691 0x3030187a2d4f905908d8d12a4c997619fb1d36eb3eddd0188dce5f10195f1a1fb072fe00aa326000c4a010201000904a5016dfda4873ac6ebf320ebcfe902e0ecd5ad02c791b9a302a4ed93eb0293db818f028b91f7e101f9ffe58501f1b6dbd70a2fcb0a9c34000c01de0134ea93be8944c4a3aaf71dc5909ad345ccf5aab31ecde29a8f2ea7f286fd46919eaa910fb7fbacff2eec9b86db3ec6aaf3c90a2b99089337000c01de0102c5b9958ca901d4a3a8abd705dafabf93b3039aa2d3db9301b7f6fa99ef46e18db99d0188e0f19eb117cb84bddf04e9dbb990c7049ea29ba5bb03f8c5ccaff503ad8caec4e90387afdfcfa30d19de06a903020089025600050291010389dc918102f3ce84b502e8c6fe8f02a69cd8ab029b95d28569b8f6fd028587c5b95eb1f0d701fa80bf9353aaeab10a309b0a8834000c0186011ee49df9ef1bcd92e591159efcbbd52af7d6d7f524c9c0aeb921b2b599db0ea7f29da70b90e788c904e2d0df8d01cbc5caaf0a278f088337000e018601029eb088bd038dc294a103c58b9a93028c9cb1bf02c3e5b7b134ae8cc903b2f7c3956bf792bb03eac0c98701a3c098ad0a30de09e30302008939000802850105dfb1cef317a9a1c08d3abd81a2c11ffcfca5e14390dc889507e38b95af24a6e9d8cb35f0d9c9e50c8cf8c8991dd6e8b9b30a22f407e637000901bf010934010303019889a8cd66829af14cfed48370cffeef57ccb88125c5aaa50cc1e3b70731d309b6240007480106080103060000000303038de1c1bb02d2eae2b702b5afb2f50184cb95e9678fe6a703b6d9edcf2c9987a303999ebe8d0eddd7e102fbe38ecb0a30b009b1030200893f0006440111f8a0a69523aed7d2eb469bc6ac970f9480fef73280efd8a343b7a784f90586d5d4fd16bd8d81d339a9fbdaff4ae0b387d50a1ee407be03020089030303030340001a0101000100
      (by decide) ⟨95, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block108 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block107 (.nil))
      18 718 0x7df0999101afb08acb0292afedbf4b94cdd701ae94b0cb01dfd4a2851986ef9d4ac6e0d701adc6c3cb01df86b5850a458408fb33000803ec0108018c010203030306050008018401d3a0f3fb0197aee6f739b5e0b501ecfa89a9018f8182e70289bdea8f02c6dc9de301abc4e3cd01e8e397a14dcbdd8b0a03968e26a935000801820130eff2819f05e4f1e5e11df7eb9ee502bdc387851ad0bcc08926d9f99ccb69ebd7d70cf3a8b4992586a1ed9d318fdec9df0a30e3099b360010018301028e95f6b165b1dba501d29186df5a87a7bb01c6e6d2f501d784e6ed1e82b7e902c3e492a7018ae1e3a32ea0cbe10a03afce25cb3400080183012ac7c9949d2ce3cca0e3319bd2b9ef1bb0ed8ccf1fe8f3a5db2284f6b2a12fad88fdc531c98c8a8b368192a397389d95afdd0a31ca09853700097c010702d3010197d9998f038cc29c9b75fea1e132c8b38501acfcf4cb44f2ced310edbbd701bfa79099018ba1fd9d02b9dbd1df0a03cbcc2433000502e0010000000066d3e3c358c18ccd3c9bdee147f8b3d12bd385e51dc0aeef01b6d7e8fb01a8c59285018c9fe4997e8d8da30a339308ef3400065d010301000701890165dec1b59101e6c2978bef03e889c2b9ab039581aca98b7ed7fbb7c701ffbbd18ea503eca0f6f7d95593f0afb703b3beac82df02d6db9bdcf31cb1a5babd03d7bef1b3d1019d94fb919b0d299807bb4f00087c0103036f9fc6c373e2eedf7684c2ed0183cebbc10185f08fcf018ab3b7eb018cd58bf9072ca20ae52700064d0106019d011bad88a985d944c3b588f3a741c3f393abc329c7e3e6eda326c8a1f1a5bf4fdeced1938d46e088f0bbe11aca9a9b86af17cad8a5becb40e18585ac990a22e2079941000c4f0103030303060001a2c7a59ec901add891e9b701c3f9eaff9301a4a9bbb9f301bacb94cfcf01c5dc819abd36e393e8d141f480b3bf5895d9c99b63a6c694890a1fe106f1030200890303064a00200101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block109 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨89,2,true⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block104 (.cons rankEightThird11component_25Block108 (.nil)))
      16 646 0x1cac6ccf30189e388cf0285ece6bd43c299d101bfcbf7bf0194b49fa77ee8b39b0290bdfd9501faf2918953d0db830a01cdd529e535000601fa010e9c93fbb716ade7fbc926d18ffbed1dbed0fe8d2de1f8feb107b9f7fec309ea9affaf11fbeeffc1229f96ffe52ab0eafff70a2c920a86030200890303033e000704aa010a9294c1b105b18cddff069892abc702a7aa83db038eafd1a308d6bd829d62b8d6c906aac687c30aa7d0ecd70791cbd58b05c6c989a502b0c3f1d965c1a5f30d54c409c10302008948000801f90103000003000601f1010f03cc0116f1afd903c7c6ed0dba8ab721daaff304be83bd18a38ad12295ce9b0752dc09b4030200892fdeebef36a083fb76cfef810ff4f9a550a4e4ab56e5fcb71cf7a9bd0704c38518f247000a460107fc8f88c50114f9e534b10303008900000cc29acdf11ac18bdee502f8f4e79f0eadf8d9fb15adb1a2b504e4d2f3a90be48bbbe3070192d4c3018acd3c000c02a60108ac8e83e326c9e1e19d10bbdff9b104dea4809117f4f6e9d50cedf5f5df1d8d99e0fb128698ed85259cebd6c91a95eae2d30a07a1f21fc60302008902030600024100090a01050601090a01020303030600030306000ff4eef125d285e50286fc9f14e4ebfb1fd3b7b506f6f9a911e5c4e3073cda08d0030200896fb2889704abe2c349878dd976cfd6dd418cc3f350a4dc9f1ae1c9b50703a8fc16ea510006420108f9b1db01028ced12940303008904f1a987af0182fcbae7bb01c28283d7c10190a598bfe501cfaae1afeb77b6e2f3f701b6bcabe3fd070eda8130853c00062f011bf7aebbc918f6c6fc9d0892abbcc71dd7c4bec30cf3a8feed09f2c1bfc117d5f5bfeb0766f68d7f8f030200890000000003033300170101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block110 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨89,1,false⟩],91,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block109 (.nil))
      17 449 0x18f82adb302e0e0808901a787a79103f0fddabd02b7a581c5048982d49b04b98cc7d701add69c8901fbccb5c504d191c1b503cdaa889b01c5db95e741f3dccd0d1c9604db02c80302008901dd8ebda30111fcc52acd030300895a0007029d010501b50108480113fde4a6c30cf7cee9ad17b7ea98910987abe9f113c7c798d50cc1b1dbbf13b5bdbedb0cafa881c516efc3b0a90fe9adf3930a0ee8cc28f538000f02a2010501c9010ddb0b93008203030309000701a0011e9284c1029189f513f4d7cf1f9e88eb119dcbc51580dbf907809ed3074e880ab90302008951b4fcc72edbd0b35abe99a96cd0d2ed1e94dde375d9efcf279dfac50704a2b81bd2030200894b00064a0107d3e9be8d0114e1c13a9603030d0006330111e7ad999902dc868ead0aba9aa8f71aa7c488b303be88e2fd12fab198911ad8c5b2db07019cf0f50199f4030200892f00080801087f01030306000400065b0102030600020500050e01020324fc06c70082080008470109f0e5b2fb13c1e9c7950882f3dcf908aebfc3891bd0c7ebbd06c0cded8702e4eac1830cb5eed59d76f8eb810ac7fcff9b0a0ac49124c903020089030306000303064200160101050401030305000400
      (by decide) ⟨45, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block111 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 515 0x20e3df950be287d901a19bfb19bbeec70efb82e925c997ed1b88ac8f073ce508f30302008933e29ed304d8b9af57c6d8dd34dcbaf11d97c89f58c0f4fb40fc82a90703a9c717460007039f0103caa9a701028d9d12de03030089018abe9a8acb7cef91c28718f6ccdbe501aaabb4869946b2ef9ff738e3e6d7b3018f8da2f591070edccc31cb3a0006300111c398a28d0191b5f2b113c5a99ac317c9cb8baf0fb0d9f3c119cbdc83e511b2eaebf70767889a0183982a000802af010303000027fb83c99306b89be1ad3880eda4812cb485b9b123d5c6b2f50292decb8f229eb280eb5bca998532a49bdbd910e1b3f3f30a0489801ac43b000c440135f38e8ebb29d3deb6f51194ff87e908f58fc5d92efdded3bd22deaefbf717e9bfabc30bca8fd3fd31d2dee1e125b3af8a9b0a03d59b19ce030200893c00090a010a1401090a0102030200060401060003030ec0a4993bd29dad529b99f704eae1b31bb3ddfd48c5d7915f8ed3db0702b0d615d32600065a0102b58bd7b70287a6b2e301f0b3e0b96783f2bd5091a09322abfbbf0bb9a9950701c0e0119c030200890191f4ecb4810782a2e7b51ed9fec38f01ace8a4e9ab0a9dffc18539cdb6f8b951a592d493070ac5a32dc854000c36010103008102030600339cdfdf21e4acab33d4f79134c5a5f5119ca7db34fdbda711d4bf8d070293f015a9030200892e00210101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_25Block112 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨83,2,true⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 224 0x85101060000000203060003035bdccda504add297a947abcaab1ec9c4b70287c4a9b95ed1e4910a98c1bd02c7ccc99301f393a6bf04b0c7ae950a0297951bc1030200890000430006019801080801062201030100051b0112a5eed315dbddcd079ec9ef0301e0f319f81200064e01030303000890ba830101d3b219cd0303008914c19c850ef4e7830de5c2e90301cd8819ac0303008906b4eee70101c786199c030300890e89a7a90feab4d705a3bc9d0301bebf18fc480006180115cfb2d509a7a0ab0cbab7c10301b3f518ce030300890303010300811c00450101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block113 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨83,2,true⟩],253,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block112 (.nil))
      22 408 0x30303b502ed06000d01e6010502b6010602b8010301000502b2010480c2eefb0188bbedf7048fa0bdb504acdbdaa902f0d899e775fe998f04bbb9a8e303fce2e8cd02ffb5e8a102c0dfa88b0a03b2f11ed637000601db01538bead09f30e7fd8ee14295dcbbe52198e2c48532c6c1f18910a2d4afcb44abf2b6d7228884f59933b5e4a29d1191f6e0df0a199407b0030200893b000842010ab8e4b10bd1a7c50c9dc98f0fe792cb10b3b49511998bcd11cbf7a911e5ad97129898f312b1cee10a03a3b41eac030200890203038802c73800071001061601b202dd03000a6e010303060004000501a901ddcaffef01fa938dfb03b6cdc38102e8d2c9a504a58cfeab01c483beb302c1d58cb70380bdf3b903fe8fc1bd04bcf8a8bf0a0389da1e823700066901020302e802c3008203030a00055f0105040102030600030302e202cc0082030303030300030306000000030301c3ccb7dd129188c104d5cbcaf34199bd9f0584d3ffd150f1cee903d398d0b50594ac919b02fabaf8e704bbceb9cd0a02c9821cc50302008900000303035800280101000100
      (by decide) ⟨126, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block114 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨83,2,true⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block113 (.nil))
      19 618 0x2bd97ceffb102efa4c58bcf03d3beb1a48b04ecceceb8eb48a9f6a2a77ab6ecaec503a784b0f7f903d991a78497049bf7ef94bf04bdab939cd304ce84e5a0dd04efb889a8f1058091dbacfb0d1dcb06e40302008955000704aa018781e0a311e9fbbf0280ead18d039e88fae101e3bd88af78c6dd970297f1ebcb02e7c7b2e55da5f99901acfbc0b30a03d8e223e634000801830130d7e8dba70e92a3dbd9089dc8b4bd188e9cd2dd1299c1abc12eeaab83f31d8c998e9f39dd82e6d133e8a7bfb511a2e2bfe70a2cfd08ce030200893b000b01d601a3aec5d77ba89e8303aab69e9903b8c5cf9d02a4c2bbb301f5c3fcfb03bfcda7df61c0e99102abca93f50390cee9a70a03f1be22e203020089000000000ad5918ecb2693cf90b51a958598894097c1cda93498f7d4fd0cdbefdae72bdbd7ede3049ecff3cd3b9bcbf7a113dec3fd8b0a289108ae74000c01e001319cf8f0890280b29dc3f7758abab5d36df0faafb301f7b2adbc8f01b1debbf4fd24d0a8e59101f3e5cdb8ff68bdeaaadb22e9f8e3c90a149f05fe3b000556010601e201a703850082050005018d010d01c40101d4a4f9d303d6f08caf6eddcfdd038d8781f124f4c59f02f4b9a98702a7bfd7fb0ca6ecb503a8e5a1a9018dccb5e30a2e8f0a8734000c7a0120a5ce8efd18cc8382830998ece88f1fa68cfcef0ff2f6e2fb0899abd68122d391faa51af9c6edab0bc6b0d3b703ece5c6bd0a23b2088337000637010301000534010203030300053f014cace8b1018cd9dba502d1c4df19b9cdbb39d086f579fcf9e9019a93b3a3072e9409ec0302008903032900050101090e0103030203060003030303060b00220101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block115 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨83,2,true⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block114 (.nil))
      19 697 0x3034abef0930187aae4ef01a5e0df9d18eaa5b137a09fdf01cbd0f5c7748c94bb01ea86eff50192c28ee90288bceaa30a029ff0298c36000801820117eaafd5d704d0e7b9a90e9fa8c8cd2b91dffaed04decfc29121c6d8ede30eb0cad3cf2b98d3ffa104e5c3c6c521cdccf2970a2fc709f13700100182013ad0faf957a6f98d028de0979713c5d3d301c9fef1dd02cd97859501e6d4eff101b3b3e59f4cf1cffb19d0c5a90a02c9c428a73300080184012a8c84bfc51da485bfbb03d487bfa73099a9c08716c9abbff309e1acbfe920d9ecf3ad13f1edf3a32c968d8d8f1fae8e8d850a2ff609d83700090184010702a6010285fb98c701ec8a8ab330d291a902bffdcaed0184c5d1e301e7cf94ab6ad4c3cf2c979ba1028c9baec501cdde86970a02ee9227c7030237000602e20122b0b4fbfb07e8cebf8506bfeab1992fe0b2aeb92eb7cea0cd13efe7e3d70ff5bbba932994bde99d27ebd9dbb10da3f39ebb0a31dd09c137000e02dc017de2bdc105f1b2c9d7018eeecfdf06d7fbb78b01f5b7bd9306e987c9a9078b9fede50bfeeff9fb03f9f6cd9f079cac808308edc6d9b50c8ffc8c990de196e5cb0d2fae088045000851010801a30134aac785b8e12693a383919f09e4dafec29b05deb8a2b8fb33d4cfb68ef725bdabb3e7b51ad6b2be9fa90cbf8ebbf7e73ab5a5cfcde32c9e81cda6a10a229e07dc41000c4c010301000556010183dae9ead13f87cdc3af6ca8d0c9eb69a1f1d3cb0196c2f4da8751efd8b2e5238ba5f1990194ffc59ef70bd98cd0b37dcdabfe910a24c207b03a00066c01060100066e01820100086201020303030600000003030185b497a17e8783af2a82abe50303ccf324ad030300890000000029fea0f14ad191e7018bf6f3d301ac86ea8301edaccbef18f0b0cd01dce1d69108a5baef49cb9cdb6a9e8dd10a31d608df0302008903030303035f00200101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block116 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨31,1,false⟩,⟨83,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block111 (.nil))
      17 648 0x14f7bee114adad951488a4af12a9efcb1284e6e511bad5991195ccb30756a50a8b030200893db58fa75fd586933bcbb8c937f88b8d13eebdc3368eb4af1284e6e50704dc871ad847000a02ed010283ecc0ad011784be389603030d0006330104f38982b90e8399f8cd12cba2b3d713aef0d69317f6f9919d06baa5c7b10b82ae82bb0701a8d0dd0194d02b000601b7010802a3010bd7b683cb1d81fdfbb51bdf98abb911c8ebabd910a685dbdd21d0cdd3c71de89ce3d30b9aef9bed09f889cbf11ba2d1c3db0a08ad9821ea0302008902030600024100090a01050601090a010203030306000303060023a1ecb90dc8d7cd16f7ded726dae69307d2ca9d1ab0d8b123dfdfbb0745e709a0030200891ff6a28f1f91a79b53f8b2e151c9c2851bfdbbcb1b98c0d74fffcc9d0703e8d118bd5100063e0107c3dff30102b59113bc030300892a968fd8e7549bd4dfd30c8db6e189018a9e85f5cd428fe7f7836c95acfdef24878effa50710f3f933c23800063001158484c1d10a84b1f5c504c4c8cfbf18df99eb9b139fb0c595089fddf98902dff4d3830776abd10188a72a000c01e2010fc7e9cb1eb0b4e710e2f6c5139990b905cbd29714b49db306e6df910740d50989030200893588dced0dd78c9164b1b5e358cfd5cf44f6eda11dc59cc509ecb4970703c4d418814700062f01030308bbcaf3a31abafabf06cae4f68d02e998fbe10999c2f7af78b2fecb07a8dcfa9907029eb0138c290006300101adb891baf5789389fdb95dc0c69edb77f3b0eaa75da0ed8bc927fbe5ce8d0da9a1efaf070fd4d132c32a0006300111818e98b311b8f1aa8f04aeb0d2fd05d5da88911397fdf0ff13cfe182db06c5a0abc9076dd0bd0185d6030200890000000003033400170101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block117 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩,⟨83,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block116 (.cons rankEightThird11component_25Block115 (.nil)))
      20 308 0x61601065501020306000203060008000c01dd0101fbe1f5e30ff4c481fd118399de8119f8c7bea124aeddf50e9d90ea8f11c991fe9b04df85ce8505eddbaa8913e6bdb6a30a0c8e8c279b37000801d9010b01e3018202031bbe08b3008209000501c501050180010592d5968d02d1d1a2bf06cdc6eb9702b4fdf18706b0f3b9df03efefc69106e5d2f0a504a4cefcd703f7f3c7eb08a0c4c5af01b6efd49d05dfc0d1e107f3e990c30d61990a9903020089020306004ffeeccd11b192f153fbf4835bf682ef3ccf96815ff38aa540cc9db707019fcd2b92030200890000037700094d0103a0f2e69501da9f84db01fca8cf835dc494a77fcddecf02e8ab8ab11f96dc8d0287f487ef02a9fdd29763a9f0dd0a4fb009ce0302008903030600030303030300000002030303064800220101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_25Block118 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_25Block110 (.cons rankEightThird11component_25Block103 (.cons rankEightThird11component_25Block117 (.nil))))
      19 505 0x2cad3f1933bdabda903b285d9bd01ddf6adb1018a92c7d102c5a895db49fce4bb028592b2c534caee8901b1aecce501efe0bc9302ecc49aef03aaf68a9d0d2aa205d402e84500063e0106a8a7b8a305eed3d7ad04fbac95c10eb3e5b2910dc0bdf0a50d86ea8faf0aacf3c9eb09f39fe8f508fff8a78908c6a4c6930a10d1ef31e538000802920108018b016790a59301c8baeca901b8b1c69137e794d127ddeeb9018988b5cf58ecc38701ba978a9d01aa8de48538d9f6d70a14d5962dd70302008902030600020306003f0008580113af8fa8eb10bbd9bd850ad4ede5b90787a6acb901a0bad4ed13e1cfeaf702ad8ce49314eea1fa9d0f87b6a2d10c9480b6eb0a0f94a82bf0030200890303060003030643000c01b7018203030304000701a50109aee9890980aedd16d3d08715c8a18307c6c5ad07988b8114ebacab074c920b9a0302008956a4daad010495821dd203030089330006670101b3d7c59701fbb6abc305d9f5aed93bf2c1dd049ab1c4f304e290ab9f01cbb08eb50714afd63eb0030200892c00053501fcde84a114918fb0d50ef4f5e6ef0a98c0ec8b04fca7a2a51590d8ced90ff4bf84f307019db8f701a585030200892e00081601130101050401030100052701030302adf2f1ed010184f50aab04b1030300891300070601030300030303060005040102030503000a0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_25_closed : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨31,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_25Block118

end OddWeirdSubproblems


namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block0 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],521,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 58 0x515010003030300173201076401150101051601030302001822010e1e01060601030303030300060010120102030102008106000f0101000100
      (by decide) ⟨260, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block1 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],489,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block0 (.nil))
      26 73 0x70801093201020304db04ba008208000a180104be04b0008206000c040103030000020500074001063a01020100053501010200810400150101131a01060101030100120101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block2 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],481,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block1 (.nil))
      29 81 0x8580105d604d20400061a01051601093a01020304ed04c206000d1001cf04b803000c100104bd04b40082030300000a000614010606010303030303000203030300000203010200811200370101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block3 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨463,1,true⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 90 0x203069304e50600061a01051601093a010203059a04d506000d1001f604c903000c100104e204c6008203030000030300000e00081a01061401020301020081030300000203020d000501010300010200810600370101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block4 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨457,1,true⟩],493,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 93 0x20306a504eb0600061a01051601093a01020305a604da06000c1001058204ce04000c100104ed04cb008203030000030300000e00081a0106140102010005140103030000020302070005010103000303010200810800390101000100
      (by decide) ⟨246, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block5 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],441,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block2 (.cons rankEightThird11component_24Block3 (.cons rankEightThird11component_24Block4 (.nil))))
      19 71 0x61c0103030203020307d4058a0a000a18010b3601ea04f403000a36011c4e0102030200082e01020306d504ef00820800060401000002001618010601010301001a0101000100
      (by decide) ⟨220, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block6 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨421,1,true⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 88 0x203068904fe06000d1001d904f103000c100105be04ed04000a200107220106300105120104ed04db0082060008180102030203040006140103030102008106000604010000030303030300010200810c00350101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block7 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨421,1,false⟩],423,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block6 (.nil))
      31 79 0x3030203020500095a01020308c405bb06000a12010203020308a805b408000c1801091601c2059c03000a160106180102030795059100820303000b00050c010601010300030304003b0101000100
      (by decide) ⟨211, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block8 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨409,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 86 0x203068104ff06000c100105e204fb04000a2001072201063401051201058904e80082060008140102030203040006180103030200060c01000001020081030300000303030303000203010200811600350101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block9 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨409,1,true⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block8 (.nil))
      31 82 0x201000b5a0108e405cd04000a12010203020308c805c508000c1801091601df05ac03000a1601061801020307b005a006000a1a0106010103000303020306b6058c00820303000003031200390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block10 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨397,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 78 0x20306af058e06000c1001068d058a04000a200107220106340105120105a904f600820600081401020302030400061801030302000e040100000303030303000203010200810e00350101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block11 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨397,1,true⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block10 (.nil))
      31 82 0x201000b5a01098605d904000a12010203020308e905d508000c1801091601fd05bd03000a1601061801020307cc05b106000a1a0106010103000303020306de059c00820303000003031200390101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block12 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],385,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block7 (.cons rankEightThird11component_24Block5 (.cons rankEightThird11component_24Block9 (.cons rankEightThird11component_24Block11 (.nil)))))
      17 172 0x30302000506010901860102d4e7babd9f0bde97b3c7fb05eabaecd4b508edcaeaada902f9eea3b9e3050b90068423000c3501064d0107f6a8fadebb0ea6c2ea8d870ce8eeebf4e909edc6efc4ad08aff2f1ac8f050ac105f923001a5201104a0103010005440105edb4f0ffd721ccbbd2930798e9b6959d05aa9bf9dbb10ca1b8f49ebb050a9a05ee030200890303280006140100000303000f1401030303030203020308001f0101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block13 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨379,1,true⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 79 0x7220106440105120105e6058f04000c1c01020302000834010203059804fd06000a10010203058c04fa0082030300000c000a0c010203030300000303030303000303010200811200370101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block14 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨379,1,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block13 (.nil))
      27 87 0x2030203099e05e608000c180108160108ad05d304000a1601061801020307fa05ca06000a1a01060101030003030203078705b80a000d1001e005a903000a1001020306c705a400820303000003030e00310101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block15 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨379,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block14 (.nil))
      27 172 0x708010c3b01e4fea6b7e5088fe09daa9907ec9b9be7f707a59198e3b30781cc97a191050cc606a222000f3b010973010990dfd4d3c90c80dcd1b68d07e1e8d6c6c30db8db8fe7af0999e794f7e5050bd40696230010340103030becbad2bbcd74eb8387a108e7b48193ef0a82e4ccad8b03abcc99b9d9050b81068b03020089030300002c00051e01050c0102010005010103000303020309bd05eb00820303000003031200310101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block16 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨367,1,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 80 0x506010b4401068b05a20400091c010532010a400105c0058f04000a1001020305b3058c0600101801020302030584058200820a00060401000003030303030003030203010200811000370101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block17 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨367,1,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block16 (.nil))
      27 88 0x203020309c505f208000c1801091601d005df03000a16010618010203089c05d606000a1a0106010103000303020307a505c50a000d1001fc05b903000c100106e205b50082030300000303000002031000330101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block18 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨367,1,true⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block17 (.nil))
      27 173 0x708010b3b0108d482fdc5e903daeefef9ad07a9af9b97a3019ea4ffd38f04ece59bf185050cfa06af23000f3b010973010790d7f7fa9d038793b3b4b10bc2c4e5a8df0182b19191bb09bde2c385e9050c8506a323000e340105390198a2cb97f101aefcc4e5d50abcd3b187fb3aa9c1ccc709c880adeeed050baf069803020089030300002900051e01050c0102010005010103000303020309e505f700820303000003031200310101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block19 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩],347,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 93 0x30303030005160102ce9d9a9f011bee098a069b0303008902110005660108dff7f180fb09f48c85f3c702f5a7fb80a90abe9690aced03bfb285b9cf0517fa08d40302008927001114010528011f010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block20 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨337,1,true⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 87 0x203020304000a4001068405af040006100106400105f805ab04000a1801082201020305c705a20082080006040100000200060a01030302000810010201000609010002020005010103000102008106003b0101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block21 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨337,1,true⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block20 (.nil))
      29 94 0x20309b205ff060009160109580108f905f60400061a01051601093a01020307f805e406000d1001cb05d803000c100107af05d404000a2001020302000606010303030303000203020306d105c100820303000003031600350101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block22 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨337,1,true⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block21 (.nil))
      27 85 0x76601052a010b8106c504000b1601082201fa06b903000622010834010203020300062f0105280102030ad506980600061401061201020302030ab2069300820a0006040100000200060101030100320101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block23 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨337,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block22 (.nil))
      22 68 0xa0a01093801061801b706f403000e180102030200052601d206e603000626010724010908010601010300030302030aee06d200820c0006060103030200250101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block24 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨337,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block23 (.nil))
      32 235 0x30303030005028b01199eb3fe9b0cdf9fe79fe70bf0e8bae2890a93f9e1e6cd09a5c2b5a8ef051fab09c722000601a40109faa5b7d38f0edcdf93fdab03a8e1e7f185118dfc8292b905d9fed68693051dc609b32300062901030346d0c680890b98a5f1aacd17c5c2808310c190c6ffef05c0b097d5a5051af90998230006290104cef0facbfd07cfb19ce691088fbbf7eabf098fd1adf39b09cfdc88f7c905198409860302008903030eb18185f1d103a1ae989ef512ac809cce9b07eea4d5b3e702cfb6f1e6cd0517d208f60302008902035200310101050e0103030300030303030300000000000e00
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block25 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨331,1,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 81 0x20302000a4001069205b504000a10010203068605b206000a18010a220105d305a80082030300000a000c1a01020302000609010203020300060701000303030303000303010200810d003b0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block26 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨331,1,true⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block25 (.nil))
      27 83 0x85801098e05fd0400061a01051601093a010203088a05eb06000d1001dd05de03000c100107c105da04000c20010606010303030303000203020306e005c70082030300000303000002031a00330101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block27 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨331,1,true⟩],403,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block26 (.nil))
      28 124 0x51601de06cd03000d1601065701f106c003000b5701050c01020100075301030302030aa988b7a3a90ca98e9dfced03b8adbd8be30da99191a9cf04b8b0b0b8c5050aed06a0030200892b000a16010203020302030aca069a0a00061a010618010601010300020309c8068600820303000003031000330101000100
      (by decide) ⟨201, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block28 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨331,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block27 (.nil))
      24 102 0xa0a01093801061801b406fc03000e180102030200052601cd06ed03000626010f2401091c01020302030ad306d900820a00060f010303000003030600054201240101051e0102ddaaf8f301248809f506b70303008903030300030303030300000000001e00
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block29 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],319,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block24 (.cons rankEightThird11component_24Block19 (.cons rankEightThird11component_24Block15 (.cons rankEightThird11component_24Block12 (.cons rankEightThird11component_24Block18 (.cons rankEightThird11component_24Block28 (.nil)))))))
      22 93 0x203020309d707a3080006550108530109c7afff0b88d2db0e83f0d503d89bc906d3b9c30525ac0a87030200891d000c4201090a01092a0103030203030302030b9606c100820e000606010c1301020100070101030100280101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block30 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨313,1,true⟩],609,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 77 0x20306b205c506000a18010b2201fd05bb03000622010c280102030200061e010203020305b805ab00820a000604010001000b0c01030100070601030303030000010200810a00390101000100
      (by decide) ⟨304, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block31 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨313,1,true⟩],503,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block30 (.nil))
      31 85 0x301000b5c0108c6068004000c1001089605f304000c100107f805ef04000a2001082201051b01051201079205db04000a1c01020302030005010103000303020306c005c900820303000003031200390101000100
      (by decide) ⟨251, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block32 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨313,1,true⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block31 (.nil))
      28 92 0x52201cf06d803000e38010203020300073401030100061601e406b603000c16010203030302030add06b00a00061a010818010816010a8f069c040006160106120103030300020309d1069200820303000003031200350101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block33 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨313,1,true⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block32 (.nil))
      25 82 0x303020009380105180109e5079504000e1801020302000526018e078603001526010e1e01b006f20300061e01081c010601010300030302030ac006e50082030300001000060401030302002d0101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block34 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨313,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block33 (.nil))
      13 143 0x8018a0102030303060000000203020308e807c61000113d0183c8a70ae38aa308b0cf8d03cbd8e101999dcb0529b30ab818000e3d010203098007bd00820800085401064c010a9487dd0d92b9f103b1ad9f0ed1d2fb04f0c6a90527bf0aac030200891d00090a01030100081c0103faa798b90126910a9906c7030300890303030003030303031900100101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block35 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],293,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block34 (.cons rankEightThird11component_24Block29 (.nil)))
      16 50 0x806010203050300091c010001000b1a012110010f30010301001440012310010601010300020303030507001c0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block36 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 65 0x52201ce05df0300123201020100072f0102030203068105ce08000a1001020305ef05c80082030300000c00091401090e010608010501010301003d0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block37 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block36 (.nil))
      28 86 0x2030985069a06000c100108e4069604000a200107220106440105120107f3068104000c1c010203020006280103030203079805ee08000a10010203078905ea00820800060401000003030303030700340101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block38 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,true⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block37 (.nil))
      27 87 0x30100061601ef06e003000c160102030200054e01ec06db0300061c011232010a8506c50400061801061601061801020309f406bb06000a1a0106010103000303020309ba06a800820303000003031200310101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block39 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block38 (.nil))
      25 78 0x20100055c0108dd07b504001526010e1e0198079f03000e1e01083c01051801aa079203001018010303020309ce078400820a0008170103030000030302030209000701010301002e0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block40 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 314 0x3030303000501d2010ac0ca9a92d108e0eeffb3b503c098de869b07f181b283e702d0ab90d6cd0525a80ab623000601a1012e9690fbad13e4f4fe810aafcdcded8f06cca6ffab0aa2b4ffeeb90523980aa12000062a01030306f28ae986db53c3c6d1a702a683cdd7c905cb83dbe48d079dc3e2eaaf05208b0a83240006280106f39aa0bef702fac28df6b30dae9ba1dafd7e9684d2910bb1ef98b6db051de709f00302008903030ace9c8aeff30beef2eef59f03c4ded8fad103faa6a4fcb50cda8286f8e7051c9309de4b0006300102030203000501a6010ff7f2a4cda706ea9ed8eaa305a7fbb6ef8d02a3b4f2f8e16191d0fdcb05189f09ac03020089020310deea9c83b10796adc2ef95128cc7e186bb02b28f96a5870da8a9b4bcad0517cf09a4030200894f004d010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block41 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨283,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block40 (.cons rankEightThird11component_24Block39 (.nil)))
      21 116 0x3030200082f010203030306050015270109e3b8c9012de50afd03030b000537010a620182030303000a51010a9182ef0aa7998b088285a503b7ddd90192c9f3052bd70af0030200890303032000052301080a01080101030003030303020308c007c500820e0008080103030200230101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block42 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨281,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 80 0xa4a0107afe5b3d715aed8c0d30afa83cfdd0fceffa9b1059aaab8bb051adb07e80302008922000518010906010203060300211e01121201000100191001060101030003030303050700200101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block43 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 72 0x20306e105e7060013320107410102030203069205d608000a1001020305ff05d006000a18010619010303020305d205c60082030300000e000c08010501010301003b0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block44 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,true⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block43 (.nil))
      28 89 0x203099e06a306000c100108fc069e04000a20010722010644010512010889068904000c1c01020302000628010303020307ac05f608000a10010203079d05f200820800060401000003030303030002030a00350101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block45 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,true⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block44 (.nil))
      27 86 0x30100061601d806ea03000c160102030200051c01dd06e40300061c01133201ee06ce0300061801061601061801020309ea06c406000a1a0106010103000303020309d406b000820303000003031200310101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block46 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,true⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block45 (.nil))
      25 79 0x2030200052601ba07bf03001526010d1e0108f407a904000e1e01083c010518018f079b03001018010303020309a1078e00820a0008170103030000030302030209000701010301002e0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block47 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 247 0x3030303040005029c0182d39ebe9f05bae8f9f4fb05eeecc993b506d6f3e7d0a9078af7b6eee305268f0ac522000601a60106eae0d9988309b0d1fbd1ef02a3caf3888103909ba99ba50b89f2e7f8b70523fa0aaf2300062b0103030bf585fecab509ce9585f4a9099d829cbba708badcc9c9a30889c9e090a10520e40a9125000629010acac99b83990bbfbbd9e4dd0eadb69f8db303eabec8cc9f06d8b98df4f5051eba09fe0302008903030998c2d4ad9d0dbef3f3edb108d1b3eace9f0fd28cc3cdbb0ae4ccbaaea9051ce109eb03020089020327c9dccd011bba09da06ea03030089610035010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block48 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block47 (.cons rankEightThird11component_24Block46 (.nil)))
      22 130 0x3030200083f010203030306050015370107e8fdb30affc9df0788c0910ccaeff508d3e6a7052ee40b8c19000737010a620182030303000a51010ae2c6a108c0f8c503cbc28b07b091d702badb9d052cd00aff030200890303032000052301080a010801010300030303030203088d07cf00820e0008080103030200250101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block49 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨277,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block48 (.nil))
      16 148 0xa75010fa1add5f918ae90f69d058b8f9cd310b7eae6ff168e98cc95051ca107f303020089220018550105ea9be304918acf05e186a10980fdc50ad0f997053ef80c8019000b55010906010203060003030600053f01051401030306030008370182010006060106260101f3dfb9069ecdfd09898493028a99ff04f4d0950534cc0bb40302008903030303032200160101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block50 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,true⟩],621,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 72 0x20306f405ef06001332010741010203020306a305de08000a10010203069005d806000a18010619010303020305e205ce0082030300000e000c08010501010301003b0101000100
      (by decide) ⟨310, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block51 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,true⟩],523,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block50 (.nil))
      29 89 0x20309cb06b906000e3201099506a704000a2001072201064401051201089f069204000c1c01020302000628010303020307c105fe08000a1001020307b105fa00820800060401000003030303030002030a00370101000100
      (by decide) ⟨261, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block52 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,true⟩],435,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block51 (.nil))
      28 84 0x2030200093401061601b906f303000c160102030200051c01b506ed0300061c01103201020309ca06d70600061801061601061801020309c506cd00820303000b00050c01060101030003030400350101000100
      (by decide) ⟨217, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block53 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,true⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block52 (.nil))
      22 75 0x20100065c018207ca03001526010e1e01c607b403000e1e0106010103000200051801d707a603001018010303020308fd07980082030b00070e0103030000030302030800270101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block54 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      44 320 0x3030303000501d7010bf0a9cc81c5099596aad2f903fae399ab9707e7ccd9fbd302cd99c8d3f10526fb0ad423000601a6010d8ae1bea7d10bf5d6e9b4b50e978380fd9b03fcc7cde6e7069df3e5afcd0524df0abe2300072b01030f95afa7f3d70d8e9adf9a9305878fe2d19d04afb3cab3b10bdee2aedebb0521c10a9f2400062901038f91dbc5a30efabcc2d18f0bd184b3e9e104fe94969b8501d4dc87b3d7051f900a8c2300060182010fd6dcbcd9cf0ddd9f9e95eb0ad6dfb3f4c504c9dfdfb1f901c39ff590d3051db309f9230006300102030203000501ac0102e7f6fefd9310b5e3aa84bf77fcffd4b105bccbe3ac9507def39598870519a809c603020089020304cab0fd81a509d5e9b8a9d901c3baff80b7039ccde88df30d888f8ac4d10518d509be030200890303510051010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block55 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block54 (.cons rankEightThird11component_24Block53 (.nil)))
      21 115 0x3030200083f01020303030605001537010c9986e103add48508b6efcb05bdded70ac6fa9d052fe90b9c19000c3701124b0106bef1fb0ab2eec70294fba90caceced048ef9cf052dce0b8f030200890303032000051701080a01080101030100080e0182010006060103030200230101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block56 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨271,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block55 (.nil))
      18 186 0xa61010693daff0abbe0db05da9fd50792a1c902b0e0c30544c40ca203021b000951010b5d010c9fd2d0c316d7ccbfaf14adc1f1c10fd9acd5e50dafa287f7051cf107fe1e00067b01060100074901073f01ede8ed0140aa0c91030300890c000716010906010203060003030600074c01054401060100084401820100060601063301569dd9d5c308fdcfde86af04a3fec0b0c10786b9ecc0e502ace8ceeaf70535e10bc4030200890303030003030303032f001a0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block57 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨257,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 94 0x84a01129fcbf4e70aeef79ca30d98b8f48d11ebbca3e11494fdfbcb051ff808c6030200892200051801060601055a01060100211e011b12010820010b2601080801020100051601060101030100090e0103030303050500200101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block58 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block56 (.cons rankEightThird11component_24Block49 (.cons rankEightThird11component_24Block42 (.cons rankEightThird11component_24Block35 (.cons rankEightThird11component_24Block41 (.nil))))))
      23 238 0x203020305000688d7db58dd9ba70282f2c90189cfbea1018287bd8d32f595c32bad94af72f7bae508209908ac030200894f8cc08179f6cda5018188a4eb579de793018fabd3f75eafbed90196bdabbd65c1969f081f8708a00302008920dab7fd1cf390d11ca1f4df1affbcfb1aaea189051eb20899030200893af8f1cf469cf0eb488dc6857f8982bd4beef0b90180f9d7d74ddfc5d30182eaacf1081d930895030200890201a6000f5601062e010501000906010203060003030600052f01051401030306030008270182010006060106160105d6e0fb0133bd0ba50303008903030303031200260101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block59 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],243,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block58 (.cons rankEightThird11component_24Block57 (.nil)))
      23 360 0x19b3c6c522cd8cf916a6cdb72799f0931af3b0d10529890997190006019e0103031ca1b38b0c8ea8973596a9d94095e8b10484e2dd699de9f32d8ce49f0f84a1b50824fe08f9030200891aead79144ffc2d535d4fafb7ad4acc316ffebc76ba9e4e907d5a3ed5bff9d8f0823d508ec030200891e9debcd19f5bde11999b68f17e1a6eb17859f990522f508e4030200895b9fdabf01898096db1eb59e9547858a8d5bad808965c0fb8779e8f1830183fcec810821bd08e0030200890203020301e1a5832be2f9ef2285ed810ecbd3a504eec6b7051cc208ac01b900066b010901011d019f01050002030203060028f5d3c10122da08c90303008903030618000930010386a0c99312e8959cbf0ed182a4b106a2dcb495028bc9bc870523a308de1e0008300105340105510107bd8f9fa9039a98e8ed09b9ddb4830188ddcdcf07a8a298e505228308d2030200890303052500072401030303030505001a0101000303000000000700
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block60 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨239,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 101 0x30302030605000d3c01083e0113e7d3ffa502d4dec7991499e8d8f70ebe96f0f30bd0adfcf1051eee08df030200892200080c011b12010820010b40010808010201000530010301000b0c01020100070101030100151a01030303030505001a0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block61 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,true⟩],645,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 103 0x20302000628010203020307b7069f0800061001064a0107a0069804000e2a01030100061201e9068d03000a1201051401be0683008203030700062e01030303030203068d05f60a00080c01068205f300820303000002030c000c0c0103030200310101000100
      (by decide) ⟨322, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block62 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,true⟩],549,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block61 (.nil))
      29 76 0x722010c4401c906d70300091c01053201084001020307d706c206000a1001020307d806bd06001018010203020307d606b200820303000d00050a0103030303030003030800370101000100
      (by decide) ⟨274, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block63 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,true⟩],459,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block62 (.nil))
      27 67 0x2030200141a01191601074b010c1c01060101030003030203079a07820a00061201091001b206f303000a1001020307ae06ee00820303000003030e00310101000100
      (by decide) ⟨229, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block64 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,false⟩],375,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block63 (.nil))
      27 49 0x1922011b1a010834011314010624018201000806010000000300050e010201000701010300030302030600330101000100
      (by decide) ⟨187, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block65 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block64 (.nil))
      21 131 0x53701057c0103030603000d2f0107d68b8309cec1ef069fd2810acadda5079bedb70538cb0c9a03021b000c1f01083b010a91bbcd0135fd0c8c030300890d0007580105080108480106440107410182010006060106330102030000000500112a0103b9b0eefd0134900bf507a3030300890303030003030303031900100101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block66 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨229,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block65 (.nil))
      18 284 0xc3c011fafdefaff21e988b09b229da4ceb52385dd8ae923b9f9a983054fc00dbe1e000f3c010f6c01208dc2a4f503acb8adb516ece094b919b4d1ca8b08bc9b98d905518d0dab1e00086c010901e1010962011281b4b4e90dcef1e6ed13e1e6cce30bb5d0bfef11c8c5a5e505229708d81e000634010601000801af01820100067e010cb2f4f8ff259cdfbff310c5b8d0c90cb49fead11cfaadf483054c900d991e00077901093e017be1a581018bb5b6a55bd1f88b0180dafcd301939fbef750f7beb963bc80dd2194809f081cfd08ab030200892c0006060102030600040005370105080103030600040006040106260108dfa0a909ddb3ed02f58ae30a9cbdcf03b494c5053fcf0cc603020089030303030322001c0101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block67 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],231,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block59 (.cons rankEightThird11component_24Block60 (.nil)))
      24 290 0x1a7e811e308b103030a0005018a01052b0106001cdff8ab11eb88b723a989b91fd7b9bd0ac7e8bf052d9909c31b00073501070195010802980102030203060025d5e8fb29bcf9c71baadaa92bb0c1ed1d9ea2cf0525a908f11f00062e010601000930010686ec9eb30f9bc78cdf0282a48a910afb89d0f50fb7bcb4a70528e509b20302008922000e3c0107baee818908add5f58d08c0e79de308e789ef8f08fa9b97e50527ab09a5030200892200080c01060801050100067701056c0111f1f6b18702b2d992830c8ebad3ed0d8cc48d8104aeec84ab0524f7099803020089220006530113a0eaeb2de7b8f729bc9cf920e5e4fd1cbac8ff051be20894030200890203062000190101080801060f0103030303030003030509000a0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block68 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨227,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 102 0x3030000030306000e30010e9bbcd2bf03a7f7e8db0b9ce3f9d507cbcd81890fc0b99283051eb708f9030200892200051001061e010a6201092c010724010d0c01091601070601020100052e0106010103010010010111160103030303050500100101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block69 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨227,1,false⟩],257,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block68 (.nil))
      22 263 0x60199010859010201000501e80119b6b8e716f6f6e324c6c4cd15d795e123a6e3cb0527a5098f1900062e0106010009320102ead48bfb0aa9c5e8c70bc9ae8da90e88fed6ed0fa8e6fbcf052ae009f21e000932010c3e01f3a4b1810e95bfe98507b380c08b0a93defdb703b19fd4bd0529e909e41d000b01a10115630105eff8e0ef07a385e58b0d8792aba507fccca7990de0d8edb30528f809d71e000a630124e7f9971e868cd31cf5e59d1ad596b119c4eefb051d9e08af030200891d00060601020306000303000003030a00063001030303030300000008cfa9e6bd06a9b39cf1098186a9df0eb0acc3bb1187ffd0a905229b099a030200890303052d00260101000100
      (by decide) ⟨128, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block67 (.cons rankEightThird11component_24Block66 (.nil)))
      17 203 0x30302000c6d010d8283ebd905ca81d2dd0ea6a6fdb301ee80c69f0acaa5f0f50527d70a9c1e00073f010801ae010737010303060021dbb0c14defede50b9ebaeb21b192d363fa8cb74ddefbb921a8d9bd0b8dc8bf082f9609dd2900082e0103030303000570010b868383b90ecda2cebd0f9992c5d310b0f2b3ff10fce2ab950525d509c01e000c37010203020306000db9abd14ecbe3b52efbd2fb59e1f0c36f94ffa73a91e0894fc4eeed1ac1cfcf0826f9098a0302008903030632000f1101030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block71 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,true⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 97 0x400061801096001061201b506ae03000a1201051401b706a30300061401083601050c01960100091a01bb06930300080e01020306a8068d0600060c010203069d06890082030300000303030303110019180103030200230101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block72 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,true⟩],577,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block71 (.nil))
      30 58 0xa1c01061a01020302030400073a010f24010e1601162001060a0103030203000501010300020300060c01820303000003030700370101000100
      (by decide) ⟨288, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block73 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,true⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block72 (.nil))
      26 52 0x171801112a01030100093a011d100108220182030200051801030300000203060006060103030303030002030800310101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block74 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],389,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block73 (.nil))
      30 53 0x1212010a1c01093a010506010203020300093201030100131401020100061b01820100060601060d01080101030100380101000100
      (by decide) ⟨194, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block75 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block74 (.nil))
      22 162 0x2032a8c1ec2060008230108f5efa1013db50cdb03030b000733010551012fd11e9f008206000643010486bdd704da8a9308a3999d0583f0b108ccffbb053acb0ccd030200891d000d08010922010566010b0c01020100050f0103030200052601030100054c011201010d3a0103dcdff78703e791b58303e8eeffad03ecaa948103ee87deab0538c90cb507bd030200890303030003030303032d000c0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block76 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block75 (.nil))
      18 304 0x20007029b01a882ab04adafb705a4c2b90792e8bd0889fbbf054e830df318000b029b010b0299010fe8dfb0bf09bfd1d9db05a2f590950fecd9dfc90bcffd96830521e109871e000e01b801062f011cce84f4c507adf9c5c109c4d6fc970df291e9c31088efa099054eed0de01e000701b50106580105018001558a93e724bb9ae31cae86cd6eb8da850c93dea166abc5ef0486ca8b5e9eb1d9081fba08d7250008210132d0a0b732ea87f332eeaebd32f6fbd132fba29b051ca408a503020089020306200009610104acc7f7df08c2c19dbb099bc08eb50acdbdf0a90ba6bce1a3051bb108970302008922000b410182010005260100078bb4bf08c6d89b02aebc9509a4aa89038c8e830545860d89030200891e00080801030303030300000002030303060d001e0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block77 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨211,1,false⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block76 (.nil))
      23 338 0xb9dbfb6d70bf4facf9303df95929d0ca0d89bb1048af2debb0526b20b9b20000767010b02d00105e8eefb06c49bc706d3b8a906f1f1ed07818ecf0547b30fa4030200891d000548010d3a01060100060285018207d2a8a0af0996e0998b0791d985a50387caddd90182c3c9f30525f20ad21f00073f010901e901030302000601c501060023afe2e749cfc3e34fffbecd14a59a855cdfb4a11ad594ef638faf8b21858fd90833990a912700072a0105630108bd8585cf0cddb4f3eb0db8929bc50eedcceaf90fc8aa92d305249509f31e0007370105700102030203060051c4e3b755a5a4b31b96f6bd6aaaa5f51cb78c91309bf7ff57e5cfdb6bcabbc9082aa309ba2b00063301060100054b01054501f6d2be9a89059a93eefecd01a7c694de8301de86cfd4ef068794e4eca5054cb00e860302008903030300030303030300300014160103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block78 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨199,1,true⟩],451,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 413 0x7edd0aa82fb0ae9d39bdbc706fc8cc980a90ca7d4d4c7ed08ba8e81eccf0522bd0b92230006790101a5dfd3cdfd4784b68f91379ff199ff17d6e7afdb07f2a2bac90521cc0b891f00062b01030307b1a0a48ef50b8ea7b281e9078cb9d5c2a70cfceaf8fba308fafd9cbbe1051eb00ae503020089030304be87fe93e10883d7ecb98501bfadaa86cb02d6c7f9bdd70ab28d8ba79d051cf80ad54e000a790101bfe1aefb990996b684809d3ff5e4feb30d81e0aec2df04aba08fc0f50519d60ab52200052701d3b884ccef05ecf3b8ea8b09d9c0d482a501f9d192f8d905e69eae90f30518c60a9f030200890db7fb83bfd105e19093e4b504bda981959b01f5dadbf6e751f3c9a7cd0517eb0a97030200894c00063101020306fef3e383d307d9f6fcb0ff0da7f38aeff10887b8c987d50dd5b4d7c6c70515b909f503020089020302030303030306fc96cde6cd41c3d6dea10deff8f68cef05f98fa0aa8b01fddab5b8d90513c209d50302008905a2a0d4879707a0f1a5e3d30db5f2cae3dd08a099ced1f10eb59af3d1fb05139a09cf030200897e005b0101000100
      (by decide) ⟨225, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block79 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,true⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 54 0x554011110010c1201072e0115160102030200060a0109180182030300000500060701020303030400202001030302001f0101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block80 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block79 (.nil))
      29 54 0x2030200074001112801101801122201062001060a010303020300050101030002030400130e01820303000003030700350101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block81 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,true⟩],491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block80 (.nil))
      27 52 0x71801112a01030100093a012010011220010606010303030303050008120182030200050a010303000002030600310101000100
      (by decide) ⟨245, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block82 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block81 (.nil))
      32 54 0x824010b0c010d260102030203000922010301000b0c01020303030400081c01070101080f01820100060601030302003b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block83 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block78 (.nil))
      37 199 0x303030304000501b101d68990dc9d04c8ff94beb1019cd8b09edf0582ba96afbb01d693b28fe90535880cb72200060181010ae7c5caf5c90ae983dad08d03cd9798fcc30ae9e2e2bdaf03cdf6a0e9e50532850c9e2300072f010558010adebaddf48b09ce81eff39707bcd6e5a0d9039a80cffbdd0188d5c5a99f052ab10be3030200890303038cd6cb8dd709f5c4f9ae9301849ceeaf9d07a8a5ebd5b10abaaaaaa8bb0528840bce0302008902030203025500054d0143010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block84 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block83 (.cons rankEightThird11component_24Block82 (.nil)))
      25 118 0xc310105d19bd909a58edd01f0b3f306a7869f08c2afb505418f0d8c03021b00062101086c01094b01e3d1d7013e8f0cfd030300890c00050801083601051e0103030603000b2801020329be1deb06000810010203020331dc1dae008203030000000f000908010601010300020304002f0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block85 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block84 (.nil))
      19 257 0x303000003e6a589014ad50ebc0d00091b01094d0105b9b9ab014bc90ea809000b4f010b01ea010490ded3ab01e2cd91b701b09fc6b94bc4b0bd1996e5bf05208a09a91c0009019f010b019d0101d09185014c950e94090009019d01050180017784bbf358c9809f53bf8bd178c4e7e949aba2b573baf39b44a1ade76eb0fecd0821ac08f825000821010fc4a0832ff0dcef0596e0810ffaf4a515acfeb7051dfe08c4030200890203062000094d0113ac9ac58b0281bcd89706b9b3c1d90fa9a194dd13e197fe9f051d8408b6030200892200082d010516010002ddb0bf01499b0dbb030300890e00080801030303030300000002030303060d00200101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block86 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨199,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block85 (.nil))
      21 201 0x30302000629010b33010b01df0105f7d4fb0143f60fdf030300890d00052401071601080801060e010601000901ac010303030303000303060027faf7b32cd9eddf0da8fd9123e99aa92f89a8f504b8a9db0fd8b8a745c9c68d0836a40ab82f000d6301820af5e28efb0da1c3ebc708d2dab5a90eb7b4d9ed09e8cba3cf0522df0a991f000c370102030203060032cbaf835581a5ef5adfcf8162b2db99669ca1a5689184ab6bfacab76defadbd082ce909de0302008903030632000f110103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block87 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨197,2,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 410 0x82101019ef0e201f7a3880288f9f60354bc0cb303030089030300001900080a0103030303000702dd010203030313f9ae8b1fd6d39721d0eed93f9c9db125c5a5dd4196b8f327bfc19f4390d4b5083c850bb30302008941a3e89110949e9515e1a2db1d9da8e320fbabe722eaada926c8b0ad28b7b1ef0839f30ba3030200890bb08aed10eed0e116b8c18f05cfc5cb0b99b5f90538d60b98030200893e8b91ff0ec4b89b4d85a3d513c2be8d2182a1c95283a9c70b80e0c33c81e8c10836ad0b930198000601b901020319b1f4831cc8ceef12e3ed811e93fca514af9ab7052ea60ad20302008929b991ad04b4f2e14c8ebbcf2f8f86b720cfabeb19afbec50aefe3f903cff6d3082db60acd030200891cefdea919f2b1cd09cff4e308d0e5ef17f493e5052afa0ac5030200892cecc28f139c9cab2ff18dc53595acfd06b489b951ea9e972388fad30bd8a8f10828b40aa8030200890e93ed950688c189269fdea70e8cbc8f0282eb832ea3d9ad229a88a14ebaf6cb0826c50a9c030200890201b80005010103010025010114160103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block88 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],199,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block70 (.cons rankEightThird11component_24Block69 (.cons rankEightThird11component_24Block77 (.cons rankEightThird11component_24Block86 (.nil)))))
      18 146 0x4a4d4fd013d9310b3030300890f000514010a019901071001060e01067f01063c0103000303050500062e01ead182d109acaa96b501a3c5d69b0c8d96e0a70484b2a08d0528b20ae1030200892100111801090e01050100092f0103030303060005d4b9d707d590d31aab989d1b80dff109809ffb052fcb09e3030200890303062600050701030302001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block89 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨193,1,true⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 381 0x303030301e8cfdba5b306c7dad3b3df4dc59eb7910297f3c6bbf509dcb7a3bda7051fa90afb26000602a50108bcb9bb85a707ca9eab94a30c84f5e8818d079190e39be10bcbe8a088cb051deb0aea23000a7b010cbe8deef9af07b5e2e0cfcb0de8e0b4d3e50c90d2859b990485c681deb3051abc0ac90302008908c4a2a6f0890a8a81e9d18d02ec8bb7d08303ae80cdf0af0b8dec9691e50519a70ab3030200890aed898c87b706e8a8b0d5f303cf838482bd0cafb7db9ed1099692aecb9b0518ca0aab030200897500062d01020301998dc9a38541cefaeab93384c38bd715efd3ce9307a59befb105168e0a890302008902030203030303031092a4fc999b10c2eebdeae70afdee998b8910db939ed3cd0b9692f9f3ef05149009e8030200890ca890f99ee107d9eca2b7c509e1c6d4ed8b0df0fbb9d8970ff8d5ec8ddd0513e609e2030200890303020310ffaca6efe302a5afe0d1cf05d58ee2a5a10cb4cce5ccc50fe4abe7a0970512c209d00302008901a6005b0101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block90 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,true⟩],675,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 54 0x554011110010c1201072e0115160102030200060a0109180182030300000500060701020303030400202001030302001f0101000100
      (by decide) ⟨337, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block91 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,true⟩],595,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block90 (.nil))
      28 45 0x74001214a01182201060a01030302030005010103000203040015100182010006060103030200310101000100
      (by decide) ⟨297, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block92 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,true⟩],491,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block91 (.nil))
      28 55 0x71201050401071e010b3201161001122001060601030303030300060007140182030200050c0103030000020302030800350101000100
      (by decide) ⟨245, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block93 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block92 (.nil))
      31 46 0x824010b0c010d260102030203000a22010b0c01020302000a1401080101030100050401030302003b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block94 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block89 (.nil))
      42 320 0x303030304000501d601ddc2d894cb04c0d78797d704d19ab9d89904f2a19ed99d0582e4d199df0536db0cd022000601a6010aa6b2a8dbff07b597daffdb03b7bbb89ed505fccab491c901feee91b0c30533cc0cb62300062b01030304ce819ff89908a1c9c6f79d01c4d5dffdb30a8baddab6df03aeb9f3bcf5052f860c92250006290107c597bdc68d04ecf2b898a10a88eef4fcaf09968d9ded8b0387af89f9d9052bda0bfb03020089030302cc859f86a104b8f68cc0c508d29088bd8b05afaec39dd709c8c8bf9a9d0529a30be54c0006310102030203000501a70105cffdedac9d049c898ad6f10aa8adfbcbdf09ecb1dad9fb03a490c8f3a90523c60ba8030200890203048af5a1c4eb098aa1f888f701aea78b96f90bc9f8a3aafd03edfdb6b8ff0522d20b9f0302008950004d010100030303000303030303000b00
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block95 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block94 (.cons rankEightThird11component_24Block93 (.nil)))
      27 121 0x82d010790bdef08b1fb8b05bec2a50982d9d9068fa0f30543930da503021b00051d01073801073901e99ca10140860d96030300890c00050801083401051c010303060003030307000505010608010810010203020321ca1de80800071e01090801060101030002032cfd1d91008203030c00330101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block96 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],269,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block95 (.nil))
      20 268 0x52bfdfb551b6e9896395aea756fe83af1b92a38368dcc8cd2cf0e8a10efaf88b082e9b09f2250008630102034db23d8b008204cd8ebf0148f60ed81100091b010a4801e898ed0149d70ec40800094801092d0103ff81e0cd01db80e0a10cf7fde8af4980a08b0be5fda899051ffc09bc030200890303062400097d0102a5c8a30149dc0eb009000e7f013bb18de5508bf6f913e5d9f76db2e89f1ad9a7d3318ccb9d5df392b174a6b5fb0822b1098a2500082101079efdb524b6c5c921c1f4a71bd8d1e318e480c1051ef508d50302008902030620000931010301000b310106160106bdfab9014bbe0dd6030300890d00050a01051201030303030300000002030303060d00220101000100
      (by decide) ⟨134, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block97 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨193,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block96 (.nil))
      20 169 0x4a7e3eb0139c410d3030300890f000c5801061801064601125001053401bfca82f4e14bc7de9ec503a4bba7ff8b02a8bac6b7d70581ae90989d0541830ffe2100065b010301000624010b16010b47010759010639010300030306000cc4ebe52dbfc8b942cbf7b73fc1f6ff0f95989354cea5fd24a1c7910c8b97db0837fc0acc030200890303063200051c01030100070a01020302030605000d0f0103030200190101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block98 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 58 0x30302000614010600030300000307000b0a010d14010f0e010203030305000600080a010a1001030302030205000701010301003c0101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block99 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block98 (.nil))
      20 80 0xd0e010f35012394dcdb218ca4a719def1c90b848c8d03d6d9af0522df0990030200891d0006060102030603000c2001121e01050c011a1001030303030305000b080102030303050500240101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block100 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨191,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block99 (.nil))
      26 125 0x1526011316010b37010901940103030303060012e0b49b10eea1e710c5f4890ff598cd0fcceaef0538c70ad41f000a33010c37010203060018ac9ceb14c8c0f7088edef912d6d2fd069cf0ff052ed909f80302008903030624000501010c1201020358c83cde00820203030305000e00181a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block101 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block88 (.cons rankEightThird11component_24Block87 (.cons rankEightThird11component_24Block97 (.nil))))
      11 60 0x934010504010303060000000203169d1191008203030303030014000e2201120a0103030200060c010000000300070a010303050300060101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block102 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],373,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 50 0x20302000d14010f0e01061e01090a010a2001050201020303030505000b1401020100090a010601010301003c0101000100
      (by decide) ⟨186, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block103 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block102 (.nil))
      26 202 0x249bb6f91ab4d5bd25bdf89315c1a4df20cac7b50526ae09cb03020089021e000501ba010203060300093f010e2f010499999a9d22be86d104fbe693bf03d49d8cfb08adc599e9052f840c890302008921000d01a70182030303000c2e0109a595afdf0ab9bfc6bb0ad29bf4f50b83d4d1e90b9cb180a305308e0bdf1e00102d0103bff68509f1dcb1f903ece7bcb703a5f490d308e3f5dab10530a70bd1030200892100073c010d0a01000002030303060700061a01151e0103030303030003030509001e0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block104 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block103 (.nil))
      25 225 0xe18010612010b37010701b70106290106001791c1d911f4ec9d07db95f30fa6c1bf058ceb95053eb90b991b000733010d018a0102030203060018a1f3c9189697ed088ba6c30887b2cf188eb0850533c70ab91f000627010600000071aab09b05d6e7f5e703b1b5be890889c6d8cd05e494a0ef052ca40cfd0302008925000b3801f2e4afa10595acf6e5068ffba0ab088597f3b708ffe69cfd052d970ceb1d000738010950010a2c0108f5a0c48f07fc9dd5eb09b6cdfd8502d489f1f9048eba9993052dff0cd90302008903030525000f0101101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block105 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block104 (.nil))
      21 72 0x3030200070e010652010830010610010b34010201001334010300000300050401062a010201000e1201101801070801060100050a01030305030005070103030200210101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block106 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨167,2,true⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 227 0x30303030400081c010301000701c7010601bf010601f7010501b4010501ed010203020307e7bbcf0140b70cc60303008904dab1b53bd0c2e901c8e5e70de3868f13f096a316f6dead1d83eec1208ab6cb083f9b0cc1030200890e96989116a484d513ecfa9b0efee5a70cc7daed053be30cb70302008917cd80e70a8edbe31fc79a8d3c92c2c503afc9a10ac2b3af18e887cb1ffaf1d908389d0c95030200892980cddd1bf4b3d13df3c4df3aff868739c4e6db14d196f51396f7c936d0a8830835d10c87030200890201aa000501010301002b01010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block107 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block106 (.nil))
      24 67 0x51401082001071a010303030300093f010c2001060100050101080e010203179e0f9d0082080006140108010103010005040103030200270101050401030305000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block108 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨163,1,true⟩],559,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 347 0x601ac0105a897e786b702a3c187cbf306a38383f8bd6195d7eed104e0d7d49b9b051a970afa22000502820105018201030308a9c5fec4e90bd7eff194ad0c9fcc99cca30daf84eabc8f0df6e192f4850517ea0ad725000526019ad6e4fbab07c38db4f6b705ed8ab7b1b902c184bca7bd6b81bee2bf0517b90ad02100062b0102030eaadf98ff8108a0b09f99a509d9dbe2e6ab0cccb2ea80b70e85deadcdbd0515f60abd2500055701050401030302030da0c2afd0db0ec2cbb0eca709c9c6eb90c90f93cff1ba8d0a9acbabdeaf0513f70a9e030200890d96e7e8c29705d2f5d1aed304b2a2cdc0dd01f0fcc5e4f150a9c1f6fb0513bb0a920302008903030303069b84eafdad09cbe8ffce810cecf786b38f0399a2ffefab06bab186d4b90512a70a810302008902030abef6daab8b06eef6ebcf970ec7ba8aa9d90dace4e5b5dd04b9cca1e79f0511b209f10302008901a500590101000100
      (by decide) ⟨279, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block109 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨163,1,true⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block108 (.nil))
      47 419 0x29ac8b3849308f5c19781bf5e989181b102fcc0b2ab95048bd4c380870537da0d9a2200062801049ebdfbf28f39a685ebab07e6b4b0c08503abf1f09bb9018ed0d089930533e00d8222000601810108d8beefa8eb05918dc1ebf709bcabcf88f908a4c5eac9fd02e1c1f8edff0530f00cea2300063001020302000601a8010ba8f6e9bf0693d6e7919b03ccb68688950997eddfa58906d0ccfe9c83052a8c0ca82200067c0101f6cbb0acd902aff9e5bfdd5299908ef30882ca9ae59f06a4e9c5b4b50529820c9d2200062b01030301b4c4b5e4f1078fbcf196d50889a6a5defb09fcf98eefc70af6e2c3b7ed05258b0bf60302008903030bb3dbb7d1ed04f1cbe0fec107d98cadeacf01d0c3f5d4eb04b884c2c0f90523aa0be44e00067b01030303030acc8d9fc4c5088580d4fdf90bd8f8dbf89706e1baafdad30ab5b2b6d4f1051fac0bc10302008906debbcfeba3018a83c5cc8f029fbec5a3e104cab4c4d38505dfefc4aad7051dfc0ba803020089088bacf49e9d03bbdcb1e8b106fbc087c6df0193f490cdbb04d3d7e6abe9051d8d0ba00302008902037b005b0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block110 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,true⟩],703,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 59 0xa16010a320102010009280106070102030200081601020303030305000509010606010303000003030600280101101201030302000f0101000100
      (by decide) ⟨351, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block111 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,true⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block110 (.nil))
      31 93 0x30302031c8919d108000a44011da919c104000816010a2001208f19920400122e010624010203020324a818c80800080e01020325d218ac00820800061a010303030303000303020327ce1883008203030000030316003b0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block112 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block111 (.nil))
      32 58 0x30100085e010710010303030300092e01180c010c1c01081e01061801020100061501820100060d0102030203000501010301003c0101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block113 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block112 (.nil))
      34 49 0xc0c010d1c010b22010203020300000600061e01030100090a010203020008120107010105050103030200410101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block114 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block109 (.cons rankEightThird11component_24Block113 (.nil)))
      23 187 0x1e5deabbec707c584eb96c305eecaefe6ed02c1d6f987c16b9cfdd7eb053ee70eab24000701b0010b3201120601051b0182020349c0398f0082020303030d0005220120790105018001057c0193b5c0d5f903e7b28f9dfd0186bcc09cd30491b0b6c1ff01b0bae7c0d50540e40dde03020089020306af9fc1efb503ffe2a6caa9058ad0ae8de707a0acbd94e308ab9ac4d8a1053d8c0dc2030200890303030353001701010912010303030003030303030900080101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block115 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block114 (.nil))
      23 262 0x17bde2e73181bba3268fae8d35f1ff8510ab93e12afff1ef05b986cb208de4d90836dc0ae103020089290006580102ba84f50137e00ffe09001001cf0104fefff28edb03ffb8a2b4a701d4fffbafc903bfd4bac78d01959c93c2af0539bd0fe8030225000529010001000925010f7301058686c10139f60fd209000e73012be8a4d703b0d2d332c49add05cfa4d52586ffb134e2ecdf549ac7bb63f6b4e90828db09f025000821011598f2a725a0ade30788a68d19c88de122e881cb0524ce09b703020089021e0005080103030303060500081901cabbb3013e800ef00800102501020303030605000719010789bfb1013fd20ebb03030089030303030312002a0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block116 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block115 (.nil))
      19 80 0x3030200094c01055e0103030603001264018201000528010d18010b2401083401071401030003030605000524010303060300051a01030100070a01020302030605000b0d0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block117 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨163,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block116 (.nil))
      19 61 0x2000846010a1001050e010834010610010508011b3a018201000513010504010303060300121401070a01030100070701030302001d0101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block118 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨157,1,true⟩],565,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      46 346 0x303020305acc7ca8dc902a5b0fb988d01e497ee84c361e5d3ddaf20ccc6c9e5051b970b952500050282010501820103030ac1dae1abd74c91c1de930cd0d093899d09a9b7ddefb107d5ebc3a2bb0518df0af103020089099dbab4e6d505f78dcdc5890389e8e6f7c70b98cf9a8c8308abaab3bec10518ac0aea4b00062b01020307a5c2cda7bf0ba0e5b28b9b0796a0d8ff950d9eb6e4bd890993f28bb1830516e10ad62500055801050401030302030af2d68480e50d97ea96999903d0f281aaf70eaab49fa5b304e3bc8ab7910514d90ab7030200890e9fe3e8a1e90cce8396d9ed0eeee3d5f2a3049a8187c8cf06bae1c6e18505149a0aab4e00065301030306d9b5a8aa9302efbbb5edbf07b6c2e68eb17abebccf9505c1c5ecf0870513810a9a03020089020307e0dde491b50a96a9a4f3e902caf4cc85e703b28de1d1a30be4dbd08ae10512880a890302008903035300590101000100
      (by decide) ⟨282, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block119 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨157,1,true⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block118 (.nil))
      47 383 0x30307b9d7d6f9f104c1c18b9b9505c7ddb5c3bb07d4968a948708dab2b4bcad0535dd0da1250006018301019591b1a99508d2a389c88903c789b6cdc702f0e183988307a5d2a2dd810532df0d892300063101020302000701a801d89996ecc108f98da0eea5019db387ceeb06b5d2afa8f70981e28395fd052bda0cc52200067b0108cacff083e706d4efd582e309e9cfa6aecd05d9ffc7c2a108eedf98ee8b052aca0cbb2300062a01030306bcb184e5cf02e382ddbdeb05e8f1c882c576abc9e9f903fc9ab4aed30526c00c9303020089030307bc91f693d30883a4c3a1ff069efffbb6f102d6b6ebe0d57292a3f5c70524d70c804c00057b0105010103d9d2eeaffb04fab6c5c6c7098cc883afa905cae8b191ed09dcf9eefacf0520c50bdd2300052701ad839adbdd02a1f189edb10ba0a2bb829f04e9a18780fb01cde0ad80a9051f8e0bc30302008909cd9deee8a309b3cdcfa98f07a891da91e1039199efe3850185ddfacbd7051e9c0bbb030200890203030351005b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block120 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,true⟩],685,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      43 130 0x4000a1001020319ab1895008203030a0005019a01052e011bdf17e2008202031cae17d60082020302031dc217be16000508018517b2008202031eac17aa00820d00060e0120a216f804000616010512019a16bb0082020322ba16b700820303020322d316ad0082030303031b00240101181a0103030200170101000100
      (by decide) ⟨342, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block121 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,true⟩],589,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block120 (.nil))
      31 55 0x2030200073401193e01081e01142a010203020006200102030200060c010b1801820100060c01030303030300030308003b0101000100
      (by decide) ⟨294, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block122 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block121 (.nil))
      29 50 0x810010712010506010816010822010b08010726010818010606010607010203030303050005060102030200370101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block123 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block122 (.nil))
      36 75 0xc0601054b018202033bc137fa0082020344d737d60082020356ac3790008203031b000622010203020300091a01061501020300000400060d010303000003030303030900440101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block124 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block123 (.cons rankEightThird11component_24Block119 (.nil)))
      34 271 0x48cdbb922a9b3fd0e83fff30bb8bbff1d92ac9505268109ce03021b00081d01030100091d0110fafeed0123f009b603030089020e0005080102030303060500081901f2b18f013bc80ede030300890c000c01da0102c4adf906cee5bd0680dbd304e4c7ff0496be95053be40ece030200891d00050a010801a3010501a40135d4b28ec7068cbd88bcc305d4ef8d8ced04e5d396adc104ae859afdeb0543a10e800302008902034190cad68b01b8acd2e49715daee9cd90697be88c8dd04f4eca4819f053fb70de3030200890303030302b0f696a7ed0182d79becc103e3f9bd838f2bc7deceeb038ce9ffe5b90539eb0dbb0302008977000901011b240103030300030303030309001a0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block125 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block124 (.nil))
      23 215 0x2030303060700076d01066701060198010601000501e9010303060300085301073501020306004fabfcfb1985df9542dbdec70338e80afb030300890303061c0005140118fb10a404000e140102031b97108d0082080005430109018c0103010009680101e4c2b4a5eb02cbe29ec7f702dcfcf0a2f902ffb293d8fd0390cce5b3ff0535890ff803020089030303000303032e000752014493c78958c5eecd16dbed8326e4e1eb62df82af4ce6acc120f580e50afcaaf7082aa20a88030200890203062c001501010a0c0103030200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block126 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨157,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block125 (.nil))
      19 80 0x30304000830010a5a0105130105040103030603000814010f3201123601062401060801020303030605000718010b210182030303030300070006060100000000030303030609001e0101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block127 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block107 (.cons rankEightThird11component_24Block105 (.cons rankEightThird11component_24Block101 (.cons rankEightThird11component_24Block100 (.cons rankEightThird11component_24Block117 (.nil))))))
      23 77 0x542010b4c01062f01d9df1acb09ff030300890a000710010822010504010303050300132401060101030000030005040103030603001512010203030305050005070103030200250101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block128 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨151,1,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 383 0x4d89997bfc303e691e1f2af05de98d4e0c109cea6babce50bc6adadaaf7051ca20bb123000602800102010005010103e79d8dccdd07a398ad80f105d4a194e49f02b6b2e4aafb67bbcc8ea90519dd0b8c0302008908ca838195c701e3b4e591c302ee8180b1ed058399b6f2c1068de5d292eb0519a70b854900062a01020309f6a8818ed52be9bd88c903a7b880afc7099ed586fdc30c9aa3caa4c10517d50af12400055601050401030302036bb2a5c3b708c6def884f309eba6b0babd0cb4b5a1a5d10dd8fcd9db9b0515c20ad1030200891192b4ffa308b389b4938f09e3b2c9abe10cc484f3dd850df4ae88f5d70515810ac54c0008540105b8b3a6e5f10d84e190c7d506e7cde29dfb09abdd85bec7038ec9d794ed0513e10ab30302008902030dcfa4d2cfa70ecff0bcdca304c58c9bc58d0f9096b1e2e10585b290cbcb0512e30aa203020089030303030cf8e0f8c28108f6f4d69fa50c9aa4f8f2ab12e185be98b71684b5e0ebbd0505f205ea05e5030200897d005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block129 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨151,1,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block128 (.nil))
      47 378 0x1aae5f48afb01ebc9ceb1c706aed8acaaa906c4a49fe1ed0296e1b5a0cf0537ee0dc22300077e01ccb0fff8871e96df8e830199bafffdad039083c1dc81048ba7e2cbab0534e10daa2100063001020302030400055001e5fae4b3eb0582dbb3d5f703f3f1e189f901d69ebbf1fd47b4e9a5ff052db80ce52100067a0179928c928d33f5bc87e103d594c8cbaf11a79482cb03b2c6a0c699052ca30cda2000062b01030301f3d7f8968505ac9eee91b907d792d8ccd701e48aa4db93048efe8f96b10528840cb22500057d010304f1cec3d2b109ea9cb8b695059ecaf8d7bb06f1ba9fce8702a5e8dfefad0526920c9f24000a7b0107e1ff9698e909e88cd3c8ad02cbaab288a30aeb93b2a08f03ceb190e0850521eb0bfa0302008907bf83a4a09f06c8a8eefafb0aa9b2c089b5068cfbd4a8a909ee85a5b6e30520ac0be10302008903e882f784a106dc9f9ae3c50997bde5c48b029edfdea19704d9fea981dd051fb60bd80302008902030303030302037d005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block130 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,true⟩],693,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      45 70 0x5010103010006019401030302000d14010716010c1c01020302000a1a0102030200080e01060801070e01820303030302030303090030010114160103030200130101000100
      (by decide) ⟨346, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block131 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,true⟩],601,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block130 (.nil))
      31 48 0x301000918010810010a1a010e2201020100071f010203000004000608010810010607010501010301003b0101000100
      (by decide) ⟨300, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block132 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],481,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block131 (.nil))
      34 53 0x30300000400090e010732010a1e010a0801081801081a01061401020300000400060d010203020300050101030100400101000100
      (by decide) ⟨240, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block133 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block132 (.nil))
      24 55 0x731018203020005020102033af93681008203030203529035970082020302035b9934ea008203030000030303030325002c0101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block134 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block133 (.cons rankEightThird11component_24Block129 (.nil)))
      33 264 0x65ae869f9b01a7e5fdbee721e4d7b58904fca1e6fbcd03f6a0c0f1ef05348d0fba03020089270010028a01020303030605000801ee01c4aac50135bb0f84030300890c000c01e50107848d93069aa6bf02ac84b10288e29505d3e2870536c30ef2030200891d00050a010801ae010501af0107a5ebffa4ad06c5b9a99b81058baccadc8f0297938ddeab5d86af9fb90545f70ea303020089020304b2b586d99905b4c2ddd29d06f9e4abf0b301e6ebc9f0df03ac8d988ef50541fa0e864b00062b010303088effe984cf05f8c4a6fceb05ca8fdbfbc504eda6c5f8f904bef1faf7d3053c910ddc0302008903032b00170101131c010303030003030303030900120101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block135 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block134 (.nil))
      26 181 0x63801030100051e0110f50bfd008206000508010610010722010203060002030303060900051401119a10cd040007140109200113b910b604000b20010f6e01020315d9109f00820303030b000701870133afb7e3168285cf32b68ca115d9ccb907abacc5328dd38b23dfb3974ec1d9dd082bfa0aa225000821011fcdc5f317fec69f22f3cad1149786b51f8c8ae70527c209e6030200890203062000053001030306030025010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block136 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block135 (.nil))
      21 64 0x508010d2201060100092601183001060c0103030603000812010914010810010301000718010512010708010203030306050005070103030200210101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block137 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block136 (.nil))
      16 40 0xf08010810010e2201051c01081001060101030100050401030306000000030308001d0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block138 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],319,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 83 0x70c010f01880106360102010007080107370182020302033ca6359800820303020353ab34a50082030300001900080c010000030304000646010601010301002c01010d1201020303030505000c0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block139 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block138 (.nil))
      26 90 0x2030fc10c8706000d1e01062001056301020311f10ba000820309000e5701254b0113e8c4f116c9dfb511c7ca9b07c39fe702c18acd052cc50aab0302008902030600030302030626001b0c0102030303050500300101000100
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block140 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block139 (.nil))
      23 68 0xc3e010b38010720010601000b2e01092401052c01063801061001080e010301000f180100000203030305000000000b00070c0103030303060003030800270101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block141 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨149,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block140 (.nil))
      16 50 0xf08010d180103000003000820010506010000000300050a01060100070a0103030503000504010303060300180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block142 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 58 0x110a010a2a010720010ca10ae200820203060003030203060f00280c010b1e010201000612010708010300000003030303050900280101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block143 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block142 (.nil))
      27 74 0x111a0105500103030603000908010e100102030000030306000640010301000c1401053001020302030605000612018203030600000002030303050c00151701030302001d0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_24Block144 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨137,1,false⟩],139,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block143 (.nil))
      25 72 0xf080111470128a9d3010187ca20e0030300890d000940010b2801070e01051e01050100082001070801060601000100050801030303000005000504010303060300280101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block145 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨131,2,true⟩],225,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      38 95 0x5160108019a01090e01065401064a01060002030303060012060105350182020302030203158d0fff0082020315c60ff80082020316cc0feb0082020319d10fc0008203030000290006010103010021010114160103030200130101000100
      (by decide) ⟨112, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block146 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block145 (.nil))
      27 61 0x5310182030331e6278000820303000c000c1401081c01061601051001030100101601050801083a0106340103030603002e0101050401030305000400
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block147 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨127,1,true⟩],573,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 387 0x8c88fa482fb03d5e1fd93c706af9584f6a9019ccba9dbed03f5feb1becf0521cd0cb5230006028301020302000502a801bd84d8e3a5059be4f8f3d902e9d6f2f6b70990efaafbf306dee1a4fed1051ecb0c8d030200890a88cc82989f018edab8eefb03adc480ddb507eb9790baa90a8a80d8a8e3051e8c0c854900062b01020309d396f2eedd02becaf58af10787c587fa9f04d68188d8fb099efb9bc8a9051c920bef25000558010504010303020306fac4f6a38f06b79cd6e1ab06ac80d1c1850695c8c780b9068aacc1e0930519cb0bcc0302008908b6f6e6aedb078ffbdde6a702e7d2a28fc906bcbe99c28d029494ddebaf0518fd0bbf4e0008530101fb8cc4d903ceb59eafdd08b5d4e996f305b4d2a7a59f0a9bf1f28cb50517bf0bac0302008902030aeadadfc9ff0a98d6c4bfdb07f6dfdff8d503b2f296eac90190fbb2a3c30516aa0b994b00062c01030308a5f8d9cee95acc85b6ad09b4c4eaeaa306f0e0cee28f0fcad9b4968505078006ad06920302008903032c005b0101000100
      (by decide) ⟨286, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block148 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨31,1,true⟩,⟨127,1,true⟩],409,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block147 (.nil))
      47 164 0x4000632010f810ec30400061201082e0112a60df800820203020312f20dec008203031200050a01a70dc000820303020314fe0dab00820f00085c0116920d840082058df6f2f4b709a087fa91f301d9fcfbd1bd06b0bbb190d108dbdacbf09b0526bb0ce9030200890498e78fc28907c18dfeaecd0887e9e696830995a1b5e4ef09dbfd9dcca50525ae0ce00302008902030303030302035c005b0101000100
      (by decide) ⟨204, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block149 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block148 (.nil))
      33 55 0x1b0c010e70010d6201050c010550010a1201020100070a01093b018203030300170101131c010303030003030303030900120101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block150 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block149 (.nil))
      29 60 0x102a010b16010d0e01060002000a16010614010301000528010744010a1e010a0a01061001820203060003030308001d1d01030302001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_24Block151 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩,⟨127,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block150 (.nil))
      21 46 0x1246010942010b320108100106010103010008200110080108100105040103030600000003030800250101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem rankEightThird11component_24Block152 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_24Block151 (.cons rankEightThird11component_24Block146 (.cons rankEightThird11component_24Block144 (.cons rankEightThird11component_24Block141 (.cons rankEightThird11component_24Block137 (.cons rankEightThird11component_24Block127 (.cons rankEightThird11component_24Block126 (.nil))))))))
    24 92 0x3e0c7b2f70687a4da8303a9effdcd048c8f8ad101aedaae9b0509fd03b702b2030200892400053801050401030305030008080108100108220105060100000000030306000810010601010301000504010303060300280101000100
    (by decide) ⟨63, rfl⟩ (by decide +kernel)

theorem rankEightThird11component_24_closed : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨31,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_24Block152

end OddWeirdSubproblems


open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H4 := by
  exact ⟨box_closedBelow_iff_raw.mp rankEightThird11component_25_closed, box_closedBelow_iff_raw.mp rankEightThird11component_24_closed⟩
