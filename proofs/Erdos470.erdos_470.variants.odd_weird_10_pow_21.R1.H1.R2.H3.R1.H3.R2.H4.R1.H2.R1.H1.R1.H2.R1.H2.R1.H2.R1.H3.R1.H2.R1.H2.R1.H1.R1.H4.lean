import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
  private theorem rankEightThird11component_16Block0 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 122 0x3030200085f01135901115701069398e0b707a7afa3e307f1bac5b90286b2f5bd02d0be979303e4d4dabf04aedffc950722a3f64bd4030200892d00082201080601183d01030301c7023f48074e1201b9300b18140d040c0a02011005021900060a0101bf020100000303070003030303070f00120101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block1 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block0 (.nil))
      13 241 0x303030304000601fc01054c0107008100000006000901d6013de1969102f59cb58501c481a0ff03d0c1b6db029fa6a2d504d6e1c1c903a5c6adc30712f797389d030200892c0007019201bb01000801920101b5024b1c5f2564311818154b151c0c05020013000f01960101ebf68ef110f3e9e501b7bfb69f4ed284fb01f59dd1b51a9baca901c0e6f8e30707e48424860302008901a2b185b9f3708fd6f1cf56feffcdbd02a1fb9dd0d10288eac6acbf01d6c997e49b01bdb8c0c0890709f4b19703cc9e030200895e0008120101b50201000500061c01070a0108100103030080030307000303070b000e0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block2 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 196 0x3030107008101d10201000b000906011877010633010490ab90ef0489ac9bbb01c58b90c101b08eb0a503edb0c5eb03e6b1d0b701a290c5bd071491c339a503022b0006018701030301c90201d1061e34272b0c0910210a0501c70203000001c51a00080a0101bd020100000303070003030303070f000d010106450101e2fbfdf101d5e5e8e501cf9ade9f01a7d89efb01a18d94b50193f6ffa9018dabf4e30708cbfb25b60302008901f09df99eb7010ac5969303d4f9030300893f00050101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block3 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 111 0x3030601a80191043a01b01d0201a72103010c1300050801080100084201df04010004000f0601175901083501d70100061601062601030301d50401000001d10a00081f015901912c06035a223e252102790c0e0007160101c7020100000303070003030303070f00140101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block4 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block2 (.nil))
      13 107 0x303401602018e481f3617242e0d0e0c00000050050b304f162b24240a240d010b01011024000e4401c10401000001bd020100000b00064201000001b5020100070013380101bb0203000518010e1e01030301b904010000030300800303070003030713000e0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block5 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 174 0x3030303080500062001dd020100001d324868154f3a301818032106070e00000003031900073a01d30201000001cf07000a0e01000001c50201000003030700030303030711001601010001e6bddba92af9abfd579dc3e74ce9f3e3798e8bcd01d1d6bba101fdfad38b0709d2c726f40302008969e791caaf02a8c8bfbebb01e481ce84c10190c7b690e54c80c4d6eb028ae1f2caf701c69b8190fd070bb0b29803de9603020089000000006200
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block6 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 134 0x30301d50400060d01d40100050d01cb010006018001ca0402000001c702375b01da731601260f090d0a05021600060a0101bf0201000006000b3201156f0101cd020100000107008101c30201000003031200063501143f01050d01cb0401000001c3070005080101c20402000500090c010608010080030307000303070900140101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block7 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 107 0x1f10201bd502e3a344e0134145e1a190c0501ef02031600052c01e30201000005000501010301000e0101061601010700810400091201ed040200051801080100072e01030301e10401000001db0a00080a0101d30201000006000a060103030303070500180101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block8 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      19 136 0x3030303181001a70397631b0c0c0c010a1100056901080000000287020100000106008101f9020100130019060103030303070001c9020e2e125650126c09302309050c0501c702031b001a0101063501030306ade19fc303e8d7cfdf06eeaca5ed07efc2b2c102a4e48ccf08b08db8eb02e5af92f90727aeaa4ece030200892f00050101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block9 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block6 (.cons rankEightThird11component_16Block5 (.cons rankEightThird11component_16Block8 (.cons rankEightThird11component_16Block7 (.nil)))))
      20 135 0x30303030800000001fb0a00061101fa040200000106008101ed0b0005080101ec04020400075001184a011f0101061201000001e90201000001dd0201000d00130601030303030705000d01010c3b010303028aceefa50399fdc5a903e1d4f0ab02a6cbf8b702eea3a3b903fdd1f9bd04c5a9a4bf0715deae3ab5030200892f000b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block10 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block9 (.cons rankEightThird11component_16Block1 (.cons rankEightThird11component_16Block4 (.cons rankEightThird11component_16Block3 (.nil)))))
      22 150 0x30303034842018101e61952327a09190a11000542010800000001e9020100090019060103030303070500130101095f01fd9188ab0124bbb44d8c0a000a48010842014caaecd33195ddaf01f9d2cadd01a8939cf102f0d08a9f02d5bafafb71e8fea90701ada50fa603020089000019bff7eb010793fd2397030300893a00091001070c010501010504010303060300120101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block11 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 125 0xb4b010a3101a3040100000414071b310501bb0108000000081303132a7e1818040137060302010110000000002700091a01028f040104000501010504010303080300050101054301ff040103000d4301053701180a0106060108190101cf020005080101ce0402000003030080030307000303071100220101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block12 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨127,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 112 0x186d0102a902301a580c082a70070c0804010c0502a502030000018a0113373e486c240a12180e05020e27000757010295021b17080d024b161f280c0a030c05020000028302223e512020442e03080502810203002600180601070c0101d10201000003030303070b00300101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block13 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨127,1,true⟩],131,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 158 0x501c201d1040100000500170a010b0182015f08117748241f081e032424061b0202101100051b0108004d4a0183112a0c4f26105b0a0e00070101070a01b7040100000500052701a10401000049300712233b1c450f15486b01010e0000000107008100000000028f0200000303028e0402000002872e00080a0101f90201000006000f0601091001030301d70401000003030303070d002e0101000100
      (by decide) ⟨65, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block14 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨127,1,true⟩],137,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 193 0xf0a010a0194010601be018544161101a81e0a0e490b0c010c0000002c018e562a2b3221260a18181502020e000000100501b0200e2210100c050a3000060101060e01cb0100063a01080100057d0102b102010000029d0210220e1d206020020b02011018090e05029b02340c01b1030b1428101f020a0504000002952e00080a01028502010000060010060103030200052201e10215290501951102381d201f01010c0501df0203000001dd020100000303070001d9020125002d0101000100
      (by decide) ⟨68, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block15 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 186 0x3030200175f01083b01e502344a7924055b2a1c12090a0502e10203000001943e3d3115280201b46006010302010e2500050101050c01c70100050c01055b0102b10201000500180601081a01ed0201a70663019e360b010502010a050200000303030307000106008101e502651e3f0257290402011814050c0501e3020332002c010106310101f796c6ad03e08593d14ce0daa301ffd0e28f02f48888e1559af68501c9d29cd7071efcdf3fd9030200892b00050101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block16 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block15 (.cons rankEightThird11component_16Block14 (.nil)))
      28 203 0x11060107410102d302063f01c724485907121a050a0502d1120006490102b7024e044a0a121d600a26186004080802010101120502b30203000002a302012100062401070002000701010301e5021201bd0802352b3c5c04010a0501e302031500056401030100290101064601f4edbeb97ee2fccd43dddbd70289d7d49301ced2b39d58c7f1b11dc2d0bb0710abd12ea203022600062f0103ff020005080103fe0402000500050401030307030005170101ffe3c7e1c501109ba5e60489b3030300891200070101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block17 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 252 0x303080300063201f10100063201f00402000035145d322f3c3e2238110a00000040261c4320261501ac2c0602010c00002300084101d10100064101d00402000001a2120369070189481917181a165301060401021200000014095e10304d033907010a000000002c0006720107019c0102b9020005018a0102b80402000002af0800076b01052901029d026c6b23160c361976070d0a05029b0251771a3a030321093620523018010e0504000025000c060108320107001c2901a33101893b08103c0606010c0000001400061c01051f01f10401000001ed0201000003030700030303030800000001e9020000030301e804022200250101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block18 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨127,2,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 133 0x18600102f90200060d01f80100050d01d9010005620102d80402000002bf02235d01820e0d06214a5a2f0d0804010e0502bd022c312f040f2701ce18260a480c0b020e0502b9020500330015060103030700030301f5020e20236e054645750f0d0a05020000030301eb0201b5180185102f0d262b4a010a0501e902032f00330101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block19 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,2,false⟩,⟨127,1,true⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 172 0xe6d0101060081000003910800067f01900402000014141607018a1b0197256d486c240d5306040102121a000e2401eb04010000240c10018f0c019612167a6c3c7824010e00000019000a700102cf040100050018060107130101ff020300051001fe0402000003030303070a00063501f5040100002002d15f6c1d0a21060c5a02230c00000033014f01c35201fe212f230d02010c2500050a01080e01030301e5040106002f0101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block20 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨127,1,true⟩],151,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 174 0x30303030106008108000601bf0103b10200061101b0040200000106008103870b0006670186040200055f01054401e50201905d3347110b14060a300b1d08010e0502e102030018001806010b27010107008100000000028b022c018d480a6523381c043f01010c050200000303030307220007250102810201000001921d01f5540e263c682e018c060216010e00001a000504010303080300050e0101ef0201000003030709002c0101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block21 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block18 (.cons rankEightThird11component_16Block17 (.cons rankEightThird11component_16Block19 (.cons rankEightThird11component_16Block20 (.nil)))))
      13 135 0x3030992dbcb016b930abc030300890f000e5b010c018f011001a10101bc8ceefb05e9e6cdf704afd29db502f4dabaa901bac689e705e89fe8e304ae8bb8a107388bb355db030200892d000a32010840010e52012601d4292f460d3802871a0e0a030c0f000b3801030304db040100000800180a01060601030307000303070700140101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block22 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨127,1,false⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block21 (.cons rankEightThird11component_16Block16 (.cons rankEightThird11component_16Block12 (.cons rankEightThird11component_16Block11 (.cons rankEightThird11component_16Block13 (.nil))))))
      19 135 0xe06010c018c0102bd02062f2905018d1d492316019707010c0502b902240a01d8481a2707010413312d18030e0504000002a7022f065b0a01b54e0d0f02243c0d0c0502a50203000002930228262301931455480c1b4401010c05028f0203000003035c000501011a4001800100180a0106060103030700030307070016010100030300000500
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block23 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      15 143 0x30303030692dbbb028ad2f703f5ebb5079ac4e901a7a3e703e0ef8f04fdd4e305cc87cd06e8eda107b7a08b0a21bb098d030200890aeee4d6c9078984ab9d05969495c717a4feafc315b28e99ed11ccadeec10fd9bdd8eb0702f08d1e980302008900000065000538010c10010303030300070e011008010606010000000003030600010400810c001b0101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block24 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block23 (.nil))
      15 395 0x602f90166a3810129e009cd08000b038001829593fd05d8ccc5e1659ed6d32bb1dbff02d6cdb4f10ebb9ed502b9d6f7c70702a4a319b50302008902a0b1abdf04d9fdbfab05f6e3c9910da3c883f50ec0ae8ddb10f9faa1a71296e0ab8d07198f8354a752001101c1010501fc0104b6d4f506b3ee9b06e6c08903288509c9030300892fdaabd30a99c8f6af0f8ec09bdd11f4e3d3f116e9daf99f05fca19bfb0af198c1a90703b8bd1fe00302008941000672010fdfb588ef04c0a9a6fb09e8bfbe8113ea8cb8a503a2eabfab0aadddb3b30df396edb70fd5f3cab9139bad84bd14fe89e1bf0a0298a719aa0302008911d287f1c50f83c4acc90ddca2ca8b05f0d7fb9704c9b698d901faf2d3dd53d0f19f07188bad54816400063f010c6a011b96cad510f8dde927e18a8b0987c3c71fefefe906b7909115d282fd1d9fbcb32cbaaf9f3487e8d50a6ada0fff0302008900000203063600070a010303030002030600030301bba3ef01228e09910303008903030300030301070081210006080103030200150101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block25 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],259,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block24 (.nil))
      15 537 0x20302000604010600020304000604010600030327f283d53edcfd9926eee9fb24e8b6c70cfaa3a904d4bf8123e59ced33adcbe30bf789cf1bbfb8c50a5c860e8e31000901f401d28aed048c929104a995e305d7abcf05f4afa1069b89b906aeb6c506b88d8b06cbba9706d590dd0a2c9d09e4030200890e98a8d3af17b981e3bb02c2adcbc104ddb89be509ade4e3eb12cebdf3f7179eeabbfd0703e6c620b959000a0287010be2e9d7fb13ab9bcaf70296a184b503f6a39da907dabc96e70ce0888e8f0fa2ee89e310c4a187cd13878783a114a8ba818b0a02b5cf19f10302008921b4b0e3eb011acdef55ed030349000c02a4010601ac013cc486cf0bc093db1785b8a11496d7c51fdbfc8b1788ee9336e6c59722ce92d942abe9dd2e93b79f0a58e30dfa2d000647010303030303ee02e600824fae81ded77cdbb9836fd8fdf0d91aba80ca9d018996a381f354f5b493bb3ae4fcdc9f2ddce180d113cca9c9b506c48dede70a2ad409d64100062e0115d993cefd11c1f3c0e102aed997d30ff88db0ff64f387f116dce7bdd507c9cd94c70703d59e208c030200892c000672010ce0e0dea147bbbad50594fbdcef0bb1d7c28b0fff97e4a50effe0ef9d03e5f2c0d913cda191b708b3b2e2f302e6bbcbd10a02aacd19cd0302008906d0a0aceb0dffc5ada711d797edc5029ae08ef905f2b2cf970da1d7cfd310f9aa8ff10719d4d554f5030200896800080a0103030200110101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block26 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block25 (.nil))
      17 374 0x30302001101f601f388b70139d20ab50303008909ecccdd0104fa8e22c6030300891a0006640102b9c7c59b0586e5899703a38f8b9504f69e97890392c8998705dfe5dd8303fc8fdf81070393c31bc8030200890feddbb9a914bbe884fd03fddafae711e880dde301a9f3d3cd05f8809fa11b8499f58b0722d6e25bb556001001f3010203028901fc00820800060c010576010653010504010203060011ffb9dfa1df2ea3ffcf81ab0dffc9add39105ffe8cab5f514928bc2a5db01fff898e7a710929b90d78d070fe505d00302008903033900053301000002000704010600030303030300030301dc86d901318f0a85030300890303028d02890082030306220007630103919bcbb504f0accff902b8879e9b0185dec3e7059d94fa892cca96cd04c480ccef0702d7ef1aca0302008922d18af5c716c5c4bfb323a4f4d4a924ccc891ed0be1d1c6e325a0b1f0cf0cb5bba5c5071dc6ca589403020089590008130103030000010300810303060b00140101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block27 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block26 (.nil))
      13 631 0x2b5d0f1e794e902fce2fd86c6b777dbaca2aeb32ff9aaafd6b301be9dc0eeb9cf0285afcc8deb9d029cf0a8a799d102e482b3c6cb9f5efae2e2b39b01a68cee81e4e90a0eb40587030200894c000901ab010501a70108019d010190a793013fef0ad8030300890303038c02ac00820303060019000801a20101fc01ef0082059e878b87638da2f301bc99d6e905d2e48ead3eddf2a301f0f6da8f02ca838e850703bf8f1ca42d00062f011694a7a9cd0990ffdff115b4bfab8313f4efadef2098aef981139587afa51fb8c6fab70726b6a85de603022b000e028f01020302ad0284008203030a0006038801060100071e0129e49ee30e9dd38d2cc2aeaf030181c00fad12000701d5010502e40108f1039e0082199e96aae775fbb5979366a896a28908b4dce3cd74e59ac5830d9eb3c4cb55bedcdaef79cef1a68145ebbde5e569fbd2b0f70a3e9d0ad23d00065f010cea88a2ab02f6b0c8e713cabb80850bbdaa97b906c3beaad7129ddcf5930da3f188b10761e40dab28000501dd01c581a0ad01a9bdc0e9d101d3f9e0cea301cbcf8ce48f01f68bacc8e143efd9cc856eabf9b0d70705acc223a6030200893000082f0109a4e0cd07b9dbc3098786c10303b3cd1c94030300891af3a0fae10125b7d45db203030089250008019801030300000795d2bd03d1a3c368a0e98f2fdaf9ef28d29bfb258ded810ff3d3a50cafa4ab05a6c6b701e297bd0a199906e20302008902c081b9c5f102d1cbf4d1af1098a0b78b02a9bfd1eeeb02ccd4c885e702de9f8391a563959ba4f974dfd6b0b70197f4ccc7b301a9bf87d2f10a52b40c9f0302008954fe96e50117e99e4ac00303008900000303030003030303030190000c0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block28 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block27 (.nil))
      12 891 0x30326a9edad33eec6d106e0a3a32faeaf8f02a08be11cc8e1f90fe4e58523ab8ecb16c791d72a8dbb9d0a01878e10bc0302008934000703ad019cf6f103a8b7df02dfe1f50345e80bb50303008903ddf8ffd101e4fdabc568bfc1bf0de2dff59b0ce6a28b950aeda6b78909f0e8cd83076dda0ea7030200897fd9baf3b701a7a1a3aae301bb8597c6b92ac8bea6bd3eacb2c29365f49af9bf79d88f95950705fff825ee6a001003cb0102d0029100820180f5c1a309fe89f0bf0ebcd4888d0acda1d5e10f8bebedaf0ae7d4a29708d5c8bccb0fa69eb9e50d9492d49904b1b0f1b30a048be01e9a3e0008310120d28dee810cbfb095b5159b94d98f23f7c98fab078986f38518c0cffab9219cb4be93072d81a4649729000602cc010c03a2013bdab8a74e84fad91587d5bd21b8fddd468e82c158b8c4f30b92ff9f1dbdc1d14292c6b554bd88e70a208207a12d000503a201d6e49fbf830188cfd7e2fd02a2ae83b9f1029882f4b5917bd9e4fd852dc59da0ff01c4d8e596db76c49dbad50290a2c991c901c28e81b5c30a68dc0d910302008940f5e6d7011ea2e44ff5030300894f000b03d5010701b70109838dd50ac5bfbb15ec97e9030189830fff03030089160008019701019ef7b101eabaa502909bdf03f2e4bb0498c5f502ebfeed04e488e90391e0a70589eaa303b7c1e10a46c80b8b0302008909fab8d0cd11aaddb2f1018db4ec8303a8e89aef0780facc810eb19faea51289b1dfb7076ef10df3030200894fa3dcd89b019ba0b3fa973dd4d6a8951ab6c9c88901c3fefebc8708e7c3988301b2aff88c810706889d24e30302018b00095801050296010fa5addad708e5cccf830ddacaa1990ac583ae9d0fba8180b31eadadfb08fa9ff4df0593ab80910def9dc6f50a88a8d2a70a03edfb1daa37000601cf011af0d08c87012ab9d061a503030d000601be010601ba01000057a1c4cb60e5ceb510cca18945ebfda958f490fd62b89ae738af94e341f39ecd54fbb2a15ebfbc8b0a1cc9078703020089019ca3e6bbf702af94d09889028ca1c8e6ed02bddde8c6cd029aeae195b16586f0888302c582b4ddef018f9ec3d0c16cabbc9fa501ff9ca5fbb70a5dba0ce10302008902030fa1ea92b317ede79d8d2985e1b2c101e7c5c28112ffbfd7b51bcbbce28f149edc998b1cead9a3e52e82d3b99936ced0c3f30a1b81e24dce030200890000000003030300030303030301c100080101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block29 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block28 (.nil))
      11 573 0x3030eda9cbb24e0e5b716cfaff526b9d6e918a8a1a72781fccf2eaeeaa318f0c78d209db4e10adf91cb0a01858c102f0005048101077d018c969703a4f6d904a4a1f30344c50bcb0303008910e2e084b70af4d6cfe3118c91dbb911def589bd05d9b0c9931288a6e0bf0682e2a095076bda0ec43c000501ea0191a6f3b58168a4b1c4b553e390cc8f01dfefddc0ab01cbaebcc88501a2abfad7b9018dead9df930705f1fa26b92d000b79010501fd010ca4f285f50685a1f4b902f5b9ebdb0e8794a7a70af7ac9ec90bdfd8d0a104d7dc8d8d08cff0c7c301c7f484af05c088bee50a0492c21ed638000831010ec9baf98706ecbad8f302fdfac8e911b1a0c8ad0dc2e0b8a305e5e0988f01f7a08885072eb4b265dd03020089000000300007029b010303000057acf6d138dbb8af56a39aab32a18ecb4fe8f0c73197b2a52f83f9d910b2bbb72dfa9db30fa8df910a23ae07b00302008901a083e1cd029de08cfb049998e3d7029c9bd3d70497d4aab35fa084a9029bb9b785039995e2b35ebde7d701dc9a93850a73d30dab030200893aa8fc890121b7955193030300890000030303000182000801830107b3f9ecff04d1f3dd8b03a0f0d59102bbfdf9d5018afaf1db049fe19fa305ea94b68702eede97a904b991ae8d01bddb8faf0a218d079637000640010000369a93fdf14abebcdacf73878e948b0bc58d9dcb348dded78748b287b3e533b4a29fb947d8cafc9770a19cb5d30184c5c592b10a158805dc030200890303030303000045000504010203060300060101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block30 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block29 (.nil))
      17 407 0x902b501b1b1dd0141c00c9f08000602b5010495038a008206000e02af0102f102ba008204af9beea903f1c5e5fd01b4ecf5e704b7c6b4e301faedc4cd01bd97bca103bc9aa48b0703feeb20b22f0008310111c7f9edc32186ff99df1681aebfed1ef497e4c113eec78acf23adccb6eb18a7fbdcf9072bf39b6bb929001402a7012484c2cfc10cf3d3f9df4ce0d0e4fb24fef4ccfb64ebf1b8974ddb82e2b53184c4f6c919f3d6a0e759e0d38c8342cfe4b6a10a1eaf06c237000d4d0105700108450101ecd6ead101c48bd0af72f59beb06dccd8b01c493c3a7019bc8a98501b6d2b699018e879bf73cf0e7b314a5cd910a1a80069d0302008937000901a10105019d0108019301018c87e70145a10bd30303008903030f00060182010870011390b38b04d8b698c704bfd28ba503aaf9bbd9039295aeb702e0cd93f302c7e986d1070493b21eea28000830010dacd9d1f912aaadce8d0284849c9710fd8090d356d6dedd05d4aadaf11af8a888fb072e88e966a1030200892c00060101060601000000000400060101030003030605000e0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block31 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block30 (.nil))
      13 546 0x30316a5c4a525ef9aeb28fdf8f903768a129913000a02fa0101e8cebd03c3cdd303efb3f10340a10cce030300891ee1be9d0f85b185810784bc90b3059bd4dcdf0ccefcc0910c81afaef50480babaa70764fd0fe8030200893ff0b0f7cb02838beca18701e18fc0d2e515a5bafd9901fabda1f4f701b6c4cad8b30194c89f8a910705c2ed29eb6e000b79010502820109a89ba1c709e78abbb30a86c288a90bc38fd5ed0be2c7a2e30c8cbc89ab0ca1b6bccf0cabf3d6a10cc0ee89c50ccbaba3970a03e6d521b003023a000701ba01f193f18d21f7818db10bafd0fbc31aaccb90af03e59afec121eb889ae50ba3d888f7072ba6bc6ed9030200892c000a02a4010601ca010fcab4fb1ebae7853c9bcb9943f3bdb914efbccd23dfeed7309db6933f8de89d1089e7b11efa99bb0a31b208832d0005019301d8e8bcb701f4dfbc99028b989dcd03bedea8ed03d5978aa101f18e8a8302b4b8ae9f50afae8166e88fb502e1a9f1870a019bf70ec20302008951a6ab93012d89d258a70303008900480005019001030002000801840104a0ad86970482f68b8303f49acdb9039bf5dbfd038d9a9eb302f9caf6fb02efe3a39f02eaefb9b102e187e5d502dc93fbe70a27ac08bb030200893b000544010011eca1f8994bdbe8938758ea96c3c35b8cabc28301c9fbed9f3bb9c2888d62e4cd99c13683b5af8f4391e3dfcb16b0cbf5990a21dc06e00302008903030303030000430005040103030603000a0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block32 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 439 0x30302000601ab01088904f900821f96f3de95519a9795d918a084d7bb0ab2a6ca8723b3f8a5e90e8ea2b9c103bbb7c3ad278ff495a31cbd899f8f4091c5f1850a39b40d8d3d00085e0107a8fc90a10e95d5bcd50aba87caef02b8a9b08b0d80d0cea505c9b4ead901ede6f8f3075cd110b70302008920adce9be701cb8091aed31995a0b2890ae4c4decd608de6a88303cc96f4ef58f5b8bea5070588bc2bbc56000b770105028e016da8f1930ad9b989ef09e2aec69d0497efb0b103a0e4ecdf09e8efd2c701b2cfe5bb08f1e58ef53bc5a1e907fadacba30a03c8df22d6360008310106f78adcd1239181acc51eb8e9a4bf02a7d8f49b2399e7cc9519e9b7bc8915919fb4830727fba8738129000801950106019101060198016c87970136d008ab03030089039ea6e69303aced81ed0eb1848101f794bfa10294a0f6d502a2e792af02fa8cb8cb0388d2d4a503a5df8bd903b4a5a7b30a0198bb0f8a030200890203288799fadf2ca1bffbe134d68bfde50291cdfbc50ac699fdc90ee0bffecb27fea484d72c98ca85d934cd9687dd38e7bc88df0a2c899b5bdf0302008900018600050e0103030300030303030300000000000e00
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block33 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block32 (.cons rankEightThird11component_16Block31 (.nil)))
      16 486 0x801b7010184d4a9cb9765c2e8acc355fa87dd990193c9a1c8dd018480c0f9b364eeffdadf55a69f8bb50739a40d98030200892f000803cc010601000b01f901028c8db3a101e4b1abd501d0c3a7ef59af918b45c18da51de585d909f781f30703c1c522f4250008310118b6caabeb21aae8d8a712ffe4bec5089298e3f91fb1bbaa9702dbb2f6d319fad5bcf10726d0f973e403022b000e01f40108018b010602ca010601000901de01030302f8a38302e398ad03c2d38f033cf90ced0303008905b5b78ca30ec1b4efbf049baaed8d01e792aee106ad91a0af4d868fcb0593858199075fe3108e0302008979d0fb97f50ff2b3acb95ecd98d9db28c5d3dda777a0b98ac90dc1f19f8d5c9cd6ccaf07059eb62ad003026d000961010601c7018102da008206df99f5f908b9b5b28d09a6c39097029fddfcd3038cebdadd049ea8d89504e78796f1058bb6b69f05d494f4fb05f8c494a90a03dc82228103023f00061301198ed1cec90129b8b870e5030300890f000a73010667010191f2e50134c508970303008901b58e96d102bdb491cf0180f6bc8304a5f1fb0294f1e7f7039d97e2f502b4e8add903bd8ea8d70280d0d38b0388f6ce890a019cbc0ee50302008968f1efd5012d9dad59fd030300890000000003030300030303030363000c0101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block34 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block33 (.nil))
      15 335 0x1dac5caaf0397918dfb4ba3cf8101d6f2f98502b598daeb02a4efa7d347d0fdd703839589b901a5f6dfbd37a7cabf0a27a70ae40302008938000644011a89f998c10ccfef9f9f30fcc99afb17bdf3d1bb3beacdcd972eb0c3d3f51cf4f5eac90fbaebf1a733e7c5ed8326adbbf3e10a318f08cd37000742010601ad010504010201000501cb0169cfe0e18b1acaf9acc70181d8e3b2e5239acaf5d9018aa8b4fbf73ba3cdc7b313e199ed910730c80de1030200892e0006780103010005640102f2949bcd0288f891f103b785d1837bb1b3ef02a9bef38101c0a2e9a502eeb0a8b7070392fd24b40302008902d9dcd7cf23daaaa4db0ed0aaaba1739ef2c511b3c5d98b0ce9ecc6971daa93acdd0722d0e278df0302008958000a3a0103030200051001030100051b01091f0102efceb10138c1088e030300890303030303120005040103030603000a0101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block35 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block22 (.cons rankEightThird11component_16Block10 (.cons rankEightThird11component_16Block34 (.nil))))
      14 575 0x604c20123fb0ba500820af590febf0387ffc18b0b94dce2b10bd3f4aa9507ddabcbbb0bf3c08e8707fcf7afad07039aa12fb32f000c02a70104ba9badcb03e5deb58703bbbff8e501be898f990193ead2f704808bad9f3faddab303d5ecf0fd158f9e9103abceb4db0a02c8c825e8030200890da2cfb5b922fbd7a7cd1b8387f0d710f9d28793098182d09d1eda8ac2b116e1bb8bbb071c9ea07db40302008967000a03af010601bb0118c592af2eeafcd11fbfb1951cd195b50da5c9f923cbb49b31bff1e70beebc8938ba90cd12e8daef0a3296098c2d000501b4018a8096ab02e5efd8d532c7a5a901cede8ec90290f9b79d77a59dc702bdf797c301a4a2fded01e6bea6c14cea8ceb0a0190ef10b903020089020325f19ff3970babe3a0e91195b985ad04ee98a0ad0ad7ee84f12b8780bbe301cfb2e08f21fec5978127e89afbc50da2dea9970a29f09a64850302008976000810010301000601d80100000003000601b401268d9d9d0aee8cc113d5b8b31bd3d79f24bb8391099bf2b512839ea70732e607af0302008901bbc7fdcb34a2f38774c886e501eeb7cb9926edacf701a7b7d4b301e7dce8910702e3d013c14b000630010303408afab109e69090a507e4ec99df0985e1d5bb0784bddef50381f5f1e90180d1fba3070ed7e02ced2a00062f013aabc68ad73ab3aebb8313a1de9d9913b997ae9d3ad2cffcb33adab8acdf13c8e88ef50766e6a676d603020089000000000303003400070401060002030205000b0c01060a01060601030306000303060700140101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block36 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 124 0x130a010b6a0124076a018a231217312a15093f09010e000000001400082e01c90100062e01c804020004000d420101bd06213008392b032d0315190c0e0007530102b9020300050a01b804020004000620019f01001c200103030283040100000303030307000e000608010080030307000303070900280101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block37 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block36 (.nil))
      19 172 0x30300800400140a010a01ac010801a201200241143e1401801e06010a0c000a4601ed0100064601ec0402b70400064601b60404000001840c0302473d07180c1311191217030410170005100141232359192b1d0c24010a0b000d5f0104990200000303049804028d0c00052401028c040404000501010504010303080300073001030303dd0401ef020100030301ee0403001100090c010608010080030307000303070900200101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block38 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,2,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 134 0x3821135e1d2a4740083612010c00000004064b052467297e350124490c1d000910010800010700810600060101050801f301000f4501125c01061d01d30401000400082301c3020200050a01c2040200000000030302a704010d000e2301028b02551b0e3f53051318200f01010c05028702030016000d060103030303070500360101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block39 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 146 0x5018901f704010300071d01c7020197460620050c0c01872e2348010c0503c102031600052901137a0102e30200064101e20402000002d9020100000b0005430188019d16042106031b4824420401020e1000090101051301cf0100062d010800000002b3020700051a01b2040203000e1a01010700810000030302930401000d000d060103030303070500320101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block40 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨103,2,false⟩],125,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 170 0x186ff0300053a010186fe0443c1020100030343bf04040f000d3c010c300105520106810401000005850800050d0105840402000004b1080005080104b004020005000b0601070003030400052a01ef0100060801ee040200060701db020200050a01da040200000000030302bb0401000003030303029b0211660b041b01a748481f1b0e010c05029902216b0418160182020368180c010c0502950205000003033f00430101000100
      (by decide) ⟨62, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block41 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,1,false⟩],123,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block37 (.cons rankEightThird11component_16Block38 (.nil)))
      21 214 0x303030302be011e2a3c03093140020e310c12000d01a1011c970200056b011c96040204000601960111870401000006000e0a010c060103030703000543012419752c012b0a49114602010c0d00051401371a5e103d2301115c6b242202010e0f0005090101060081040008310105930200050801059204020005000504010303080001902c6416561214051b02242004040e100201121800111701030304b504010600120101082c0119a30200050f0119a2040200000000158b0200000303158a040ad102010003030ac504041d00070101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block42 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,1,true⟩],175,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 209 0x806010a01cb01121b018266460d1d021c18183016030e0000002401ba041e1c022010100611091804020101011227000506010000000003030807000701a10102fb02031f0188301b05023f080502f51000053c01f1021971086067220c54240d0a0502ef020312000a5e010800000002e702310d1f0a122403190410101028040203100502e10203000002c521000b2501a702272e645901840220170354020b0c050200001400050c01a302010004000810019501000810010303030307000287020100000303070f002e0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block43 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,1,true⟩],129,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block42 (.nil))
      22 198 0x30336bf040100000a001e0a0106040107010005310106bf020005080106be0200063d01010700810400055f010305af04010000030309000a04010800030304000e570104d10200061101d00100061101000004ad040005080104ac020008280101874d62490d7e070b243c1e060c010e100007170103f3020005080103f20402000003030709001e01010040d2b3e7df2ee189a3ab0195fdcacd9160a9cafff501c7c68ca9db01b5d4e1e5a73cc6f5f78d0713feedfe04c2fc03020089000000003700
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block44 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨103,2,false⟩],139,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      36 122 0x10420107830401000005df0800050d0105de0402000004f3080005080104f20402000500180601053d01070002000535018904020005370102f3020c2203019b741f314c5e030a0502ef0203000002cf0255444944207c3c0230010a0502cb02032900060a0102ab020100000600070101030100450101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block45 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨103,1,true⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 140 0x6440105a9020005080105a804020005001806010813019f01000608019e040203000a440100000200053801850401000002df02075f08018c4c412c381828040301010e0502dd02250820182801ab582c0c0719101f142d01100502db02053300061e010700030302b7027421172b141001b01809400a0502b3020300001a000901010301003d0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block46 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨103,1,false⟩],123,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block41 (.cons rankEightThird11component_16Block40 (.cons rankEightThird11component_16Block39 (.nil))))
      23 160 0x30303030080000700076a0133d50419eb020100030319ea0403000017c5120005080117c40402000006001e0a010604010700030301070081000005cf0c00053e0105ce04020000451a305a721a0a4824011000063f01030308000f22641f500201aa6c060711070c12000601010a2201e10100062201e0040200001f01be073d0132602a060d0a110009140104950200000303049404020b00230101000100
      (by decide) ⟨61, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block47 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨103,1,true⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 158 0x1a50d791e2960480c320a18421e0c060402011214000901a601059d0200050801059c02000e1901000004cb040005080104ca0402000006000e0a01090601064901050401030308030007520103ad0200061b01ac01000528019f02010000030307000107008103930f00061501920402000002e9070005080102e80402000003030303070046f192d30107c6be29b30303008903031c00250101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block48 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨103,2,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 99 0x14390109d5020005080109d404020400080c0107af0200085301030306850401000700180601061901082901bf0100060801be04020300062401070100071001051601a1040100000500061201030302f50401000008000501010301003b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block49 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,2,false⟩,⟨103,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 121 0xa5101062f010bb90401040006270108af020005080108ae0403000563013f01817b1b0e4b3026022701a1010c0f00050701086701064b0106d90401000500180601061001062301d901000c2301050f01b9020200050a01b80402000005000508018704010004000506010700030303030600330101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block50 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,true⟩,⟨103,1,true⟩],141,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 191 0xa380100000fe904000508010fe80200061f01066a010abd0200066a01000007ff040005080107fe0402000500180601074101030301904d7c1d018c033848224802250c000000091a55030a6b43018078086c040e030e24000f700103030487040009250105110103e1020300050e01e004020000010600810900050801a7040100000303030307001198e4c1914bcd9fcb8531f99cd7ff05ddcc95db59e68a92d526be84acc90cea81b9c30713dc05f50302008903033900330101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block51 : (⟨[⟨3,3,true⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,2,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],133,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block48 (.cons rankEightThird11component_16Block47 (.cons rankEightThird11component_16Block49 (.cons rankEightThird11component_16Block50 (.nil)))))
      19 165 0x30305a09ed1039ecdc507e4fdbf01e08a9b06a6ba9504a4e98908eb99830774940bd00302008927000701a60192e4b2c9013ce6ef5f97030300890e000a16010001000a1801080101170a01060401070003030400051101ed010008550108d5020300051e01d404020000030368051307083421142820013708010e1600050801071a010b160106e30401000003030303080b00090f01030305d1040106001b0101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block52 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨103,1,false⟩],105,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block46 (.cons rankEightThird11component_16Block43 (.cons rankEightThird11component_16Block44 (.cons rankEightThird11component_16Block45 (.cons rankEightThird11component_16Block51 (.nil))))))
      22 158 0x30304000b06010b56010a01920107f704010400053c010501990106a9020000030306a80402000000000f0010630102b0e1bbef012698c846dd03030d000744010706010303030307050007330101c0f5c5c9018ff1b49d77afabc701f8afd6c301dfedcded01aee9bcc10196a7b3eb0718ebf83986030200892c0012230104bde704029f830201000303029ef3040311000f010100030300000500
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block53 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block35 (.cons rankEightThird11component_16Block52 (.nil)))
      18 585 0x3030400060399011f9406ba0082020302030be4f0d2af011db9f56f8b030300891900060f010601e2010a02950101a1a19595b0bb24f1daa1fea501ba96ce81edb901bab2afacec990188d5aea9b1cd0ca5f3b5ffb73e90e58ef9b30188e39efef0fd01a9fb9ac8ad9557869dfbb6b12dcbdfd4faff01a1d8d7ebadfb789e99c4f2c90d0f9403cb5a000662010803c90163bca9b886bb42deee9da1e501a3f7e7d8b978b88184e3f936fd8acf9acd169fcfb4b5f72892d5d6f6d307b59abc91fd6ad0bcc59ef5019c9e8dc9e5b149f381aaba9f7bc0d2af80db2995c68fd5c90d0dc903bb5400064b010203060002030600080007420182010006018a0103030f940cbf008202b7e9998502cefef289019fa58acb01e4e695d7358cae994ca2879d029391c7df0701aba1288b2f00074f010701010601a6010501a00187cd98c91a9595a8b719a0a29eb311f989ce93118496c48f2891ded3fd25b385b5f10db0ca9bff0cbbd791fb23c99fa1e90a32e109fd0302008903030303033f000901cd010203030302c088a52189ace91fd39bab178eb2b715d8a0f912ebfdfd11b5ecbf0749d308c62500082a016bf783835bf8ad9f53f982ad23fd81811bfdd68f0bff80ab03ffd5b9070483ca16cf22000a660107c1b2f5d901fec8e0ed099386f3b702c0bbd1f309d4f9e4bd04928fcfd101b0dac59b0715a59e33ff290008330120ddfdfdef0ce0ca8bfb1ff8f09d811eaed4dba531c6faecab1dc9c6fab730e1ed8bbd07019584d40189c90302008900000000030300360005040103030603000e0101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block54 : (⟨[⟨3,3,true⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],85,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block53 (.nil))
      16 585 0x29d82c3919b01cf80e39e8532fda3b7d958dbe1b1b901fe96f0d69d01b09590e3871dc9a0bb930291868fd38d029498d4e7f57582cfece101c696f4f4df2780eff9cb78959581c90d23ca05984d000668010203108a0cd406000501e6010701c90111dbb9d505edad9914da9abb05f3e8c714e0d5e908f2c9ad02fbc38f0757940aed03020089030334cc998cd32ce6eadbaf28f493c2dd11c488aef10dd1b1969f05ec82e4fb01f9abcca90704e2921cdb50000c680101efe9cfc901af86a19d0499bedcc702d794d1c305c1cd8ced0580e9dec101d5cdf4eb071adef64282290008330105bfa8b3ff229ffcfccb0caba0ecf11a8391ded5048eb5cefb20ef8a97c70afaae87ed0701c2ac9301aed62b000701ef01092e010702b10105180102031dba098706000a22010301000504010203060300070287010000020321a607a7008203030303030f000901fb0101aec69f8fdebb02ebdecf95d8c56de5f6b389d904dfc693d89ef902e1cdbaf5d08d049ee5eafbca97039da599c2a0d304dabdc9c89add02dcc4f0e5cbf10499dda0ebc5fb0a149a0484030200890cfbad8d038ff5b118f78f831691ddaf119c81c107b0c9e502baedf7074eca09c86f00062c0170e0d8db77abdad77ad19bd5018eb2a1c90191d7e2c70198a2e4c3019bc8a5c10704cdd419a7030200892a0006480107f696b2e106dff6d1950694e6e0af02d287bbcb0286f7cae570d7e99925c7f8b30718daa53a9603022900061501088fc7b7e50101bac7820199f6030300891100061101030300030005040103030603000e0101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block55 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],593,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 64 0x203060300082c01070a01061401010400810400051001082001071a010301000b08010301000504010600020300000600080601010300810400310101000100
      (by decide) ⟨296, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block56 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],543,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block55 (.nil))
      18 150 0x20303030997efe78f1da292acab0387facd8509e0dbb9b90d8d8befd3053bd8108e22000625011da2b280ad16b792c78109e0e6808f1381c2eaab06ab96a3b90501b3891bf51f00064a0102030200064e0109010109040103030603000536010203030307afdeeead07ceb4aaa10cecbaeeaf17a8c7f6cb1cc6cebad90535d90fd80302008926000c0f0102030603001c0101000100
      (by decide) ⟨271, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block57 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],501,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block56 (.nil))
      16 303 0x2010007040103030603000501a6011094bda8c70efff299c30ee790acad0eb5ccd2810e9ceae4eb0540a310bd1e000625011cf4aadfd51fa68dadc91fd988bac720befed4c320f1f9e1c10501c0ea1cc61f000901a601c5d7b1f154dca7d501ee88bdfb1c9ee2c701b5caf8ed0503c1f82bcd1c000a2a01020305baaf82ff078896dd9b05bf9ff39502adb29f8964bbb5830504c2bf31b920000632010a018e01020303031baa85efb107c4db9cb5098e81fabb0ca0cfb6c70de9f694cd053dba109a22000625010df9dbc8931eb6c4efbf1087c5f9b115c6beb1950797bfbb870501b8af1c881f00062501020301b1c4bdd74c8b8893039facf79d19aeadb102ecd09cbb0503ae992af00302210008140114b4bad50104a98e30cf030300890e0006080103030200130101000100
      (by decide) ⟨250, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block58 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],465,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block57 (.nil))
      17 428 0x19eb2b1c101dde1fe8501e8a9f5bb01fdb9e4a7028881dbdd0520f30b8c1e000822010194a78da93fc7ceed31b7d9e31597efcf0787fac5051ee10ae8030200891e000801d4010896d7edeb0ee497e8f714a2c0d3f904f6dda2fd0ab5868dff054c87118a1e000624010e8d99cfc10685d48fe504d9ddefeb0281f1aff755fb8ffd0501e4961dca03020089220005018201a29ddcc702bcd6fec303cc8cbeed0289f3cfc10399a98feb050cbd9d4ea3030220000801c10107fecbdbc309a5acc4af09c19280c109f8dcf8e50a94c2b4f70505acc3339f1f000901c101ccd1d5d507d1d1e3c907e7e790c7089491eac308aaa797c10525b7d80187c9030221000d01ad0105060106000203030303ec80a0ff14f484959b13a0eaa2d50ffab6bdc90ea79ccb830548ba10ef24000625010184fbcbfd12beb0e5910aefbc8bff1b9b8bb1db13cc96d8c90501d9b01d9d1f00083c0102b39783ff010bf1d04da90b00083d01020309f68396b702dff3f1b30c00051d0104b69bb3d108bec8829b05058c9032cf030200890000020306e8a0bffd0123d4f20185f7030300892800080a0103030200150101000100
      (by decide) ⟨232, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block59 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],439,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block58 (.nil))
      18 582 0x20100060601030203060003e0e0c5b90186f48dcd01a0a0979301d2f8aa9f01eca4b3e50525a70b22000571010301000502bc011dd0e1ef0887ed9b1fc2bc850dc187b904c0ad93050192fe178103021c000902ac01d1e3bfc50fd68cd1f9019ba1959715d8a19b93079db5deb10556a911d01d0006250109a4c490ef03fdafbe8b16b093b8a501a9e594d913dcc98ef3050282fd1ec51f000b02ac01edbb9283029dced8ef79e9868101f5d8bca551f2e9b70504dca42ed3030200890f8e9fc28914f4bdaecd15f097d68317e7cca4ef18e3a6cca5050e94ec50e63f000c02ad0105d786b3ad0187aeb6e1058dc6efaf03c8a9c5eb07cec1feb9050688f734f21f000802ad0104cf9fec9b07fefab3e704ac9b9e8905bc8ee0cd01e9afcaef052abec4018bfa030222000e02990102b4cddbd101cf9ecee503c4e2d6fb03a2fdd2d7018bd4c69d0522f70b9e030200890203060002030fe9fcb501018f9b16ed030334000601c3010303039dbfc0e30c8de998cf0189eac0a10484cdddc51283afd39705548e11c2200006250105cdf8a4a90ae39fe1ed0bd1bbd6e30dadf3c0cf0e9c8fb5c50501fcab1eab030200892300064d010290cabfb503bbc284a901f3a8dfe702aca5f6e3648cd2a10504cce42eac03020089198f81be9f0ae1eeacfb10e5b1dfb503cba4e4a909cee896e3050de6ae50a303024300083f01020301d390a2fb06a4d1dbc703e6fbd8a908cdb2b7ed068fdcb4cf0505f58134c6030200890000020307c182a2a90129b38b018b85030300893900080a0103030200150101000100
      (by decide) ⟨219, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block60 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],411,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block59 (.nil))
      13 295 0x61fae3b102dfdfbfe502c1e281db0285e785c701e7e9c7bd052ec00c1c00053c010301000501fc0114a4d7ff0101aad417fc0a000501da010501ea01119c92a9890ad0e0c5ad14f4ced4c312dbbe88cf069ebfadc505649d12af1e0006250117c497c5db11d9c091a707ec87ecc90ee494b78d04f6dc92af0502acd81fe8030200892300065001018add9cf90119fe09ad0303008902030a9405870082000002190005770109cb04fe0082000076a48bfd12b88ba5911192eec3ff0ec8b581db0da398a0c90510b8eb549703022800083f01020303c98e96d102e6a496950198afb29b06ed98c1c7059fa3ddcd05078689378e030200890000020304fd9983db0131aac10191e80303008939000817010303000002030203060002030303060f000e0101000100
      (by decide) ⟨205, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block61 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],385,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block60 (.nil))
      16 520 0x30303030006029a01c88db31ad2f09f1affabb11bd8a1d51c84dce70501c2c218d719000a029a0114dc86f7a108f0cc8ec50e87dfe2eb02faeeda97089282aebd05729e12f51e0006250118f2caeb8311ece8e5ef08a698f9810ea9f7e3a504e3a7f6b70502d6dc20e21f000b029801a79c83877ec2ef8302e7f9cead2a96a5810293cd84ab05069fd832860302008902a0a7f5950be599c989608da78703f788c38312939081810512df8956d83e00062a010702b401d79fffa902eec4c8ed0582b5b8c37a96edcf038e87dda50508849638e01d00085a0105a8cdcdbf04d7c1e59b04c9ffe99504aefbf18904a1b9f58305389d9b019694200010028e01030302030600020318a5a7df16eee38b088cb7f507cfcbd915f58ad30501b4d918a922000628010203030310bfdcf5950db1cd91c905bff4a7870beac59fe303f8ecb5a1056a9012d122000623014f838bbf03fba5cb9b1aabd99512cab5e1890ee9bbef830502beb020a4030200892100074d01899bfc930392abbbbf01df8fbdb1028ce9fd9559cdff870505e6f031a8030200891994c2dcb9199bdedebd08b1c0f493199facdfbf08b58ef5950511b4d255b44000064601061a0102030bd5058e00820303000002030add0582008200000000020306b2d8a3ab07c6c2a9b704f883b0b90890b7acbd05c1f8b3bf05349df70193f8030200893e00080a0103030200110101000100
      (by decide) ⟨192, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block62 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block61 (.nil))
      14 263 0x20302030600020317c0b9c10101cde719a10303008916000653010303049de4bdd707d5cdd3930f899cee9d09b1c29df110e591b8fb0577d513ae20000827010df1ff94c505f9ffd1f914d0aa8c9701fdfff0d310d4aaaaf10502f7ef21c41f000d3a01ffe996dd0106ed84339d030300890a8bc997e30f9395c5cf0be49efda10586b1ecc501d7bba4970514c78e58dd03022f00063f01052701d3d9aacf02ff94ddeb039bded18503d4f2b7b903f1bcaad30508e7cf3a8b030200890000020301fa90e0c5013dd5ac0199d7030300893600083101030300000299dc98a901e0a4ff8d02cfc3c38301c3c9b2bf02b2e7f6b5053c9e0dc30302008903030629000c0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block63 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block62 (.nil))
      20 324 0x60601030100052b013b9e9fd901f5acc88d01e185b8d301b8b799df01a4908aa5054ceb0ed7030200890303062400051a010600020311dff6d50101cea619d6030310000801ea0103030eb9f986c30beecab3af0bb7ada5c10ac8f389e50a91d5fbf70576a213d620000826017df3f1c90787e8cc8d0fe8fc90c30a8ce2f9af12edf6bde50502f6bc228a1e000c4c011be293d5028f80b1c9018295e6c701d39ff0c346b5a5c10507a1ff34870302008908f3fedaff0b84a9d4db13e7b7b3d50c8cbf91c914efccf0c30515e5ff5a954000064e01064c010681cd848d05f2d0bbe10795aacdaf01fbc5becb039e9fd0990501aae816a7030200890796ded68b0389dfb79729d7ee89f901839fe7dd27d1aebabf0509abdb3b8303024400061601020307b498bbc90141b1fd019c960303008912000a1401110101000303000000000700
      (by decide) ⟨169, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block64 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨331,1,false⟩],333,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 301 0x20311ba96f10101caf81b840303008910000801f0010c9896b1870aabb2e4830a83f7c1ed09b580fdc1098dc5dbab0572da14db0302008922000501ff0187e6fe9513a489c68908818de28706b6d8c283108f9f86810502ef8f23f11e000c019d0101edf09eb101c3b9c69501bcb0b7bb01ae9e9a8701a7958bad0507dcdd36e80302008915f7a5e39317ead2aabf07a7e1f6b118e4a8ce9508a1b89a87051796995ef84200064f01084d0129ba93890191c1e18d04e1fcd0830584d4bfaf01d6f1bfe50501b1f817bf0302008907e3efb0df2db7d6938b02cbfabaf522e5aed2a932f288de830509ddce3e9341000a3301020303030d8ecae4e1b905cfb2ab97bd0bd382da839301efe68eb2bf07f3b6bd9e95054df7d401a4b9030200892d000a0101060401030300000400
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block65 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block64 (.cons rankEightThird11component_16Block63 (.nil)))
      18 280 0x30303030600020315b1fadb0101ccd31ae503030089160006530103030d8db9ecdd0ae9beefb104af93a49f09d7c1b0db039d95e5c905758814c4200008270109d6ad93f70492dcbfb30aabbaaffd01b0f4959107c9d285db0502f0e523c81f000c019a010187a1d3eb69c8b7f72d8b9bf90281a6effd01c4e9d3ff0507e4e036a90302008914eefbf7c108f8d9d7e506faa9a7eb02fdc8c7f77f9897fd0517aea15e8c3f00064f01084d01378f9993029bde88ff02c1eb9bd1038e85c0f503b492d3c70501b2af17a40302008901c2cc8af519f4dc9d9927e6bd9bc708d1c9b4b316c3aab2e10509e0cc3dcc0302430008180102030688ebbdf7014cc68601a2fd030300891200060101060401030302000d0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block66 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block65 (.nil))
      20 382 0x3a48cf90380ac8d04e8dea302eebbd704d6eded050182b511d71a00083501050a010535010201000533010600209edee30196baaf8f0adfcaa101d1c897a545edb2b70525ec09cf0302008921000702c3010504010303060002030a879ac30101c6a21be603030089140006530103030eceb0d3950dc2bc87e904efbaf18704c0e9ada30ce59980a1056fc315a720000827010df5d4d0df11a5efa9bb11edf3e2f512fdfcd5e913c6818fa30502e5f724f31f000c019c01019a92b4b36ea3ccdf0281dce49101f38d96f55184b2a70507cadd38af03020089049da4fd99109fbfda9d09ea92f4b316a0cd88df0feba0a2f50516e09861d14000065001094e01ceab9adb04f2c9b7a70389aeb7e90684d8c5cd049bbdc68f0501adaa1894030200890ff9b1caed28c1fd908118fba2ba9f34e6a2f2cb259fc89ce90509bdaa3ff541000a2c01020302f9f5d7cb0689cef6d703e58d979907d1bbc69d05acf9e6df054cd5ff01a98e030200892600080101060401030302000f0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block67 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block66 (.nil))
      17 340 0x4e4d88d01018de612b8030300890e000502d5010504010303060002031486fcd50eaca9890db2c5e70bbeffa30ac59c810501b6d61d9e0302008924000801ec0101b8bf98b74f88e5f33dbfddbd1aadccd108e4c49b05689416b41a000827010cd1fbebe50ac5a49e99049ba9a3f709bef8b7b30394fdbd910502c8b826e71f000c019d010187feb3c101da9fe3e5018ad2b3eb0283b0bbf701b3e38bfd05079bdc3ba40302008915c5f4fac310b9dcabaf0fcd82f3c10df3d083e50d86f6cbf70515d39566d74200064f01084d0102c89886d9018cd3b9dd04ebae8ff32ef1939f048dcbe9b50501a5ca19b40302008924cbddec8f20c2eeb8cb0c999fa4851ebeb6dee90a94e7caa30509878a439c41000a3301020303030cc1df818fc90883fa9e9a8d0ab2ddf0b2c30f90a594e3af11bf88e6fbe5054b90e601b1ec030200892d000801010a060103030200070101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block68 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block67 (.nil))
      19 262 0x20300000303099effc6f9089fa0b6bd0889fb9eb307dfb0ee9f07ca8bd6950564c516d22400092701f785b6cb10a6e2b1d706ea83ce9905b7cbbb9d0dc1f28bdf0502c1a9279d030200892200062b010dbbcffd05e2d9915feabbff01f69ddb5bfe80c9051fbb0bc40302008902035eb208b5008225000606010624010191af089b00820700057f01d5f192990115cb8d67e40a00066601084c0104b5f3e6d701f2c3f59301bcd1a29d50ebfcb11af9a9bb0501a28319d7030200890cf583a7f116affebff517f9e8aecb1b8dbc8bf71cd7a5facd0508ee9743f8030242000818010203068ddff8cb014ad0e801b3e10303008912000601010a060103030200050101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block69 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block68 (.nil))
      24 310 0x3030200084f0166eced9b01859393a7018a99c4a90194a6a6ad0199acd7af0533c20bf50302008921000a02a70108260103ce9bc5010195fd1494030300890e00050285010504010301000f0a010604010600020300000303048df5c6a305f9e8b28f06a190eee106efe1e88507978aa4d70562a116f226000827010dd1a9eee90d9a9dc6ad0fffbcbaa304b3b4c28f0798d3b6850502ba8b27d41f000a760101afe997f501bea18ee93acddda73fb5daa301c7f188e1050785d63cca0302008917db90e7df06c6f28cbb07f3daf7f50acdaccee90bfa95baa30515918268f74000082c01072801c1b6f4bb03c3deb1876b92a6e90196ca90ad049ace848f0508dcb844d803021f00061601020302eddbdae90149c8af01b5df0303008912000c1a010614010c010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block70 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block69 (.nil))
      18 305 0xa02ad011ebab89b43dbbe975f97a3a916c994dd3284f9ef0535880d9719001a02ae0102030000099ca6c4a9029786868d079acff7c304ee9ab88f09f1e4a9c5053e9818f42200062501028dfca89b0ba3cdb1e70ab1aef08908ccf1eccd07dad3aaef0501d4942b921f000a770101bfcefcbf01b3a4c09b3fefd4953be1c08901ab8898830505af9741f3030200890dc09281bd149c9380d104c08680bf17ca93c09b07ee86c08905108dc672924000082d0106290102d1e3e2b103f2e1c595048dcbeafb04c3a0b6c704de8adcad0506d3f64add03022100061601020303f2d4989b013cb59901c5da0303008912000a55011036010834013fec9a830180aa99ff44b3989159f2c2e51dfbc0f70534af0cc2030200890303000022000804010001000504010303060300120101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block70 (.nil))
      16 276 0x203020340d32ea30082020301aebeafcd2ecefba17bf09fef51a0b98b019ec1ddd90502f9ef46d903020089020308edcf1aab33000b01a301ca8c87e303c1a5d9cf02a1ccaaa103fcf2c2c502dd9993970503b9fd50941e00065b01020306bca5a1a10128a2c901d48b0303008912001801b001066701248a19f800820ba0c5addd0cbcc7c5f103e0978f9f0d8ac8d1fb04ae989ba9050185f42cf9030227000836014cbcaab501048c9944d403030089020306d8fc11e60082000000001b0006150103bff3a7fb0104ffc34dec03030d000631010203020305eaaea4b0a10cbabae993c50b9eb3e8a08b08e6a5e6b99707ca9ee5c5dd0531de8101cdfc030200892d0008010110060103030200070101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block72 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block71 (.nil))
      19 185 0x1dfba4912cd1928509feb6db0ef0b0d736b585fd0575c61dfa19001001b901170a010701a10108019b0102030200054d018201b4ae80cd0106e1a37cab0c0008380102daa6ca950489d3d1a902a1cea7a702dc87ff837482d5810504ef9151b303020089020304c4c0f1e7012289fd01d7ae0303008934000601010806010c2a013dc3e6d1288d86e514c1a29b4db9d4d739edf08d050199c01aa7030200891e00060601000003030005000504010303060300140101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block73 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨67,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block72 (.nil))
      19 60 0xe0c01050a01076301075d012714010e060108150134e995f50164e31f83030300890d00060601000003030005000504010303060300180101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block74 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block73 (.nil))
      21 66 0x91a011538010514010b44012aa61dd900820303060900093c01030003030303030700071e011a01011010010a0601000000030005040103030603000a0101000100
      (by decide) ⟨57, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block75 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],83,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block74 (.nil))
      22 65 0x1000a3c018201000c3a010a3e01052e01091201144001080801050101080c01072001030302000818010c0601000000030005040103030603001e0101000100
      (by decide) ⟨41, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block76 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,true⟩],295,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 104 0x155d01062601db040103000c3301391611306b1402100800000b00074d01050d01b70401000003ad0700060801ac010006430114160100800200070a010a2301051901080003030800000003850a0006080184040200000303030307000303070e002c0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block77 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,true⟩],233,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block76 (.nil))
      23 99 0x181601130c010f57010a4d0108430104ed020300052001ec0402b70400062001b6040403000609010d2a01cf0402b3020100030302a704030d000a2001061c010303080300071a01030304b50401000003030080030307000303071300280101000100
      (by decide) ⟨116, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block78 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,2,false⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 94 0xb1c01ed040103000d3d010b1001048102000a5a01051101d7040100000106008103cd0b00060801cc0402000400120601071301039f02000608019e040203000814010107008104000508018f0401000003030303070a003e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block79 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,2,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block78 (.nil))
      28 118 0x3030f04021a410310311f0912051c050e1100070e010001000d6e011383040104001021010107008100000a8108000508010a8004020005002506010303030307001b1604018a7308330648060c0c06010e000000001a000a1201af040100000303080800070d010303058b040106002f0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block80 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,1,true⟩],285,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 138 0x123d0104930200050801049202000a4301010600810400050a01e504010300077001d90401000400120601085e01a90100060801a804020300084b013c0863160f29291101940844070c000000732b0c6c0d1328240223092b13010e0000003a233f2172202f221d1808010c30000b0101050801990401000400070601030303030705003c0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block81 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,1,true⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block80 (.nil))
      29 75 0xe1d0100000aed04000508010aec0402000500240601142d01cd0401000400091b0105a7020300051801a6040200000303030307000303080e00070d010303058504010600310101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block82 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,2,false⟩],197,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      42 117 0x30328ef040100000a000818010df3040100000600080101062c010000030306a90401000005f90c00060801f8040200060701cf010005080105ce0402000006000501010304c30300060801c20402000607018f0200000303048e040200000000030303ff04010000030318004f0101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block83 : (⟨[⟨3,3,true⟩,⟨7,3,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,false⟩],189,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block77 (.cons rankEightThird11component_16Block79 (.nil)))
      18 209 0x3037fdd040100000303070d0005260100800200081a013df1041eff0500062d01f8040303000801010f7a01003cc703000523013cc6041ea50500052f011ea304040005000d5f011e9102000523011e900402040006780103031bbb040ddf07000526010ddd040300000ea70800050f010ea60200063c010ddf0200052d010dde0406f10500053c0106ef040400000303030307000c000608010080030307000303070008bf0c00060f01be04020000000008a9020000030308a804049d0201000303049404041c001f0101000100
      (by decide) ⟨94, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block84 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,true⟩],319,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 187 0x49702030005300196040200000d353429019a1424018a06301806360903011018000710010800030304000c01c1010487040300056b01090e010f5f010b0e02b1402f300a261701300c0a030e0000007c1513341e16293318300414180c09041024000a7201cf020e2025794011030c1a06101010080603100502001600081401bd02010300054e0180030307040007180103a702462715460d27194008390a05020000030303030717001d01010c0e01030302000b0101000100
      (by decide) ⟨159, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block85 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,true⟩],273,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block84 (.nil))
      17 167 0x3030200062301068b0200055301068a040200003d0a53029c177809091c020c0105070e16000a2d01f3022e652e7f220968252319180a02010e0505ef02031600095701095301051301df010005080105de040200000600062a0105a90201d356310e150e3a12052b04030c0505a502031600051801062a010524010000000004d702070005160107000303080500071401030304cd0401000003030303070d001c0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block86 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block85 (.nil))
      20 165 0x8018d0130743f05463f413909301e010c0d000710011040010b9d040104000c570101f0093e0c10611242421a2e010c0e000511011a2c019526316866180c010a0c000b0101075601db04010300050f0107440107f30200060801f20402000005000a0601030303030700142477315b7b220d012e02110005110112261220072a019904086020010c0e00050601060c01080100090f01030306bd040106001d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block87 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,true⟩,⟨79,2,false⟩],213,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      40 99 0x506010515010700030314f7060005080114f60402000006000801010a280107bb02000b0c01f701000a1c0106bf04010400062901060c0105890401000003030800050d01c70401000004b7070005080104b604020000030303030a004d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_16Block88 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,1,true⟩],317,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 125 0x82601071201cb0100081201000100077e0104b9040104000d3c010d30010107008103f50600060801f401000b1301e10100060801e0010009190107130103c70200060801c604020300082901550c029924251a030669273c0606010e1000050801080000000400050801b70401000003030303070a003c0101000100
      (by decide) ⟨158, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block89 : (⟨[⟨3,3,true⟩,⟨7,4,true⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,1,true⟩],229,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block88 (.nil))
      30 107 0x3030080000015c3080005080115c204020005001e0601114e0101060081040008580107c5020005250107c404020000010600810a00051701ff04010004000b230106c7020005080106c604020005000f0601030307000303000000000303058d04011000390101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block90 : (⟨[⟨3,3,true⟩,⟨7,5,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,2,false⟩,⟨79,1,true⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 126 0xc0601050c01000303030008350107f70200060801f6040200060701ab010005080107aa020008110106ed020005080106ec020008490106450105a5020005080105a4020006320101860b09351b2d184731010a0c00090101051101dd040100000303000004cb0b0005080104ca04020000030303030a00430101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block91 : (⟨[⟨3,3,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨67,1,false⟩,⟨79,1,false⟩],203,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block86 (.cons rankEightThird11component_16Block87 (.cons rankEightThird11component_16Block89 (.cons rankEightThird11component_16Block90 (.nil)))))
      17 242 0x303020005060109210119850200050193011984040204000c01010701870106018101090101070f0100030303dfb906000845010192e9a2d901edc794ed0190efdeb7018cfcd5f330a59fbd018b8391d12eabdb9b071a9c864ab027000601af01062f01080c01339f04010400084c01320100093e0130cd020005080130cc02000619010617010080000010bf060005080110be0402000003030700030303030e00070e01f301000a0e0103030ed9040106000c01010637016befe2acf71bfdb986a301a0cc9fe2f95dbd9f9efd35c48acbd3019299dcd4ff6aa0c881d5071097a7ec05958c030200893100050101000100
      (by decide) ⟨101, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block92 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩,⟨79,1,false⟩],81,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block83 (.cons rankEightThird11component_16Block82 (.cons rankEightThird11component_16Block81 (.cons rankEightThird11component_16Block91 (.nil)))))
      18 194 0xb5701094d01489a8796f924bfeaf78d12d2dce79750aaffc7d33ebdf1b7dd1ae3d597f108f6c787fb0718b606e028000a5d0101b388adf10131b6906cd7030300890f000a5601080a01076c01000100066401070020b0c4a94fecabfd3e89dfe726bb96e314d8cacd4494b2a132b1e68b0709ec8d2fa20302008903032a00164d01070100071e01083d01789b043c9302010003033c8d040300000303030300800000000016af020000030316ae040225000e0101080a0103030200070101000100
      (by decide) ⟨40, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_16Block93 : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_16Block92 (.cons rankEightThird11component_16Block75 (.cons rankEightThird11component_16Block54 (.nil))))
      20 549 0x30303030605000776014b8d84931ab4d2ef2989cf9d33858fb141da8bdf1181dabb1fd6d6e90703ec9523ff22000b0295019c98b4ab0116a7d752e103030c0006330115dae299bf10e3bef08b0ea7ed9bb116d6dbdb95149b8a86bb0fa3e6dd870ce89588ad0701b0f59e01dafb2b000e03bf010e03bd0101edb9c30cd8abf80bdced980480f7980385b8b80befefa10af4b0c10398bac1029cfbe10d87ee9603d1baeb5efecb0dc0eec003e4baf902e8fc9905e4f8c004e9b9e00dd3eece01f6fdc00ae1b2ae09e5f3ce1560c307db030200890203065f000657010504010203060001aef1eb9338dee9ad0296c7e7d501dcd3d2c503babcd0ed02c4a9cf8749c6c697039dc2c6a50398d8ef9901b19cc2d902a2c5edb33b89c0f301acb2ebcd0d33a205fc47000a59010301000701f1010bb6d4bd0f8bfca110f6d09309eba6ff0bd5faf10faba2d51195f6c70757900bd1030200895ef1a6ab09f2c8e749e6ac851fd0b7b95fc49ad70ac5bd934ab9a0b10704e1f11e460005640106019b0102d8d1e1e703a4eef5d373a7d68902d7ff91cd26b7f28372d585ef03f0b9b9a50703dfe81ae0030200893bb189fbf8d13ba591c58ac53b9f95a9d3bf3afbac85899b3af5afe9d2953ae9b7b2e4893ae3bb97ad83071a9edd46e55a000a350107bd94dab702ee8f85e310ac97f1b902bf86f3bd0ffd8fdf930bae8a8abf18ec92f6950701c3ffa401bba6030200892f000808010501010504010303060300100101000100
      (by decide) ⟨34, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_16_closed : (⟨[⟨3,3,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨67,1,false⟩],69,3⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_16Block93

end OddWeirdSubproblems

namespace OddWeirdSubproblems

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block0 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩],175,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      16 77 0x100a0106060103030500030305000695bdbb05de9ef306eeff9101f4dfd10385bfef05019ac10fbf03020089000000290007040106000303000500111801010300810303050700100101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block1 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨167,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      18 129 0x2691f0abeb01dda7d2dbff5cb5fa80b549e2c69ed501b880eb98bf0520af06dd0302008924000c0601062001051a01c8d3d70101d99812a4030300890d00052f010100810303060003034ce7b7cf5b82baab19cd92c5628ffbd920dad3f30541c70ab2030200892600060101080601010300810400190101050401030305000400
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block2 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 414 0x3030303029f86e48cbb01d6d0d0f38702b5b7cfaee901b2b5c7a6ad02919cc5e28f0565860cf4030200892b000602bb01279ba7b140babb9544d4febb4d8a858751a4c8ad0502af9216ad1a000801860145d4bd49a9d17cd3bf4b949b7ebe890519b706bc0302008903fe96edab0cedc6a2b709ffefc5b904a4c28bbd01b6ebaebf0501b284119037000647011dc280c8b71e878495f309ebaaedbd1ea9c5fcd10a8decd49b054ca60b9b0302008901c6e1ba810293b7f6a501b19e89eb02b9e394b701d7c9a7fd0504968e1dd64100082a010203020301fafdac8f03bf96feab01f292f48502b3c68fb966c2859305039fb51a952200085d013081e7b90109dea12da90a0006018801010700810000000006b7f19ba505d4a5ddd905c3d993b705a2bffef30591f3b4d10501e4f313b6030200896cb8b1bb6defdf972492e5e96ecbb68524eebcd7050cc2aa33b20302008949000e5601030304ef8d8f05f08bab0685cb8506b0cab906c68a93055a960cc40302008900000c8ee8d901028ec215da030300892f000901010908010103008103030607000e0101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block3 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨163,1,false⟩],179,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block2 (.nil))
      16 423 0x160a0103030603000703a90108af95e9016fcb0d8d09000802cc01020306aad8d716a0959318f3df9d1e9af3b120eebdbb0502cee316d90302008920000802d20134ffc2a58b3cda8ab3f74ce1cfb699149e83bbfd24a5c8be9f051c8b061d00077e0107b5c6b5cd06e4a8a4c102bcc291ef138abccbab0ee2d6b8d90501c4cf11b21f0006590102eba6c081019bd9d2a50ae5dba9ab33f39bb709fdf4f2bd0554a10bb1030200896fef92eb0104cded1e90030300892f000501dc010302031ed7a9e94f84c1ad02bdd8eba302cde7f38f6fa2d1850503cae31ac91f00084a013493ddbb2addc6c740f7e6a96daca5ed0183c6c5cf050ae0a92e8303021d00065d01319ca29cb10cb295ec9524dba5a9bb18b7f6c48730e18681ad0520a0fb4fdb1f000a5e0107dcb88e833fc6c4af05edc791a106ddab85a5029f8eacb70501fce513dc030200894bf9c6d9010de9c734972c00064601030311eddbe79313a0b386bf13be96f6b113f9ded6951497c2c6870560e2f3018a8903022400061e01061a01061f0102f788dd0101b6f910ee03030089000000110005040103030603000e0101000100
      (by decide) ⟨89, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block4 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      12 113 0x303058ea6b1048288950a9cbbbb09eddc8703a4c9ad055dcf0ce21b0006370103030000000031ab9b0117c806b40303008906d1a9e3a106d1dccca513f5eabecb13f5fbb6f706d1febcfd0501a4f910f9030200890036001222010a080103008103030600010100810b00150101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block5 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block4 (.nil))
      14 391 0x3fed2f1013fa709f5030300890d0007038a010704010600030302c7958507fdf4b908f1d9d70ad9a4930bcd89b10568f40d931d000801e5012aa78b8f29fab5ab45d8f58529e48ab945c2ca930502badd16e31a000876012dcff7011ab306cc030300890bcd80f59501b299bfc903ef80a78708e8cdf6830ba5b4ddc10501b8eb11ba2b0006430107dbeaff890ff192a7cd02c9a3d58305a5dbb7ef15aa81eda5054f9b0bb60302008935d5debf1780969b0180efc0d507d5b28971c4dcc30504aac21e9d3d00082a01020302037dd8f7b102fd87eb9502dba3c2bb0297daf18701f5f6c8ad0503afa51ad42200084a0148e4e69333c9b7ff47e893f170a5cbd50184c4a7c7050a8df12e971b0006270103031a81fdf2b92cd7f2ccbd08d5ffa6933682ecf9bf1280f9d395051ea9d44ffe21000a47010889f2a0db06a0dbefa7099b8a98c905ac90d6cd08a6beffef0501edd313e5030200893886c4c527efc6dd5cd382bf57a0d8c71d8af2ed050cffc834ae030200894100080a01030302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block6 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨157,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block5 (.nil))
      17 387 0x160a0106040106000303049e94a303be958f099ac0e108fac18502fe95d70573ed0dad1d000801e80102032fd58ae93a899cad3be79fa33fa3a58f4181a8850502dbc917901c000a01eb01329681011d9406d9030300890c90e3dab308d5fb948f149fedf1f1138ca0afe506aee08ff70501cc9011dc2b00064301198689b8bf0ee6c3d69b11eb97ce9517f4bfbe891af993b6830557be0bcd0302008901d4a99cf95affb0fd46e389d31eaabaff0a8e93d50504e4b21ed93d00082901020302031be7a0d74bb29d93019db0ae9d02c1acd0b10393aae1bb0503dca71b892100084a0176d4b4c55bceaef90186d3f5974e8bac937990f2b1050b94f52ef203021d0006490112a7d1a08f20fffe82ab19d5a990850affffabb903d5aab9930521bee1519c1f000a510107b9d8d9010286ba148c030300894eed89e7010ead9735960303008900000303030305ecdcdb8ead06def3aa9b8115daffd7e68f1681879ceaab07ab82b4a3b90564bca5018cd7030200894b000a0c0103030200110101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block7 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨157,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 535 0x30302eebafd0101a1e90ec30c000603d401178385d515b8d9b907d6acc70792f39314b1e6d10545ad09c10302008902033dd8c0831183ccaf2ac2f8c11bd1a7a53590d3b70503e5bd199539000a02ff010a010103bf02120702df2008f606a50402f402ec038020010c0503bb020108182008190f1a750b150b21140b1610050400000203030333000e01010a0394011284b0a4c745cea08b83369298faad179a8ad98107de83c8ab0528dd07a51e000647010ebf8dc69b11fa868ee712c3efc5c913d7c2b38d14a1abe9ef055f850b910302008903e6daf09102dfa5dac903ef9bb39f068f86e4cb079efcbda105029d8f13a4410008490105dff4d6f509abb481e901f5a6f2a70b9193d7a303db86c7e1057a980cd00302008901b5f9e3f301ad8dc79f01abd0ed9101a8d7b8f501a79adee70506d7ae21b441000629010601a60101fabbc2fd01d6d4d09153bec0ff01c4e196db41cb87c9050599a41dbb1d00084901179ce7b732db8df337a5befd40baa1914584d29b050fcbec33831a00085d0117bdb5c2e51aeab5a1992efa83a0f71cc0f590b330d0c39091052ee3c658b1030200892300086a0105bcbcb30102eeca15ef0303008900004ac79bb53fd3b9f162e8ca8f3a99c98f5daed9ad0514868b39ee2a000630010303030306f9959fb4af11a5f0b4cfcb02a8b1dfe6e516bc9dff9d9907bedfaab4b305018caad201998b030200892e000801010a0401030300000400
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block8 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block1 (.cons rankEightThird11component_15Block0 (.cons rankEightThird11component_15Block3 (.nil))))
      21 152 0x30327e3b5c3019ffd828f7cb6c8e135a9d68511e39cd70561ce0bbe0302008920000c0401062f01054b01ffafbb04d2e1ef02c8d691038f91cd018585ef0557f40b8b030200890303000003030000000026000614010601000a01010d060103030303060002b898bf0101cab111d3030300891400062a01060001010400080a0101030081040017010105040103030503000c0101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block9 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      14 213 0x3030888f7fb01d9f4c706e4e5a904d58eed09dfffcf0561ab0d821b00062201030341c4baf10fbaddd550e2fefb22ceffc70bc4ffed0502a48216c703021e0006660164d1c90118c006c403030089198ef0bceb19aef6fcf719b4a2dcf919befa9cfd19c4a5fcff0501abc011a40302008900000684b291f70fb4ccc5b315fb82e5fd0591c497910bd7fab7db0549c00ba803020089029df9efbd010482c01df803030089620005300104008103000c200103030200060c01060100091601030302000c1301010300810303060700120101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block10 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block9 (.nil))
      14 424 0x3a3e1910101c5be11c203030c00054d01070401060003030afa8c97088180d303d3aedd06c4baf10296e8fb056d8a0db403021f000601d5012393a0c532e6dff90bdbe09710f7cad33d9eb4f10502c79e179c1a0008780156fefd011bba06dd0303008912de82b5c70883dcbbc30ea3f987ed02d6c9bec108f6e68aeb0501c09711e62b0006450119e4bfd9c3179393c6af1280d6a8c107dbdbece502c99ecef70552ae0bd30302008901a1d1e1d515daf78901a4ee9787769bf3c30285af93c10504c0c71eea3f000829010203020302ea818afb5c98dbc7039eb9eea901b1cfd3ed3b9ac6cf0503c0b71b98210008390132f1a5ad010ac1a62f8b030300890000030331c6e5c2d3058dbbf7ff23aba480f127abedd2d50d8ecf9bc7051fc3f351c831000a780104d3c88ec904d7a4898d07e9a48bc304d99286af07eb9288e50501f78c149703020089030337d58e91df63929899bb3ebcafa5d578f0dd9da9549af4a9c3050dc1d535b2030200894800062e010bcfade3f90d85c7d7fd10b5a7aed304acc2c7ff07dca29ed5055ecbd9018da3030200892400080a01030302000b0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block11 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block10 (.nil))
      18 432 0x195a1a701dfc78301ebf7fd0284d9f102918aeb055ef20bc2030200891d000604010603bb011e0a010604010600030302eadaa102e991c508b8e68b08b8a39702e88bdd0578bb0dce1d000801e9010203319aa2e3279980cf10b3b6a12298afc50bb2e5970502e9b117ca1c000a01ec0155b8eb011ea906ea0303008905c6ba95b10cb3a6a7d501ece8dcbb04918ce2c710fbeeb3ed0501d49f12892b000644010586f3afd519d1d0edc90ae880f2c708c5f0a4c3158dafd1c1055afb0bea030200894b9df59301debfc6bf1989fcb102a890af9562dae5870504fcdd1fa63e00082a010203020301ebb081dd029c88f1f102ebb6db9f5ed8a5fb01ae868fa90503ef9d1bcd22000849012fe5f6d73d9f82933fbdeedd43fbc7f1469ab4bb050bcdd92fe81a0008590124e190e7c51ff1add0f931f2b4cd971db9bc85d32fbac381f10522e98c52e91f000a5a0104f2e7f3010290f114bf030300896bb8ff9d3df2f29548e68af35eccbcaf69bfd58d050ef697369c280006280103030e9ccc86cf03b49bb6eb04deeed7c507b49598f908dee8b9d30568bba5018fba030200892600080a0103030200130101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block12 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨151,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 520 0x30305e1f3ab059881b708a1b6b904f388bd07fcbdbf0501a8a00ee81c00063f0105e48af70dcecbf301f6d8fd04c4eed112eaf79b05488e09d903020089020338a8d0812198a4a53d82f9ab35a895b711e2dcbd0503f8e219d439000a02ed010c010103f70200060801f60402000609010303d3020000020303d20402000003031000120101080388012ccb98b0cd0997f4f9a13d959790ef1a9baebe8b08deba94d9052aac07b71e0006450140e3a4891194d3a2cd0dacc0e28305dc9be0ef01f489a0a50562e80bad030200890689a497cf2fdb90c3079d86a3cd05a9edf6c904b0a1e0870502a8b913d53f000846010a89e88ce70af7aff7e312e5aab9cd0bae93eda1139c8eaf8b057f860cef0302008932a2d8d10283aea3f57fdebedb01c5b7d7e741e7f2cd0506f9ad22880302008942000601d701030302cda3e7bf070005580102dfffad952fcea1890280e2eb830505b3db1e851400084a016c9da0bd6bc2d791018396eebf23ebc7db3bbfdf8905109b9334841b00085d0117b7c2a3b70a85c0fcf307e7ebb6bd03acc0a9d1018eeae39b0530d1bb5a8f1f000a5f01020305b981c10102fd9316a603030089000069b89eff3d84edbf2392dfd55ea7e5bd44b5d7d30514ec873aff2c00062901030311e1efbaa507cec286d90c98dbefb702c4ebacf3078f8595d1050191f4b2019c8c0302008927000601010a0401030300000400
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block13 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨151,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block12 (.cons rankEightThird11component_15Block11 (.nil)))
      13 434 0x30302fda6950990c6890485fe870385c283078fce810501b2fc0f8c1c00060184010ebbcfa9188aa9cd0d95a6c310afc4cf05bac1c5054cd909f103020089020324cee483010498f51a9229000a02bb015c8ae7012d8607c9030300897498c6f7038e86e6f30cfff6e9fd0dddf0f4d104c9fafc9b05698e0bc80302008944f695c105e787f08902e3f9eaaf04c4d588c701c1c782ed0502bbaa14844b000848010fabc48ad903b1d9e5dd0cc689a0f308c890bf9f11dcbffab5050187920d8f0302008901fbc4b0ef0cd69d8b53ec90a501e297f6d902a9ade9f30507b1ff22da0302008944000601a2010303029d86d48101abf2fea502c78dc1ab02a1b1cfb760bb9abd0505dfe31ece200008390131faebf701119faa35820a00084d0107e4d5d48923ccf1c8cd15b59edc8331c0ffc2ef23a9acd6a50533ddfe5bea03022100083b01020305c9eabf010395b616dc0c000610012bbcd5f9011695ff3c8e0a000615010303088df2aeef01019b99fc019f860303008913000844010d2901dca8bf03f5cedb03f9eab50482a1e90486bdc30569af0bf7030200891c000a040100010005040103030603000e0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block14 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨131,2,true⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      23 189 0xb06010701900102dde7c902fff7bd0385cfbb0390ffb70396d7b50575d30dba1900062b010861010787c5fefb03839dffc702ad97aaa9018189ffed2b83aacf0524be07c403020089210005440189cedb016ac40da0030300890c000a290108b0d5eb4fc1b0b75baeea997389dddd7ef797bf055f880cef1900063401030302000832010a30014d80a88d0187fac8d949dbafe75daee5ab1f8fccb90553eb0cad030200891e0007010109040103030600010300810800290101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block15 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block14 (.nil))
      18 196 0xe06010303060003033bba9db7278bafd333c9869d4cc4b3b1598289fb0501bcd80f9b2000063001102e014debfe85058989c95bfae78743d9eaf337c9ace90501aee60ef51a00082e010c2a013af0988b53fb9dd75892b3f960c0e0bd64d7f6df0501a4aa0ed2030200891e000a04010303000024c1bab751dff99902c0d2d49902cfdce98f6ff4a385053ab408f11f000823014fc399f36980c7991ac188d102edfcb097029fbcf1cf0534cd08c90302008903030622001c0101050401030305000400
      (by decide) ⟨66, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block16 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩,⟨229,1,false⟩],231,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 325 0x303030301f9fe88c0956b91bac08901b3a0d5c08723db93c0836beaaec0810566870dd024000a019e015bc1bac30102b29717cd0a0008520159c6f374b59f4bafd10181ecb558e6e70519d806eb030200890da0ff80a50cad8d94d90c99e4edb70bf3949ef30bdfebf7d10501b3e8128b3800064a0103030ae7f6f301049bba1fab0303008910000763018ffddcbd0103a3ca1bd1030300891defcec2830ce6d8c0ef6987d3968104a29dc0a560c39895b70509eade2fef030200893100062b012dbb8ac6890cd8bcc2cd1f80abc283148a91c0ef26b280c0a5051dc09c52f403020089230008550101fff9ce8b08d59c9f9755a8c4d902f1dedfdd03fff9ed9f0501e79914c10302008956909faecd64a7d7b6a11cdadfe4ef6bb3b3ba8b23e6bbe8d9050cd2b036a30302008900000000010400814d0006080103030200050101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block17 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block16 (.nil))
      17 80 0x3030200091a01d0afd9010199d610ca09001a240102c0f9c1010183dd0fdf030300890000001100050401060601030306000305000708010203060001030081030306000104008110001d0101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block18 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩,⟨199,1,false⟩],201,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      11 437 0x30304c0ffef07c1c98b0881d5a50981edd909c1f9f3050181d80ecf0302008920000601b401020337a288ffcd0be2f4dba112b682ffef1fdc9fc98b26afadedd90503858919a921000e02f7016df5c50120d207aa0303008902b8dade9f12b9b08cfb689e9fb506939084a908e8c8f6e30501e4c013b42a000a019f0111d1bc8cfb0eacf485c70de6e884a90cdad081ed0c94c480cf0561f70cda030200891fd8b6dadd02aafb91a6f10ac8929e9f63d3db8cfb019099bfc4a90505adc121ce43000c7b01020355e79bf301c3e89e9f0293ffded141a2dfb50191ba9fe7050495961dd21f0006270160def493d97afd879add7facdfdbf301888c90de9f018cbbe99fb5050cbfc333ac21000a760108ad90fb8b25c5a6909722bdd5d3d91caeb4dadd19a6e49e9f0525becb58f803020089230008790105d3caa6f114b1d0d504c399acfb05aae785c701e3cd81ed0502a5e51680030200892e92d8f89703f6d898d359acb3fadd26a5a8c6f10ce1e2ecfb051088c43a9c030200894500062e0107d2fdb1a107e6fff0c507eaaafb8b07f181909707f4ac9add0570bbe1019a860302008924000601010604010303000000000600
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block19 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block18 (.cons rankEightThird11component_15Block17 (.nil)))
      16 396 0x2ec8383014ea20b830303008903030f00070392010704010600030309beb8f309fdcf9f06cebdd10a9d9ab506ee88e70573dd0e991d00086f0112e192d953e6ffdd06a0b0f31bf7d59f26e3a7b50502db9918cc1a000a01ae0128b9dedec511ab8483f93ff1d4ea9705e3d6d6d334aaa7bcf1051d90078f1e000625010c8fecf5e308a2ca8bcf0485a4a7a1118d98cec50ceff2ea970501cbf412ec1f00063c01030309bfeec50104e3de20d203030e00094f01030196c9a2e701e98ec5e302b8b78bcd4dda97a1019d82dd8b0503dbe51ce51f0006250152bda8b514d3efd1a92fe286a2e765feb3c5e301818cca97a1050b93b031ef1f000a770102bc8bb99f15b7dcf3fb20c2d3e8b50792c9d1a9129dc0c5e30521ba92561e00052b0108660105a1fca2ed08a0ccc3c101e0d48bcf05c6bdfbeb07b9b2f3f90502869615af0302008960d0c3dffb498ea6ccc7209aebf5a93dad9882ed14b9ddabcf050eab9a38c5030200894600061a0104d792d1a90164aeb80195cd030300891000080a01030302000f0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block20 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block19 (.nil))
      17 406 0x160a010604010600030307a2d88908c3dccd08dec88309949eef09af8aa505018f9d0eec1e00063f0116eacccd119794a1109ecaef0eadb88b0db4eed9053db109dc03020089020331f1e89b1d80d5e722b5d8892d9fdccd32d4deef0503add719db39000c01d00165b59f4caffb6eccb53feda96289e305248607b9030200890b92befcd90ab3c497dd10ebf58ef30a8486e59f10bcb7dcb50501fcad13da37000a640109ccad9f0105f5872291030300890e00087b0101d0e8f8a502dacdfcd901bdcbfdb701ebc2fef34ec0ffd10504cce91e8d1e00062601018d9281a8ef79d092f68b2f8680b8a528c5b0fcd96ccef3fef3050de6bb349220000a7a0113d9afbacd2ab3d7e2a126a1dfe8ef1dfdeff68b19ebf7fcd90529b3b15aa7030200892300086901020303c5bddf9701c2acdfd306a6f1efdd40e49ff105a5a9affb0502c4b916ac200006250129eac0e2a16196c5f9c50df8eaf68b45aff7e797618bbe9fdd0511df953b8f030200892300061a0103e6f2f68b017c9a93019cb6030300891000060101060401030302000f0101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block21 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      13 544 0x30306b9fbe103f4b58504e8fecb06d291d707c6db9d053e9b09a9030200895bb6f3a361e7ff8f1ebcfbe16580c58521d5c1d70501bad21093390006430105770182d78f0e9d85ab08d1958513aa9cb90ddeac930555de0ac90302008902032493b9e91edefdad2fd0d3a31c84df8f2cf6b5850504d8941bfd38000c0295014fdaab01109904d6030300892bdbd8bb9523b992a7892288dbf9871fa7ef9d831df7b8ef810530cd088d2a00084e0104d698bfb10bc1fedb9501c7b2eabb0ef7f1e98704fda5f8ad0575be0cb0030200890182c6b98e93079096e0d9bf02f8bfa0f3b102b087caf39505ffa7b4d9870502e0bc15b846000e02ae010b8acb950108a1b5259203030c0008510103030182a6cbd701e5dd8e9301f6a6999d0297b8afb102a881babb0506b6b720e0210006260101848e92a38575e0e3aab95bcba2cbd727a0a18e930d8ae0afb10513a3a738de030200892400072a0183e9a98f1c8583ffab56cde3852985d1aab90dd79b8e930539e9f662a203020089210008019f01020301ffd994bd06b6a59fd104ffc7d1bf02928cb59b5baee7890503c59618a8200006250133c9afbbab35e6d4e1b71198babeb936f5a7b4bd12a78d91bf0518e4a040aa1f00084c010fd5c2bbd303e8a7a2ff12e0e3e7f10884f3f5d502d6fbfcc70501aeec0f8d0302008908aee3bbad0cd1e3be810dacf8e98f0ee3a3bfab0fbeb8eab90501adbde401aa9a0302008948000601010a0401030300000400
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block22 : (⟨[⟨3,6,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨127,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      27 450 0x303020008290102030f8b04010600050701d102000002030bd00402000000000203089504010000160005010103010018010108018c012383d6e3ab0f81c9e1b71ebadfeeb90580c3a0bd14b9d9adbf0530e208a11e0008620104bea2b90102e1a015ec03030c000a01a5010cfdb8ba8105c885f4a504a9e893ab01edacd1b74f8ef0bd050197b20ea60302008902b9ddf5d687029592efae8368c9fcc7ad5cb0faba8101fce0eb93ab0508a3e025ec440010018001028e9fbbe901f1bb87ad01bbe6e9a350bead8f1aea8f850506d5ef21b01d000828014abbb8b3bb34a5b6d68748afd9fbe970c4a0c7ad0184cec3ed8f0514c0bb39e7030200892400082d010ee9eb9ab128a8bac29504f8ceb3bb1da4e6968729baf287ad053dc1b164901f00062d010650010303030343fb8e8305cbe18cef16d3da8101eecb84a502dac6d9b70503e28518e3210006250139e4b08e9518e1f0868913a1bada8708a0d0828302e09ad681051aaea741c61f000a4e0109a2e9fded09c7f0f8c109ce87b7cf09dab4b5eb09e0caf4f90501b9fe0fb1030200890d8392cf930ed1aec6bf09cfdcdab10fb8bcc2950ab6ead6870501b8c49501adb7030200894800050101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block23 : (⟨[⟨3,6,false⟩,⟨7,3,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨127,1,false⟩,⟨151,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 427 0x303020005250102030000000b8b02000002030b8a040210000601b7010000020307a10401000003030c0014010108018b0101e3c2bbf927bdda8bfd4bebbed31f9dbae3ff2ec6a2b6d5052fc308b51d0008620108daded30102df8616a303030c000a01a201058389b3eb0f87c083f70ddc90bbf90b85b1abfd09da81e3ff050198910eca0302008913dbcaeaed01f6a28bdbc175c6e4e3cf01c188fab3eb40add3bbf90508a8f726cb44000e7d0103030aa0fde301a5c7a3cf61b6ffa101f39ab6c501af8a92970506d98022841f0006250134ee8ff9a92b84a5aaed11cfaffde36db99ae3cf5484a5b6c505148b813af9030200892300082d010f8cf8ebfb0da1e9c0c714f0faf9a9248f9deaed2bdeafa3cf053eb694668c1f00062f010654010303020301cbf2bbc102b3c8ebe504c5ddd3eb02e7b483f704f9c8ebfd0503d89d19a1230008270128fd82dcc731a1afa6c357cfecc6ed35b3c5cbc15be282ebeb0519e9cb42eb030221000839016bbef38f08b69895ab0ce9ad898502e7b2dcb9079ac7d0930501c1b00fd80302008902abfeeaed0101bfeedb01b0ec030300893300050101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block24 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨127,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block21 (.cons rankEightThird11component_15Block20 (.cons rankEightThird11component_15Block22 (.cons rankEightThird11component_15Block23 (.nil)))))
      16 236 0x30305f0bbe30101bce810e40c0008310104cbd9fb07e1c6c701c3f3a909acbced038ee9cf0555b20afe190006770130bfb3a90104d5de1d890a000e77011001c30176a7a3013ff009c0030300896cb08a9d129a9cb101a7f5e8df47fbd1bb17fec5e90501bfd010bb0302290008320110a3acb179f49505b6b9bb0eafc48712ec89ad0555f60ae303020089020312e2a1bb0104d9bd1cc1030300892c000801010e4e0101b3e5fb017da40d81030300890d000f350107310133e5b38f029fe5ab6eadc9852fa5e8b90fe1f8930570ea0cc7030200891d000c04010001000504010303060300120101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block25 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩],129,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block15 (.cons rankEightThird11component_15Block13 (.cons rankEightThird11component_15Block8 (.cons rankEightThird11component_15Block7 (.cons rankEightThird11component_15Block6 (.nil))))))
      22 95 0x100a01060601030305000303050002ec868d02b6d0e902addda3029bf697029382d10565ab0bda210018310101f7db810488f09103d5d1c302ef94a702bbf5d9055ba20ba6030200891d000a04010001000504010303060300200101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block26 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],315,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      10 37 0xd08010512010303030004000c2c01030302000e0c010c08010103008104000b0101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block27 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],307,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block26 (.nil))
      15 46 0x2030503000b0c010f08010818010d01010b18010d08010612010303030303000303010300810c001b0101000100
      (by decide) ⟨153, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block28 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],283,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block27 (.nil))
      23 163 0x80601020306030009320101cfa3988b58eac19701c8c1ea991dce95dd018da5bedf0516cc07bd1c000a3301075c01052a01028687fbb901abeedebd57ada99302cf99e1bf01fad8ac9505148c07a31d00082b01030302000567018ff6dbc303a3d7ddef5ad29ec10299aeb8e502f8dcc5f7051395079a0302008903032200061a0106080106010103000303010300810800210101090c010203050300080101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block29 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨277,1,false⟩],293,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 153 0x80601020306030006340107280107fe8a8571d8acf902d4d8d701a6c5beb337c1ea9105178a07c71a00115d0105290102f5def9b702cf87c4b37ccaa8bd6fd7ec9102b5a2cbdb0514c407ad1c000e2b0136a8edcd0284d684a102a7889daf02ebeccfcb038e9ee8d90513cb07a403020089030300000303000000002b000608010601010300030304000606010103008104002b0101000100
      (by decide) ⟨146, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block30 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],279,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block28 (.nil))
      20 59 0x20302bc02af008208000a2201010300810005000906010203060003030507000918010303000300050c0112080103030303030500240101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block31 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨271,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 147 0x303020306050006350107290112edeb8701a9f5858306a4cead38d1d781028ecf96ab0517cc07d21b000f5b01076801019e8fe5cd43e299a101b9e5bdef16cbb38b018cced7d90514fe07b71c000e290142b2d8df56c2f3bb1690f2f502abe98fe901ebb78fa305148207ae030200890303000023000616010908010505010303030300000000010200810c00290101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block32 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨257,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      20 65 0x30302000a1801020302da02bd00820800082401072601090601020306000400050901111201050100090c0103030003000b080103030303030500240101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block33 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],259,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block30 (.cons rankEightThird11component_15Block29 (.cons rankEightThird11component_15Block31 (.nil))))
      15 281 0x203020305000203030305000884bb8188b103b8e2b7a89502d6e980adbb0192f692b88730fcdbbdad050a8304d8030200892c9e929304a9e7859f0288abc99104f39697c903b2999a9502d1dadbbb0190ddde87309f9fad081e8908905d00117f0106019301d602b603001201930106b7fe9780df059289d6c9bb07da97e5aaf504bf8fb6ade907879dc58fa30509b404d20302008904f6b0cddd01a0f19eb105d08bd29f05bce0adc702b4ce90fb03ef81ccf566efb0a902a1a2eca3081c9d0885030200895700050401072c0103000000030302030609000f4501020302cf02b200820303030303000e00061c010600000041c49d40b69b52c1d9031bcf07f9030300890303000003030000010300812200170101000100
      (by decide) ⟨129, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block34 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨239,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 66 0x20302f402c900820800082801064a010001000906010203060300071801010300810400101401110c01071601061301080601050003030303030700280101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block35 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],241,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block33 (.cons rankEightThird11component_15Block32 (.nil)))
      18 258 0x501e4010501c6010bdff1cf2199a38324e2eba12bf5fbdd2fbfc3fb0522b508b4030200890203030355fdef810ecac4950184c9efcb018683e4a338e8e6d760939fe912f8a29d3aa2dbaf081efe0898030200891fa8fddd3af8b5bd3fc5d48d45d7a7cd48e091ad4aa4c69d4dadaffd4ef1e4ed081df1088c030200892abfa9d730ff9bcb3289eec9349f94c535a9e7c3051da008850302008917b3e0c75d84ced5018bc1cddf031c86088103030089030301aa00160101063e01020302030005060103030600020302fe02c40a000c1c01010200810400061801020302f102c1008203030303030d00051e01030305030011010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block36 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨229,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      26 119 0x49bc9b9d0294feff91018b87c7bf01cef393bb44fbdbe90517d808811c000840010e4601083e0102f589a1a883098a9fafbeef7cade0b8810383b58feaa50486f8e7c3b705149e07d6030200890303002900051801020302000b1201070c010303000000000303030303000103008110002f0101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block37 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨229,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block36 (.nil))
      18 247 0x203039502d10600070190010601bc01020081030006018c0103f1a9dcbcbd04d7f5ccbfd101a5e39ee9bf01c7fcc4959b059ca8979789050b91058623000501830183b2d5b701a683b6f302d8defb8502efb5ccd537abe7d104a29190e701ea87abe34e82b9a10821b408df030200892e00080401085801000100070601030302030600020302cb02c000820e00063c01062801060000000ec8ed9561bcc4c904edcf87018af6b0a32ea7bae1051bf608a81e000c3c0101040081000003030303030b00072c0101fbecf087019c9594c301c4be8fed02959086c102bdb981eb0518eb088b0302008903030000030328001f0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block38 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨229,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block37 (.nil))
      22 405 0x3030200067701048c02ee0400057701090288010fe6c9d28f0bebd7a8df05a298c68509ee9e948703a4dfb1ad052ebe09ad1e00073d010702fd01083f0106004af7a1896bb793a518fd8b835ae3e1a37bd78cb308a9d981299d849139d6d9d90827c308f42700053801064001dc02e1008205000501aa0105018f0101bfb385af03c987bdb907aaefb6bb0eeebfa8bf12d0a7a1c10524eb08d90302008903030600000002030203060002030303060003e9e6948ba105bfea85f2c501a3a286d98b06aaebfee697028ea3ffccdd050ca60594030200893cecb4e302a3c9eaef01e2e48c8104a9b1d7d96198cea503e8cbf8eb20b2efb703a7e699fd0824f408f70185000e740107bed4c90146ba0cac09000c740104d2feb7e6f30180e5b3d19f0693a3919fd102d1b3d0c4b570bbf096e7050bee058d030200890a90cae901b99fb3f503a9be9ccb70d2a2d70290e6e8bb02e0f18bad048185d19104d18ff4830823cb08eb03020089000003035900062d0109e9899f0143f90c9b0303008903030310000b19010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block39 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨227,1,false⟩],295,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 64 0x3030203060500050c010536010d180101030081000003030800100c01082201061f01080601050003030400060a0103030000030303030309002a0101000100
      (by decide) ⟨147, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block40 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨227,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block39 (.nil))
      20 136 0x30100053b0122ecf9dd08dbb88528d3c19711b689d305e7adf10527ef08f9030200890303062000115201020100060601030600020303b102d90900101c01092a01a102d503000c2a01010200810400082601061a010618010203038802d1008203030303030d00052e010303050300052401020306030019010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block41 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],229,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block38 (.cons rankEightThird11component_15Block35 (.cons rankEightThird11component_15Block34 (.nil))))
      23 137 0x18ccd10a207f40303008903030500031100053b012cd0cec1209cf2852db8ab8b1a8383e7279ebced0525ef08dc0302008903030620000952010828010201000606010306000203039b02d00900161c010203038c02cc008203030303030d000532010102008103030507000524010303000003030507000b0101101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block42 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨211,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 118 0x8080108600101ddffb2b55f9283a902aff9c8e71fdbabe301f0c2f1a10515fb08801c000c30010203029af7ca998103b7a2d18fa55ea7ee88ab0485b894cab701acbdb1c3bd0514db07ef0302008928000604010712010f0c0103030300030300000000030302030303010300811400390101000100
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block43 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨211,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block42 (.nil))
      18 330 0x6ae8b85fd8b04cac8caba9704a4d2eb99d903d8e7acd8dd03b2f1cdb89f050c8b05a1230005019901fde4bb8102eca499b5029baab09b02f690eb9379b6dde702a59781f928bcf4cd01d49d98df0824a1098e2a000e01990104d6a09301459d0ccb0303008903030f0005018a01070601030302030600020302e702ce00820e000576010762010600000001a58ff9f3f102cdc680c1d5059c98dacbfb03a1e183e8c705f0b3ddf2ed050a8c05800302008901bddd8fc351a7f4af03f6d9e19104f18c96991b8da6e50383a5f98303c0bf93c70195bfdbed081ea608d4030200895a0006040105390105380103030303030500052d01010300810000229e9a913b90a7f501daef8edb01e39593a74bdcb18d051afa08b621000e2a0102bbd3af8b5a82d5d702bcb688d90187ce83dd2d9a819f0519db08ac0302008903030000030326001f0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block44 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨211,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block43 (.nil))
      19 390 0x83f01060060c2978118818ef171959af3468784bb30bff99f25dcb3d11095a8b505b1e2e7082af209a32700053801054001048502ef04000c02bd010da899d7f908b486d2c111859eeebb0fb3edecd30591a4cef10527fe09881e0006028101060100050283010203060002030303060004bf858ccfc712e8acfdc303c99febafed0499b4b2d4c101b391bbc6eb050dad05b02c000501c90197908fd50baaf0c90187dadac76f99e3af0380baaec301ebc9cdad03fcea98c102e7f9b7ab08288709a72a000e730106e182df014cbb0cee03030b000a01830104d78de2a2c5018cb7cfdff905e6c79be69702be9ec2e2d36a8a96a0f1050cf005a80302008901928782df3ecc93bb01f39cbc8d5efdfbf514eedbe90293cea4c701c9bf84bb03c89ecd990826d0099a03020089000003035800065d0109aaa7c109e5f28506befb930a83d7a706dce0b50549df0cdc030200890303032000053901020303b702df008203030303030d0005260101020081030306070015010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block45 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨211,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block44 (.nil))
      15 272 0x601d4010601dc0103f6038704000501dc010b018f010be9aecea96cf7a7f50de3d2b5fb0a8fbffebf08a5b6e2e1053aee0aa11d000e01db016ef7ecb6f504f0fec9f9e924fda492a701d0aa98d3a302a680d2f3e1050ef805ec0302008902e583c48701ddfed6bb0297fac78501c4a6ace5038bf2a89901fea29daf03c5ee98e302b89e8df9082ce80a9003020089560007060107310153d19ac51094c9cea912dfb381cf17f585e89b1abfef9bc1056bca0dff1d00064c01030100050c010300000300071601030306000203048502fd00820303030003031200062c01048fedf3850fe4bcf0c101aff9fbd705a1befaeb079aa1bab50532ba09df0302008903030600000003032a00130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block46 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨199,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 162 0x85c0102aec78dd902bbce9cdd01d1a8f1f302c291e49f01d7ecb9b50517a5089e1e000c2a01020301f2b9d09567f4908902b0e9dc8722d1b08301ebc6fc810515fb088d030200892200060401000100070601060801020303030005320101cca1f8b4af05def7fb9fcb03bdde91f6e507e8a2fcd59905c78993acb30512cd07e60302008927000a08010000000003030303020302030102008110003b0101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block47 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨199,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block46 (.nil))
      18 275 0x186e88bf939e3bbfd0194ffd5c372c4bda313a193ff31d59cc16ebdadc5018cf1b687081bf808970302008902030600030302030600020302fd02d83c00127c0102bcfafce0c502ffdfb1edf969d3d4a09703a191ccb4d3018b85eee6f1050ada0593030200892be5c48f03cefbc8bb01ddf1ef9502bb84fead02e9cec5f949fba58778c4ecd303c6e1d59108209008f503020089000056000e4401020302e102d500820800056901072c010600000070dbe5e506af9a9925c9a1f763fdb1b3018397b991051cca08d61e00082d01052901053a0101e4f9f9e7628fd8e301aff8d5cd20dac8a16ec3c58b051ba108cc0302008903030022000512010104008100000600060101030003030400210101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block48 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨199,1,false⟩],251,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block47 (.nil))
      19 555 0x4ac8a9c961b9c8ad18edb8c350f0cdab6cf297df08a4bdc124a687f532a6ed8f082dbe09c72500053801064001fe02fa03000c02de0111e9d399b10cde89e9e50bf1bdccc30a98a591ff09abd8f4dd052ab209aa1e000702dd010502a401020306000203030306000581e8f3a7d305c0c7a390ff01d5f8a6b7f105dff6bb85d501f5a7beacc7050e9405c42d000502d001d6c9bef901a8f5abfd01fb8bbcd301b58bab9b039fb7ddff0287a1bbf103f1cdeed502d9b7ccc7082abc09cb2c000f02ce01c3d3dce1e704c987b4dee301c19bf4a0cd04cbe1a0dda101c3f5e09f8b05518a0d9f2200070187010001000801830103f0bfd490a96785c48ded05a5d086bae302a2b4cbf4cf60e6eed1c5050dd305bc030200892be08a8b03ead6a3b70ecad8d902a9b6bfe101a3c7b6bd02f3f4eed301ee85e5af03beb39dc50828fa09bd50000e01bd010696e9e50481f7e90287cdf707dc83c305e1d9d1054e980d8d19000c01bd01020303d202ea008208000501ad01060182019feacdb901b29bb3bd0897ffa0db3bb3e6bf07a197d3dd0520fa08c41c00060182010600000003fffba58fe76ba6e3a6e301aad3e1dacd02a9addec2a102e8dadcf68b050ce805b5030200890188caf39502abcbd4a92dc3d18703c8dcf2af63eec6e301cad4ef8d0398a1bfe103ff87e88b0826b909b003020089000003035d000643010499d7cb08e4aff701b39d990697fb9d08caaa9f0549b30cfb03020089030303030322001c010100030300000500
      (by decide) ⟨125, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block49 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨199,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block48 (.nil))
      16 256 0x601d4010701dc01ed039303000501dc010c018e01ae8d85f907dbba8cd504ba84acd30bed88b3b708cbd2d3b5053eb40ac803021f000c01c80104ece28abc9901af9ff7c59d04f6cfeac9b3028ea29bb1df5a8bb3e5f5050e82068203020089019d8f86db02a1cff734afd7c97797e1e10198cbe6ed01a9a5e9b301cad9eebf01dbb3f185082a870ab60302008900000057000b4e010d8c9ff7fd05ceb2a19115ec84a0af01efbbb5db128d8db4f90572880eb40302008903030325000640010b34010600020303f3038800820a00062801000100071801088ab8a6e50135bf0a84030300890e00061001030300000303030303000303060d00160101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block50 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨197,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 367 0x30303c6fced1ca3f8871a94a3bb15f4faa313e5a5d70550a00be91b00142d011ee0a6800d96fe8025ac90ba04b2aa801cc7bcba0546e30bac030200891d000602cc0106010103000303030318988cd3068393cd1ca9c2850c91e5b90485f7930537ef0adb1f0006018801030351fab5c355baffbd1cbeaabf0332a70ab70303008920e0b0891c899bbf2bd5a08d40bad0f54aeda9a95086d5c35ab9adf75fd2da910830c20aa83c00054601829ff113ecb9fd16e8e8ff1ce1c7831fddf685052fbe0a9f0302008926f197dd02a9e9bd2eb5a9c347dfdda7229dc4e30fbcb8c14ea984e93bc7f8c7082dc50a9a030200890203020320c8ae9918bac98d178dcdcb14b3d6c71386db850526e509de030200891293adf95785a9f35083d79f6bd5b7d54280b1f764d3e5813afedfa35dd292ad08268709da0302008907c8b0db13a5fed102c2e5c906b7aa9b1b8f87f50523fe09d2030200890101008101b0001001011c1e01030302001b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block51 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨193,1,false⟩],369,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 161 0x20301abfcc7d378a1f0bf01a5fc81b10281b0a39502af8ab4870516d2089d1f00113b0107350101f594f1a3e504b2a1f5fa990698f4f5a3f701bbb5fcd3b303a288fbfd910514d3088523000d3501053401069de7b0ebc903f2f4cbc28d0289f7e5cec30782f897f3af0599fbb1ffe505139707f6030200892700060401060801000000000303030302030203030d0007080102030103008106003b0101000100
      (by decide) ⟨184, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block52 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨193,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block51 (.nil))
      20 251 0x5ca392aae305f8f9c59ccf1ee1868ea101fdd39789c502ed8c9fc797050b85059d0302008901bae2abed03a8dee1910287aa91d3308ed2ab049fdcfbe303e9f68bf902fea8aca502c8c1bcbb082190098703020089000057000a4701064501020302ec02da00820800056b01072d01060000001f94dfc301b089eaaf0ab1cac101f8c4afe552ec8ff7051dbc08e71f00122e0101cabfd3d103fa83f543bff19b01c2cbcbe7028291b98d051c8e08dd1c00084201053e01053d01080a010801010300030302b1a2a4ef55deb48b02b897b8a50185e5bcd92cccbef305188108ae030200890303000003032a00121601010300810400110101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block53 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨193,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block52 (.nil))
      18 529 0x2030303060004b9a984aac503c4a68fbff903b0e5d1ae970389e4d58ad302f6a496f8f1050ecc05cf030200890193aaedcf02e9ddfeeb318ea4c5019ae8ad9d03d4f7c7b902ecdcfed7019ca7ed93348da4b1082be509de5800060190010a018e015fa9eb8115e6d0b9b514a69dd0cb11a5b7fef70fe585968d0553cc0db91d0007018a010001000801860101e6b4acad9f01cd998883fb02c597cac0b504b594cfb9a905ad9391f5e3050e8905c72300055701fbc8d289018d9e83c102db9ae59f57e489f301e18ccb8702a5e0ebd103af89ace503f3ddcdaf082a9d09d02b000e01c001079ba0e708b2dcb308cbfbd508feba990997d9bb0550d00da619000c01c001020303e102ef06000701f50106018901dd8e89a112bb82f98149da838b0693d6a8ab08f8d4bafb0521fd08d50302008920000601d40101edc1efa7d105f2a2debcb502ccf4f7a59b01fbb69fbee704cfa5aeefcd050d9b05bf230005018b0197e4c39303fdceba9703c8fea0e10382e8d49902dfddedf502ce98bae302ab8dd4bf0299c8a1ad0827d209c3030200893000050401056c0101b284ed0681ffe106e4d49f08a9fd9b098cd1d9054bd70d94030200891d0006450100004dfbee913785d58b4cbad2b96981a4a177a4cd957eb6a1cf018cd9cac30193eb9efd081ce708a803020089020306000303020306000203038802dd0082030303030300030300000303064c001e0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block54 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨193,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block53 (.nil))
      15 319 0x49698edb8af01e4f8aef3cb02ffc7d78ee54ca88fd19901e6f7b7ecb3050e99068e0302008902aab2e2d901bf80da89038a83ffeb02f295a8cb02e69dfcfb0183abfff977b4d4a902ceafa5db082acc0acb0302008900000059000b4e010dbab9bae70291948d9504be9393cd099891a0bd0bc590a6f50575ce0ed01e00064e01030100065401094801077901e3038f00820500063c010801b10108f0e4e2bb01d5c5c2c90cf7fc84b505c5d9dda901ecc8c9e30537940a981e00073d0107018501083f01060062dfeafb3a99fdf96b8499bd3cfbb88f5dc29fe76de5d3d31f968acd2fb9beb9082ef309da2700083801020303e40380008203030303030d00053c0104beaf979b06eee8d99b0d83d4ebad088785ba9b0e9bf1ccad052bdb09bd03020089032300050801020302030605000b0d01030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block55 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],195,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block45 (.cons rankEightThird11component_15Block41 (.cons rankEightThird11component_15Block40 (.cons rankEightThird11component_15Block49 (.cons rankEightThird11component_15Block50 (.nil))))))
      19 260 0x3031bc5dfdd0159f70c96030300890f000766010501a90104a0d2f4c08f0195dde6b2ab02f8e981e08501f597a7dbb903d8a2c38993050ddc06a2230005640198b6aaed039efb90c103a086cc8f0189cc88b703a29dc3ab018ad7c48503a3a8fef9018be2ffd30829950aee0302008930000706010935011796bcac8309f7ac92ef17eb81fda103a7e486a5119bb9f0d7050181ad0f811f00065401030100061001086a0105460106100105000203048002f70082030303000e00083c0108dcbc83870cf1b792cb089f9ac0b70efbf4daad0aa9d888990535a609ec030200890303050026000a1001060100050a01060c01030303030500000003030a001d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block56 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨191,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 57 0xe2801082201051c010b0c01020302000d1201110e01050100070a010303000003030303030900250101080c01010300810400070101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block57 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨191,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block56 (.nil))
      20 118 0x20303f002f4008208000730010e1201050a010f4f01d202f00300084f010c35011ef9eea10690cc851afbe1cb12d8d69727c3ebdd051d8e08ad030200891d0006060102030603000926010618010203038502de00820800061c010c0c010a1001030303030300030300000303050d00220101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block58 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨191,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block57 (.nil))
      21 120 0x20303de0399060006018501181e010a3f010c3d01073101053f0122fba5e109dfaac517f0cf8b0fbcd0d71dcdf59d052fb109e00302008903030600030323001028010203020300060601030600020303f702f800820303030003031100061c0103030303050000000800101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block59 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],193,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block55 (.cons rankEightThird11component_15Block54 (.nil)))
      17 342 0x3031debbfdd02ffa29b09f9959f17ecfba71ee6eeab0562a90c1a00053e01054001070296010b8406c6008213d8e1e702d1e2a9c306c8a0cd02cdb293e570cbb8c102988aef01a5cd84bb3799d6e90826930bae2e001401950108d980d9f910aec28f9d11d28d82e31499a2e9ef15bcedddb5050195ba0fd91f00140195011e8cc8e9e95e89e195ad0a8498a3a3039a97d4978f02c6928ba585050dac06af0302008902d1909ec31c8fb3df02fff1dad101b3bbb0810298f1b7857ffb9e9b01e5b1a59f4cbb8cb50828860b84030200895200070601090181010789f2aef517908b9c8102adfbbaa707dad989ab0ab187f0ed050185af0f9f1f00065201030100060c01072001030302000610010600020303e203990082030303000303001100072c0109e28fe9f30885cceaab0ca0fe86ed0797abaac70bb2dcc7890540ac0add0302008903030600000003032a00150101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block60 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],183,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block59 (.cons rankEightThird11component_15Block58 (.nil)))
      18 74 0x62c01051a01195201060e010601000501011e2401020303bf03ab0082030303000c000a2001071e010b1201060100050c01000100070c01030303030500000003030a00190101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block61 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨173,1,false⟩],351,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 53 0x20303030505000d3801020302000d1201110e01050002000b0c010710010303000003030303020900050101030100380101000100
      (by decide) ⟨175, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block62 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨173,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block61 (.nil))
      19 125 0x29f7a3b30bc0c5a12c93e4dd12f698f106a7b2fb05209208e3030200891d0006060102030603000d2a01056001ae02f003000c2a01010200810400083e01061a01091801fe02e60300121801020302ec02e20082030900050f0103030200051601051001030300000203030306090005080103030503001e0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block63 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨173,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block62 (.nil))
      21 229 0x301000541010fb4f4f319ccd2c70591d1d11ed8c1b10a9dc0bb0534a90a9f1900065901060100080c010f019501020100060601030600020303d3038b09000f3b01e3cc91c107bde7cea576c485eb09eaf5acd703a3d1e49d05419d0bf0030200892000094e01d1038703000e4e0102f8a0a7d707d8b6f7ab04ddcdb3cb0a88c29f95078dd8dbb5053ef40be01e00084e01070a01071801063c01020303c7038300820303030003030e000646010bb0c0e3a101cbdfa7cd03e5c0a18b08998294870ab2e38dc5053b860bd003020089030305250017010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block64 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨173,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block63 (.nil))
      17 93 0x164d010cc1cfa10168880dbb03030b001e5d01135b01820303030003030008000947010495c1a418989b9101b1eb8c12c2a2a01b8abdea055be20cf6030200891d000e12010601000d0c01030303030500000003030a00170101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block65 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨173,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block64 (.nil))
      16 136 0x3030200070e010718010303060300076001050e01050801093c01154e0112e5ff860fced0e417f3bd900e82f9d316a7e5ff050180e50e8a1a000e4d0106180103030003000504010303060300063a01820303030303060009290101f4d5e104dbc8b112e8edc313e0beb306caea910574cf0dee0302008903030500000003032500130101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block66 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨167,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      41 427 0x30302000a2d010485b1e216ceb3dd0b8bdac111a485ea05e1acce0562be0db1030200891d000603ac010601010300030303030dcaa9d5014ddf0cd1030300890203030309d78cb90e83aa8d039d849339fbfdcb32e2b9cf2f95d7d127fc93d524afb1d70846800ca70302008946abf8bd46c3c4c92f80b2853edfd7e146cfaacf279cc59d2f8c988b0fd9b2d90843c10c960302008915a585a902a683e11783a8ff10d8fde70dc3e89b05428a0c8b030200891b84d7b92ac3ac812189db8f44cd95ef0e96b9ab3b93c4fd04dce8b931d9f48b083faf0c8501ab000601b901020316fee6b118fae8b507d4f7bb19f8e9b708d2f8bd0535fd0bbe0302008938b2edab01aee3d312e6a4b944d392cb35d5a68506a28c93478ce6eb17d9ccf90834fb0bb90302008916cdd5d3159e9fa510c298ab078a8ab702ae83bd05328a0bb00302008911fcd08113e19481228fced735a2f29f3eecc48343d1acf54d9afed951ffe7cb082f8e0b910302008917ec918b3ba8a7bf24cb98bb06a4af8b4d86b2d945bcd8ad36a9a3d52edfc9a9082cf70b8403020089020301b900200101181a0103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block67 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],431,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 172 0x303030302030203030305c9c2c1d302b1e5d2ff02dbe49a9df165f79bd502da98abe6c70512bc089429000c3101020304acf9b39ce5049b8ad7c39904988dc89ef7049293a9d6b3048f969ab291051280088d0302008929000604010a400106e2cfad859d02f3b4a5cbb10591babda1df7be6e1eebb0399ecf9c4e90510a307f3030200892600060c01080e0100000000040006010103000303010200810000010300810e003b0101000100
      (by decide) ⟨215, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block68 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],349,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block67 (.nil))
      27 216 0x2030303060500065f0107550179d6858501f2dec0b90181c08dd701a9edcc9338cf99b1051cb7098d1c000c2b01020327bcbf9101d5dce4f501c4ec95db01a38af7a701929aa88d051ae808fa1f00133701092f0142abf19745d4a99376a7bf9d01d7cdebb10288a181bb0518b908e01b000c360106010103000196b3ca9de304d3a9a0e3cf329198dfa106b1e48c86c50290cc8482970516db08cf2400083001062c0102b1dbf4a88f018382e8daab05e3aff4a8852bd6a2f3b9058c83aec1930515b908bf030200890303000003032c00330101000100
      (by decide) ⟨174, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block69 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],311,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block68 (.nil))
      14 471 0x20303b702fc06000c01bf0110e9c6c9bd0da9ce82c913f086ffd70bc9d1df8f12908adc9d051dd908c203020089220006019d0101b2a698ae8103e2fd91d8a50495e0fb9fab04fba8ceadb705ae8cb7f4bd050d8905d8230005019c01b3d5fdf30493d9b7038fecd9e103a1c0d2c101abaecb8502afa1cb93398fc3d701bd82c3e508279d09ed2a000e019c0104fcd2dd04d584a104ceb79704c19d8304bacff9054af10dcf19000e029f0103af02f8040007029f010761010600000002b2dbfcac8b059ce4f99597669ed48ed903d9d7fba1dd0593b4ceeb9f050bd005c40302008901948cb8c103c0cbded501e58bb3db03dbcbb2b302c9a0c0b702808b87b96de095bd24cadcbf0822f209ca55000e01830106b2e5bf048aa5eb0290f79507cdf29905d4c3c30542ce0d9f19000c01830104c6bde2e4e904c1eed6ccad01c294cbcca301c0cfc7c48f04bee4cebc85050b8c05bd03020089028aa2f9a3728efd8f58e0fde103a4f1d4c92684ff85038bc3d59b0cd6ffd702f295d5ed0821a409bf03020089000003035800063d0107d1ca8501f4bdc105dcfdef03e8cf8307d18fb1053fc50d8f030200891d00082401020302f502e800820800061401061101030300000303030003030303030d00140101000100
      (by decide) ⟨155, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block70 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],265,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block69 (.nil))
      14 538 0x2030303060003a8e9f284b70496a09c81f302db86a4c1bd04ccfbb180d10391e1b9c09b050cea068e030200895be1dfe527a9f2991ecb9ff702b9b5ff9f0d8dfbb302b0d7acfd04afa99102a7f8dadb0826c00acb5500120192010cdcc5c2db10acd6e2871598b6f48905b9c7cbad0aa5a7ddaf0562fe0ed11e001001910104a59cbac795039fadd5f389038985efe58702dcb6a3c98302c68ebdbb81050ce1068623000502dd01bcabbaef06cab8db01fff8849d0188f8978d02af96c9b90382a5e2cf6587c39301b896dca90826a40abd2a000a01cb010801c5011396d1809565d3ded106b29b808711cba9c2f31797f0e4a9055fbb0ebd1d001001ca01020303b70390008208000501ba01050186010a89a5f9e101e8fcbbd10f8193db9306b7ad82bf0292b9d69505289e09b71e0005018a010501e001049cf09d8abb03fbcc8df98704e1a6a8b8e901a999afa8ad028ef3c9e88f050cfe05fe030200896493cca102b2bcf38501bb8fe9bb1bfeb2830399d1c6b702f1ed98c902a2a4bced01fac08eff0826fb0aae03020089000058000604010303000017f2ffb5a706b9c9ee8b10e8a89bc50affebd99115aeca86cb0559ce0ea9030200890303030003030303030000006bc4aaf140afb9e179969bb36fcabb936ae4cb8328b2899123cc99816198eae308228e0985570008210118a4cddd1ebda89517daadbb0a94b88703b1bdad051ed608d10302008902030620001a0101000100
      (by decide) ⟨132, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block71 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block70 (.nil))
      16 254 0x19fdfcfcf14e8a4eb01a4b6e9c5768f85f95efb94930522870bc2030200890000030323000a0280011286b4a7c504d586dbfd0d97b688e308dca6efcb119ed69cb105018ba10ff51f00064c010301000652010946010f77010901b3010585a199b903fbefee990a8ed2d7eb09e0ecf48b03a0a4a6d90541a80b8b1e00073d01074901063d010303060022e7d0dd379997fd2af792d339f3d8cf12b387ff2dd1d3a5069182d521afcdfb0837c30ac729000538010840018203030303030600073c010ce3bf8a9501a68cdee10e818bdb8f0a97a5ccd308a2b2c5b50533e10aa803020089032300050801020302030605000b0d01030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block72 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block71 (.nil))
      16 248 0x30302000e01cc010601000501d0010dc3adfd58d4f7916597edff7e9ddbdb018ae0d2c90527ea0cae1a00062f010001000a01ba0198e59a8302909ac59f1098f0a4a106f8b08fc502a89085970501b0fb118a1e00146701028dc0b893c901b89085c68d59eae886c302fdcfabb7af029faa8df7e5051eb10c800302008926000506010953010681dfbc9713c883f0830280cabedd06c2d6d08108e3dcd8d305019df510cb1f00064d01030002000c1e01030302000610010303060300063a0182030303030306000929010b889bdd25d9c89d03d8899f0cc8c2df1180dfbf054c980bd60302008903030600000003032500130101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block73 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨163,1,false⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block72 (.nil))
      17 222 0x203098605fe0082119982cf13a3f09313d0ad8914a9a6f514d5e3eb050190c80fef0302008926000744010856010601ce01820100054001075201078df8f70fe9de8b09e9c0fb1497d0d50e97b3c5050186db0fa81a00065e0106000200085c01030302000a1001050e010704010601000e6d01055f0106010007280158849aeb768df8f71dac88f9018592e7fd2cb0f7ff0525a30cc61a0006310100010006370105310110989bd0fd0c8fa2feb90bb8b9c6830a8ae6d59709b3fd9ce10501c3b711ab03020089030303000303032a0005050103030200150101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block74 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],445,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 202 0x30306faa998dfed5ff492ecc107c3a7f582cf05bac0f386eb04b68db288f905139708a724000c3001020304f2b5a1a9db028cbbb2eda706f489cff8c959bebbcf8d05c18cd8daaf0512d808a024000e3701073501eea2909da301e09bbf818f07eaf9ffe9e103adeb929b85018fa3dbb3d70510f3088622000c330106350106e291fc9fd702f399feb29302a0dba9b59d7bddffbbb1299faabebb05108c07fa030200892500060401000002000601010300030304000d06010200810000010000810900370101000100
      (by decide) ⟨222, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block75 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],355,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block74 (.nil))
      29 201 0x30301e8a5ebbb0188a3e0874db7a3e901d8e789ad019dfacd8f051dc209a31f000c2801020359c5b9ef729bfc8b76aab1e57ec79d990182d5d2f3051beb09901c00133501092d0135b7c18966aafe8d11e7eb837ee4dccf2aa1c9c50519b108f519000c2f0106010103000bf1ecdd2e81b1d103fba49f01cea39edb01a49d91a90517ca08e41d000e31010591a3dadbb1039da5ccfb95048e95a1e2bb05eff4cbb18706e0e4a098ad0516a208d4030200892700060401000003030303020302030a00370101000100
      (by decide) ⟨177, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block76 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],313,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block75 (.nil))
      16 363 0xb95ffb70bbeb1b913adc98b238bf8af2afb9081051e8708d019000545010502c70103ab038004001202af01000003e68b80edb50486f78682a90585998989e701acfd8280e302ab9f8588a1050c8905d125000501830187f8f5b702cfdebdeb028590ccc501a1d3b5bd6ff4e9f95785c49725a6f8d30cb7d2f108249d09e228000e01840104ba87a908adf0e507c0c6d305e5f2af04f8c89d0545940dbf030200891d0009019201c7abf9dfd702df8da6ea9302e38899819d02eafdfdafb102eef8efc6bb050bc205cb0302008902fd9ae3c901a3b0868d7f88f6c303af9be0a336bad7af038af4d0d91293c7e502e6cdc18f0822c709d6030200895400050401054501068ad493a8cb01a8bce0e8930886d3bece8103b9dad1d8a501939e9b9db70541fc0daf0302008927000a4c010512018402ef03000c1801020303030600020302f302eb008203031000061e0100000200090e010d11010303030003030303030900120101000100
      (by decide) ⟨156, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block77 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block76 (.nil))
      15 447 0x7c89c7dfab02b9a1c2a9b703bdf88892b968b5ebb8bd01ed8cb1a1bf050c9f069421000502db01d0daa1810190a6d7a503929aaef315939fa7308cf2b7029786f6f502b280ca85668098d70824df0ad629001201c80105b7fdc7f702aaa3c3b301e7ff97fd63b6c191219295db05638e0ee01c001001ca01020303a5039806000c02980101ab839c9d0f80d2b0b50687b5f3fd05809bbae70cf29dbe890529e309ce1e000a02970103ebc2a497850383e4aebeb904c193a9d7d702cff5b3d293048da4aeebb1050cb6068c03020089019c84bee742efd1e33481bfcd01b4a7fded16a59ba101a5b9ebd707b7898b0196cbd9c10825a40ac70302008900000000580005330105018e0116e6e9b2e109e2f6a88507ccf8bbcb03a0fce2d7018afef69d055d840ecb1e0006018d0103000200065e01000029ebccd558b2c6f10df999c77899d6d96fd683ff2de0a9af259cd6d55ecedecb0823b5099b27000821011ba7cde325be99f71892a0a32ac9c0811d9dc6ad051fec08e50302008902030600020303b103830082030303030300030300001cda98910bf0ad89bd06f9a1e7c511da96c2930ce38ba09b051eea08d7030200890303065700180101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block78 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block77 (.nil))
      22 287 0x30302000f76010901e90105a087aac14193d88301e082b8eb049ddffabb05bccedba30543e70ba61d00073d01074901030302000601e201060051dcbbfb0993dbeb1b9ee9a933add0d13fb584a545b8de8f51c091e357c3ebcd0839d30ae127000738010601b7018201000501ab010773010ba8999bf70cf396a5cb08bbef8dcb0dd8d4eab509a1add2b50535de0ac11e000679010600000002030207000506010303060002030ade069c00820288a0e2bb03a19dbde701e5f8c3c90395e5b3c10298f7b7ad01dac0b9a35dd2bd8f1f9bbf850824ba0ae5030200893b000606010842011085e487a50ab08bfc8905accc82b713e4f3dde30ee1b3e4910566e20ef4030200890303030003030329000715010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block79 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block78 (.nil))
      16 293 0x1d88f6c30cbad7af09d8a7c10493c7e501b197f70524ba0ccc1900105d010ca2a1a6d507eaa7b4a10a8bf0b5bf0ecf82b7fb10f0cbb9990501b7dd11b31f00145d011ef6c0b7018c98bef33bd694fd2eddbfd172a7949b0527fd0c9d1a00062f010001000a53019b839fed0aec8387f50289818acf03ced6ada70df7adcda50501a3fa10f31e001301a70105019b010601930106010006019a018201000e01890106c6e48712d7cee01af0d993069d9aa00eb6a4d3054f8d0bf21900065a01060100072b014a8cdb914dd4dcb50183e7f09b4fb8dd870185cbf0ed051fab0bde030200891f000506010935011084d1d6fd12dad4e6d905ac9b9cff1485d6aec706d79ce4ed050190ca109c03020089030303000303032a0005050103030200110101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block80 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨157,1,false⟩],169,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block79 (.nil))
      16 169 0x1256010688b2fc1588ceba10b1aee60782efbe02abcfea05018bee0fce030200891e000a3a01072c01070c010514010e018601820100055501062201054901060100094901020314a70ce40082080008060106310103f3dbcd8501d694fcb901a6c999d747b1d49317e5f1b10501caf311d5030200890303030003030303030000002d000815010492a8810178ef0dda03030089000003030012000504010303060300140101000100
      (by decide) ⟨84, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block81 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],159,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block73 (.cons rankEightThird11component_15Block65 (.cons rankEightThird11component_15Block60 (.cons rankEightThird11component_15Block66 (.nil)))))
      23 173 0x516010a6201065c0106018101054c011198d59129b49b26cdd2ff17f38ee710c5ecdb0cef9bd505c1f9c901eba8c30813df05c10302008915dcb08b02a1edbd17d6ebab1198d5910df9ca8405018a9b0eca42000e2b01060003030ef58fcd02e1b18d04fcafef09b2adb30bcdac95057d930eae030200892100050e01084401051e011b01010a2401038cf518ab09b6030300890b000810010601010301000504010303050300120101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block82 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],469,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 136 0x735019cdaf3fba103d5d885a2c506b4e694a98b03f296cdf69706d1a4dcfcdd0511c9089a22000c3501073701c9f19690dd02da9f80d4f106d4d488f09f06afb8d786fb028fe89d82a90510de088e0302008926000604010a1c01051701000100080601061601030302000606010303030303000203010200810000010000811200370101000100
      (by decide) ⟨234, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block83 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],381,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block82 (.nil))
      30 211 0x708010a2e01e7dca301938f9b8f72b6bfe13185898510acadd7051ab2098b19000c300106010103004bc6fcdf6f8da3bb01d0efd4f50180f0b6e901e2d2e8a30518c208fa1e000e2c014e8db6eefb21bcceafc71a84bcfaa90b949a8fed03dc88dacf05179308ea1e000e68010303020302030303019897ffbd8f06f9d48d83ab32ddaabf8502a8c6d9d6b903a3bbb1a2930513f808bc2a000c3001020304a49ce1c689058cc984c2cd03fbc783c28301d9c381c0ef48c180c0a50513b708b503020089280008040103030200390101000100
      (by decide) ⟨190, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block84 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block83 (.nil))
      19 298 0x38593c5d4dd41b08998f102eea9f28c9f0282b3b3a2fb04afad9c96a9050bfc05d92200055701a2f5f7f702c4f2c49302b59cd0ed76dfb8f50295f0eaa16789c5cf02869af6fb57b3d2a90823f609ef29000801f601087c0107d0ada904c493bd02c5b9e307b486df05b5ad850544cb0dd1030200891d000610010512019302f603001218010203038102f300820800057701072d0103030600018bd9fba90182c484ed2ec8d3e37df989cf29fdd8c5051ed809ba1f000c2801020327a8bba501ebdec7d90d8dbeb74eca97f36fa8c4d1051cf809a70302008903030000030326000a0101133e01053f0107b5c98aa6b70396fadfebf302bcc383b7bd0187d3caced12d9bee9a9b053acc0d880302008926000701010912010303030003030303030900080101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block85 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block84 (.nil))
      18 489 0x1afb4f2c52ff4ddf93abca6974fcbb6d35a92fef10522b90ae21a0006029801030302000802940102b380d59b0183c9b6e709808dded92bede7cd08a8b28fbf0560de0ef01d00070294010001000802900135aadba138e090d511e3c98b05adcfbb3abaebaf5581b9a913bea3e52e84f1df0824e909b225000821011ed6f5c906f9a3850a9cfcc310e4afbf148888fd05218e08fc03020089020306000203039a038b27000c01c20110fea0e4910fe3f4cbed0ca385ace305a1a6eecf01e0b7cfc505208708ed0302008922000601a20104c388dbd1d50492e4a797c901c182f3f0c701b0f6e2b2c303f2cc849bc1050bff05f40302008901c79cb2af02e3b9f58b42b490e503d4dcc1cd03b1c8d6b901b3d6dda70190c2f29302eba180910823fe0a9e530010019f0105eed3d10684b3e507b7a6bb0281bbf703b4aecd0550eb0e9319000c019f010203039d03870082080005018f010764010303060000003f94e3cca7048d8bc2e5a31586f6c48d0397b8a1c1e104d8d0f780cb050c9805df270005580186e9f4d501a7bfd6c902a8ecd0e703d5a8c98f37eac7c362f9c5cd01b997c1e101e4a6bfeb0824ca09fa03020089000030000604010303000004d0e78b04bbdfd704b89eb904b19bfd04addadf0547f40de103020089030303030326001a0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block86 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block85 (.nil))
      19 323 0x802b70106004994b08106bbdaf552bac19b43d1bcc33c9cfa9738c2d981318e96d52db3f5bf083bf80afc27000739010c01fa010902bc01079586de8108f0c7e8cd06f3fefc8302faeda2ef7ea4b6a50537ef0adb1d000a01f701020302030600020303030600019adb98c95cb5c78d70c095c30198d5b2af01ace080e50521f60b80280010590106f1d7e1d713e4a9f5d302a5f2cb9d0eb9c397b114c3abbdbb056aed0f9a1e001059011480afeb23a1c0f744f8ccf90188a6e4fd01a9fdf0ff0522c60af103020089000003032300080182011385bea0e515f69d82b90eb08bb9bf17aeccb3a30fe8baeaa90567860f851e00063e0103000200050e01083801820303030303060005440104f3c1e3b904b5918db50cb7b7c3c30ca2d1fc97048bc5fedd052bb709e603020089030306250015010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block87 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block86 (.nil))
      16 183 0x3030200061001100192010a3f01066601060100086801b6d9faddbb02c682dac88703d49fd6e9e9028dd78abdad039bf486df8f051c8c0bfc030200892600050601094d010fd3deee8506dadfc1b912c09ff0e7029e9feb930e83e09ac1050196aa10c51f00064c01030002000c180103030303060500063f018203030303030600092e0104d4ae81a908d99b8e8d01c6e4d5e30adbd1d4bf03c99b9c950546c00bc20302008903030600000003032a00130101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block88 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block87 (.nil))
      13 236 0x2030fe10d8406000e780107b395ccc105c9a0f59d0dd5f5ce9b0d87f9b18f04ada8bb850501c4fc12821f000e78010a270105c3d4910a85c3fd13dfe6c30ca6bbf31680deb90576c30dfd030200891d00071a0105040103030600020312ab0cea00820c00060601075701d7af829f0dfa96e3db0780b384950ab6d5cfa903bcf1efe30501bf8311df1e00145d01758de4bd46c5add156c3a7bf76bf9b9b0186bd95890524e70cbc1a00062f0100010009350105e5cd80d3058dd680af0886ead5e10df99480c510f2a8d5f70501aabc119d03020089030303000303032a00050501030302000d0101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block89 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨151,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block88 (.nil))
      18 164 0x3030003000861018ba79e930a8cb9e19f09b7a7c1e1088d8382e507b7f0e3a70501bb8d13cd1e00065c01030100062e010b56010af08ce501018ad310be030300890e00073e010950010c56010e83ca9d0681c4b112bfa3870280c1bb0ebea091050187d70ff5030200891e000a3a01072c01070c010514010504010303060300061f018203030303030003030900060a01030306030005070103030200170101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block90 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      30 46 0xf3c010f2001020302030305000b0c01020302000e1001050100070a010303000003030303030900360101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block91 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],331,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block90 (.nil))
      26 86 0x2030397038100820800071e010b1a010520019002fe00820500082a010970010f0c01081001060002000c0c0109160107060102030303050500052e010300030304001b01010b1001030303030505000a0101000100
      (by decide) ⟨165, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block92 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block91 (.nil))
      18 88 0x1b2e012155010e530116d3d4c114ede8b107c6c6eb13faf2a906d3d0e30525a809bb030200890203060003030203062600182c01820303030003030008000d1201020100050a010303000003030303050900200101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block93 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block92 (.nil))
      22 119 0x3030303030006001a1c01030302000d4101085d0105430105c6b5dd16ec999b01ece79f1195a38318e9c0f5053cdf0b8503020089031e00071c01050100072a010a280102030203060002030303060b00061a01820303030003030700081c0103030303050000000800101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block94 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block93 (.nil))
      16 63 0x222e010303000300070401060100161c010b1a010300000300111e010612010600020300050c01030300030005080103030500000003030800150101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block95 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨149,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block94 (.nil))
      19 63 0x73201111a01061c01172a0105110103030003001f2e0103030200070e01061601070401060100050801060a010303050300050701030302001b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block96 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],421,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      31 49 0xe2001020302030305000b0c01020302000c10010e0e010a100103030003000506010500030303030307003a0101000100
      (by decide) ⟨210, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block97 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],339,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block96 (.nil))
      27 62 0xf1001062c010916010601000645018201000c0c010f16010f100108420103030303030500050401030302002b0101050a01020303030500000000000a00
      (by decide) ⟨169, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block98 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block97 (.nil))
      20 90 0x95501030302000757010a390117beacfb1ecaa7af1fe1d18d2290a4c923a7cea70528cb09ee0302008902030600030302030626002d2e01070a012e1c0182030303040005060100000303000002030303050b001e0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block99 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block98 (.nil))
      22 112 0x113f0107530103010005410116f1a8bd18efc5c91999f58b19eed48f1a9983d10542880bc2030200890303062000060c01113e01020306030005140106000200071c01143001820303030303000008000c1401080c01072601020303030505001101010a0c0103030200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block100 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block99 (.nil))
      17 75 0x51201074201060100054401182001076301820100053c010e2401082201070a01060100060c01171a01030100070e01000002030303050000000303000003030303061300180101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block101 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨137,1,false⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block100 (.nil))
      19 66 0x51801115601075401061a010b2a01122e010c0e01050100070401060003030400141a01030303030305000710010203030305050005070103030200190101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block102 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],139,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block81 (.cons rankEightThird11component_15Block80 (.cons rankEightThird11component_15Block89 (.cons rankEightThird11component_15Block95 (.nil)))))
      16 186 0x3030200050e01070401050100084f010547010501000d4701020343852ff9060008450101d5c1d1fd0cb9a5b6c1058f99bfa704938cbceb0ac18bb1c90501b8b813fd1f00144a010b7b01820100060601062f0105e0affdc92dc3fce101f5bad4c30585a8848706cd9edbe90501bcc7139d03020089030303000303030303002c000a280107acfcb70ed089ff0feba1cb12a1d0e313bce8af05018c851095030200890000000003030025000504010303060300140101000100
      (by decide) ⟨69, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block103 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨131,2,true⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 295 0x30302000856010802960102010005450104c4ef890e8fb7ed0fdbeed312f4dc9f14c193850571e10fd819000821010aaee5ea07c6ec8d0adbb8ad1184d0ed14999d8d056ddb0fc219000627010601ca01030304edc9a70ee5d1db0984b5e313e1d5f50e80b9fd0566fe0fad1b00067b01020302030caad1a907cec0d50efcd0f30db3a0d704bbe09d0557dd0ed20302008913c1b98524bccfa106c0bdd72091d0e72cfa9aaf0295bf9d0efe88e515b2adc90856890ecc030200890b8aa1a70151b10ec003030089030306cb91b3f902e9ac83fd029985e6d378b9abff28938ed5054cc70e99750008260104b7bf84b907c1f29b8b06dbf7bb8f059081fb9704aa879b9b0549830e8903020089000024000601010301002f01010a0c0103030200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block104 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨131,2,true⟩],167,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block103 (.nil))
      23 171 0xb18010c4601090192010c01900107f7078200820a8bb58c0f96f6f108b6f1e10a9087d803b082c80501a4bf12cb03022200105201020308d206f400820ad8a2a10987b08d08e4c7df089ef78307fc8ed50501a6fd12a703022400051e01072e0109ec06db00820fee80d50101a9ac11e41000062e010b2c01052601030100051c0102030af806b8008205aeafc80101a086118803030089000003030000030303030621002a0101000100
      (by decide) ⟨83, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block105 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨131,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block104 (.nil))
      17 61 0x514010d26010601000610010b3e0110120106010103010007360106140107d88cb5010191f8149d030300890e00061c01190101050401030305000400
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block106 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,true⟩],619,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 74 0x20305af059106000a100102030595058b008208000604010a2001020302000616010201000516010303000004000a1601030100090801080a01030303030102008108003d0101000100
      (by decide) ⟨309, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block107 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],525,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block106 (.nil))
      28 184 0x6fcb893c5eb0590ab9b9df707a8bfb2c1f9049aa4df89fd06b2b8f6adff0510f008bf23000c2f0104ce829aced50491e1a5d8c901c4d688efc703f3d0eb9dc301a6c5ceb4c10510b208b9030200892700096b01064101076301020306c5b186a9df01d4ecfeb6bb07c0cb968df5039bd789bce901899d8394a3050edf089c0302008929000a1c01020302000628010303020305d6059808000a1001020305c8059500820800060401000003030303030700340101000100
      (by decide) ⟨262, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block108 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],433,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block107 (.nil))
      32 231 0x30302030203030305edaea0baa702c193e9aba30695e299be8d6b86cde3e104bfd4fdf6cb0517db099e2a000c3101020305b6d0f4dcb105fecd96cc9501e7c5d1c9bb06a2cba7c487028bc3e2c1ad05178d09972500166f0105b4b8de95890695f5c8adcd0486bed2878306c6d3fdb9ef04b79d8793a50514f208f923000c360108380101dabd97a7a503d8ccaac7d902efc9cbe2b7019dc48e97f334c1afb2d10513f308ec22000c3b0108010103000303048b9997d4bd05f1e1f0ffd101aeb387f1bf06e5869dd59b02a1d7b4c7890511d308d10302008903030000030331003b0101000100
      (by decide) ⟨216, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block109 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],353,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block108 (.nil))
      25 228 0x5028f01820100057901073801030306006380eca3d1039ea980d8b501f9f7fee19b04bbfd8af2e70397cc88fbcd051a900aa726000a390106330102030203060001f29a91b0ad0387e892a7810490e0b3908f0182cdb0e2ab028bc5d1cbb9051ab50a920302008900002f000f3501092d01679bd7db2c9e93a722b3f2c90edfb18d04f590af051fb009f519000c3001060101030001b085c1f701d084a5b33ad795fd01e083d7914ad6c7db051d9309e21e000e2901538e8ff345de929f6ba7cad101b6babbb501dc83f3e7051bc309d0030200891f00080401030302002f0101000100
      (by decide) ⟨176, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block110 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],337,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block109 (.nil))
      34 326 0x4ffd1ef38e5c38b01d59ba552d8bbd91bc893f30522b20ae1030200891d00052a0105350106a1c1b106f89d9504c8f6bb07a3cb8704f4a4ad0551c70eef1900067c010b01f50182030303000602a2010000020303030607000a028e0105028f0106928dbd918f01bf94b0f7ab07ae95d4fb850393e4dba2b90186cc9eb6930545d50e9f23000601a30107e1cfa2bdb30293abd891df05aaaeb5d39103baf7f299f506d1facfdba70541d90e822300062b01030307b399cabcc501f8a8e2f7f902bbddee949703c2c884ccd30485fd8fe8f1053bf40dd9250006270170c9a08da907fec0de92ed25c38ad9e302d4eaf4dbcf03ecbee9dcc50537d30dbf030200890303028cf3ebb8ad04e8d0fead8159d1a3e88f01cdc5d4e4ab06d0b9e0a5b90534c70da6030200890203030351003101010710010303030003030303030900060101000100
      (by decide) ⟨168, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block111 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],283,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block110 (.nil))
      17 327 0x20313bb0bde008208000c01e00108b382dc930cbda8e9bf02e6abc9b10494b8a3950f99c29d87057382109c1e001001e00125c0c3a12ccee0c54f8cdf8b3abdbf933095ef975cfbbdd952d3eddd1bc6cf9f082be40a9f25000821011faf8ed11d8df0b522e9b89b09d9fae70fb5c2cd0527af09e303020089020306200014019201c9d599a90b89eda6ed06e19c98e30ee9f9adcf0ac1a89fc505268f09d30302008921000672012bf4f5975efcfdd30ed1d1dd1fd4a9f1018182adfb0522960b951a000974010740010f8efe8989039ab2a8cd0cd6b2d88308da99b7ef129699e7a505608f0fb603022000055d010001000d5901820100064b01082e0103030600000001b1a296fd66e7fc9101b8ac9cff019fc3bedb3596bfc90523820aed030200892600061a010303000004c8a7970155bf0f8003030089030303030316001c0101000100
      (by decide) ⟨141, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block112 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block111 (.nil))
      20 266 0x83d01060038f584e122efbb852bb686cb36e9c0d33cc39dd73fb08c994589e99d47f6d7df0847a20bfb27000734011301c601028da298f973b39cfd59e0ddd326bbdeff0ce99fd50542b70b19000801c801054e0102010005060103030600020311ec0bff0a000e420108e4c6e9ef0f8db0bb8b109497b3a512a1e5a3d913a8cc9bf3057f8510ca1e00104201020312d30bee008203030a000a01840111cbd4e0bd0ab7edfad105eec6f5bf10fffca49b0cb6d59f89057ac310b31e00063e0103000200050e01083801820303030303060007440126f6eb890483c5e5cd0cfcf98305f1eda2ef01fba4b6a50533d20ad703020089030306230015010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block113 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block112 (.nil))
      17 185 0x2000c0185010ca4bffcdb05a1f6eca7048c95a9c901e0d2a48d4af0e1af0501b48912e51e000f018601090184010a019a010c01840102c49db11ae7c4950aecc2fb08f7ec8716fe96ad0561e50d9d030200891d00096d01074b01050601084b01dbccf9ed0b9791e2c1019ec4a8cf0ef4f496eb04fca6dcf90501b2de1284030200890303032500062401051c01061801060100062101820100080c01000100050c010303030003030600000003030c00170101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block114 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],175,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block113 (.nil))
      16 180 0x30302000a1001050e0108018801084b0105430106010009430102032fcd2f9300820800076e01c1fedfc1028798e2e507f1ef98eb05b3cd99f70b9ea3cffd0501afed13d21e000e6e010a27010985d6e10aaba785128bf6cb0afe8f9712dededd056bac0f9e030200891d0007470107040106000303040008370109cbdccbf70cb9b2a7b30887e587fd0df09d959109becff5db0501b29413ac03020089030303000303032a0007070103030200130101000100
      (by decide) ⟨87, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block115 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨127,1,false⟩],141,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block114 (.nil))
      17 222 0x30304000c028801057301ab89dce4a702b4e2c8b5a363d8c9cc8d66f69891e102bb9de5c0cb0501879f169b21000d39010d01cc0105b2fceab508f39ee7a909bdf9e6e70ad3afe5e30b9e8ae5a1050190fd15e41f00183f0102030187de58f0008209ece3fa8b049caaeb9703a4a1a8d901b48ea3dd3c84e19f05019ab015b02700065a010301000731010c19010cdcc3e50170df11fd030300890d00093b0107040106000303030500052a010bcd8bd107bbd1f50fc0c09b0e9082a704dad68d0572b411ad03020089030306200005070103030200170101000100
      (by decide) ⟨70, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block116 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩],127,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block105 (.cons rankEightThird11component_15Block102 (.cons rankEightThird11component_15Block101 (.cons rankEightThird11component_15Block115 (.nil)))))
      18 95 0x3030200071a010828010773010601000d4701059d03b200820600055301081801070101083b010501000504010303060002030187b759c000820d001214010e1801061201030100050f010203030305050005070103030200190101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block117 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨113,2,true⟩],201,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      24 119 0x30338feacd35f8fc2ef33febee140d9c69515c8c287057fe20ef51b000a39010303020014370141bacef559b581895db489b765b29a9369b1a2c10570d60ea903020089000003032100050101070e0101010081030500050a0108080103010007040102030603000706010103008104002b0101000100
      (by decide) ⟨100, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block118 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨113,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block117 (.nil))
      22 297 0x30325d396852fdffbd13ddd8ea70ff5a99b1df2bbf10501c8be11a50302008920000649010c450119c4d89d0144d709e60303008902e9f49e8fa304ee8ecc8cff02d2c9c190d103a9a7d0bac5018de2c5be970501ce8610fc310006018e01000002000e018a0105b7cfe764e8e59701e7cfb6f10194c1afef0297a881c9054ec00aa61c0008260102c18d98b901f3a4e3c901e6a8dae101ccb0c99101bfb4c0a90546d909f80302008922001206010654013e9c8fe11ad5998514dedacb08f1ddd702fb9f9d05019e8f0fcc1a000854010a50010baccdd2cf6abed7e3bf339ad5b9b952f683bf891bd281958305318508dd0302008903030600030345bafc9f038bc7bb36a3d4953fa3eda9158bf9e305018f970fae03020089460006040103030200250101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block119 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      28 48 0x5120113280103030200140a010a1a01030302000a0601050100090c0103030000020500050101030100340101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block120 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],391,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block119 (.nil))
      32 59 0x612010001000610010f3e010b1401052801020302030305000b0c01020302000a12010303020303030500030303030300030310003b0101000100
      (by decide) ⟨195, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block121 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],333,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block120 (.nil))
      22 113 0xa5a0105019c01c2fea2930397b8ccd30196aa8bb10381d5e1f30180c7a0d105629310a70302008921000556011212010632010914010301000b1401050f010002030203060600073c010001000b0a01030302000626010501001801010912010303030303000303050900080101000100
      (by decide) ⟨166, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block122 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block121 (.nil))
      20 146 0x203030305050017670104f9ac8904bec09f0cd9b7d70cc5e9890497a38305018ab511e603021c000801800102c0ed931abfa78b14cdd7a508eab7d902f8e7f305319a0aee030200891d0006060102030603000e28010b0c01000100091c0106100105110107080105010005080103010005050103030000000010e0df890166f210ba0303008903030516001e0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block123 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],231,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block122 (.nil))
      22 103 0x3030200112a0107018801081c010b2601051601083401062c0102030203060002030303060b000d20010afdefad010198f212980a000720010534010303030300072e010795e3de010193ba11fe0303008903030511000901010e1001030302000d0101000100
      (by decide) ⟨115, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block124 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block123 (.nil))
      17 113 0x2036eca56cc00820800061201113001072601060100094a0109bfdce101019d93159d030300890e00143e0105978fd90101a4ab14ce0a000b3e010b0e010303060300070e010c22010303030300051b0108b289c10101ab8713e403030089030305110005070103030200170101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block125 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block124 (.nil))
      18 96 0x1f7f4bd956a9fd18952d1bf8723b59b830be789810568a417f20302008920000c16010a1401122801030100081a010b2a010c2e01062801080e0105140105040103030603000613018203030303050600050701030302001b0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block126 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block125 (.nil))
      15 84 0xd7501820100051a010b20010201000c20010810010504010303060300050a01102f0129ebc6f1428b878d7ea7b6d301f6e095df02b2fcc5a505598d18af03020089030305220005070103030200150101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block127 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨113,1,false⟩],115,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block126 (.cons rankEightThird11component_15Block118 (.nil)))
      20 144 0x30303030386f88723bac88314f889ad33d4b0812591f1ab0501bccc139d1e000a6f010e690101beead9fb158ab8830186b7b4a30194d5e9f531c7a3a70501a18c0d90030200890303060025001206010303060003033b8ba9cf23bb898b4380e5853b90da9913daf3b30501d0b911d10302008924000806010604010303020013010105040103030500000000000800
      (by decide) ⟨57, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block128 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨277,1,false⟩],279,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      9 321 0x303030319988cf7ad01d4d5a0aa8101c4e7c7fd8f01a58c97a3ab01959ebef6b90556a10de126000a01c9015aabc1eb010282e517ea03030c000801b5010bbab3d89b10b5baeba703e8e6c8893b96bee88d2ec9eac4ef0515db06f31e000624010ac9d0aefd04c490949103c39ae4ff01c1b086db40bad7c9050197fe12a21e000620011a8fbeb719add4f308dabfbd08b9f1d118ecb99b0503c7fb1fd11a000649010303018bef94b902e7a6eebd2ecfdc930283bc87bf02edf29d950502e2d11bf3030200893de6db99ab09f6f0cbb761efc7b0b929f8fa82bd0dfdd3abbf0508a7f530aa030200894700060801064d01030302f68ce0b301a0aa84df06f895bb9135b8d6f5068da48da70501c3b414db030200890e82e7ece546b38189b904d6a2cef735c1ec8bb34df7d0e9d1050ad7f236e60302008947000d0101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block129 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block128 (.nil))
      13 91 0x6df9e890164870eef03030089000e000604010538011adcf4a9078791ad08f4a6e30cced1cf0ebbe7850501f2f717ca03020089001f000e2401050e01020306000303020306000103008103030600010400811600150101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block130 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block129 (.nil))
      19 430 0x3e5afe101018a8c10d30a000601e901083701019682c8bf1ccbfbbb01d8ce93d55cead1c91ef8f0c3052af309b1030200891f0005038901050401030100090a010606010203060002030600030305f2b1bf0a9df59b01fbbb950781878909c3ed830559b90df403022500067f015bba90bd37b2d7d11ebe85bf5e89959b4594c38905028cab188c1a000a01a60148bdd0f3d935cac682dd32b7aeeff32c9180ca9f28fde9b7b50516c106fd03022000053501abf0ddef07ebe4e78b018ed09fa50a8bdeebd903aecaa3f305019dcc12bb1e000659010af893d90103d8e51ffe0303008900000303018491ef83739b81ef01b4dde58102b7e3aba502f9a68eb70502efdc1c9a030200896fc089fd892fe4cdb5cd2595adff830ff6ef91ef05a7cfdba50508cf9630ee030200895700062b011ecaf8a79b02898390e71789a0cd891ab8f285cd08e8a681ef0519edc354d003020089230008510102acf085a10180f994c503d9e4db8b2afddc970383e9a2dd0501cacf14f80302008904ad9caae70edf95df8301b9dee3cd4181b485c133dbfd8a8b050b8aaf37b30302008945000a0c0103030200170101000100
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block131 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block130 (.nil))
      12 417 0x30302d9cca9017deb0f910b000601850103030d86839713a5a49344a3f8dd46aeaeb117ba8fbb0502f9c21a9b0302008920000802ca0136be91f0eb20efcb8eb73ecbebb1f937b1d3e6bd12bb9bf7bf051fd607cb1e000625011294c1ebed0589adc78112d9c585cf0881e6ddeb02d5f7c9f90501dddc148b1f000a61010a9daaeb0105999422e503030c00084d01020301c7d1f6a92483a3ed42c5fce37fcbaecf019e8e87c5050485ac1ed81e000625010fc4f2fafb59b9c1dfc752b9cfa6a944b9eab3ed3db9f7facf050c908535931f000a76011ea59a98f101f8ed8ad50a8cb3b2fb1ab3c083c722c786abed0524b08f5c881f00064d01074b018bec9d83038589e7ef02aecedf810181d8cda52b9dc4b705029d8816e30302008952d9c9b9b516c8a8958939ced9c68725c8f98fa348cfaac0a1050fcbbd3ca2030200894400061a01079bd5f7c7016d90ad019fba0303008910000857010934010b3c0101bd979fdf01adddbd9b3f87dff539f4bf8901a3b6fbc30536920a8c0302008903030000030300000029000504010606010303060003030607000c0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block132 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],211,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block131 (.nil))
      12 465 0x30304bba8ff01018ed90fe20303008910000601cf0102033cb583c6c12eb4d6f2e544829ddceb27b4c0c8f73d8287b2fd0503ac8d1ba721000a01a0010602f5012994bad68d0ba8f1e10ddc93c7af28fde8f2cb36ced3c8990523f507f41d0006250105979cf0db09dbb2cfa707c78af6c9039ebbc58d018a93ecaf0501fbb614f61f000a019e0105c1d4cca702aeb6c5a308d4e7948d64e7c1e1078b9890cb056be00dd90302008901a5fd97ca910288ae83ecf537a9dd98db01b2a5b1c8a701efe39be08d0505f2a324a0030246000a650102037fb5b2ff029af2dcdb2abcbbd501c8ead9c9029881e8c30504cad41ffc1f000625015abcbc88fd37aabdfa911e949482ff5fdbbdd0db46c593d9c9050ddffd37af1f000a63011fa3c9ccdb01299ff75ff4030300890f0008660101d092c5f506c5e1eae902e8bebca70297a0cea305a3a68ee10502c3a117dd030200893494aacbd316ada4c4ff4dbde5d4b107b9e1c1d53ecaa2d1870511d6e93ee4030200894600061a0104e4808a91017bdfe501a68f0303008910000601010a0401062e0108320101b7da88e716ffc5a301bfa3ea8d0189dafea16ef6c8ab053f940ad003020089030300000303000000290005040103030603000a0101000100
      (by decide) ⟨105, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block133 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],199,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block132 (.nil))
      16 455 0x30303030193bb82dac701b3b0f994c301b8d9f7c8ed01c3abf4b1c101c8d4f2e5eb05019ff4109e28000848010c88c2c308a2b2af0482ebc1119af6e50cfbaff70544c40ad0030200890203020310cabfffd537c0a39dc932d9948ac7298af5e4c324a3e6d1c10503dfdd1c8f40000e02e7010701e5010802d60136a7fae39138b2a1cdf538ded2dfdb39b7b583a739e3e6958d05289f08921e0006250104fdeeb7f70bc7edbbb30cd497fbfd0eececfd910ff997bddb050299df15c61f000b01dc01fbad910106cd9f25a903030b00084f0102033994d7eb01efeed7f701dc8887f901b4bae7fd01a0d497ff050591b420f5200006250135b4b8f3c127b9aaa7e538b8928feb5ab5e1dff76bb4c9c7fd050fb49e39821f000a790104fb87d6c3239ecbb7af0ec3fb87c10bdfc3e7e51dd5dcf7f7052e9cda62e1030200892300087d0103035ee0ba990389d9f99d02b29ba5b301839dfddf2bdfa9f50502ea9f18b71f0006250128e7be81cf45808a8eeb2bd3ab88e5538cb095b939dfd18fb30513e7dd40d3030200892300062f010ac3b0cbc902d686da8d07e6b192c30597a397af0aa7cdcfe505018ad68e01ab870302008925000601010a040103030200050101000100
      (by decide) ⟨99, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block134 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],193,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block133 (.nil))
      13 508 0x30302d8d9ed0101a4f010be03030e0007039301859de1014bd70ae503030089020320a2d6d3148399ff199b82f123cad4d528e2bdc7050491e61cc728000c01960128b3c9010ee804e30303008933b2bea3f7268b98f0b31190ea8bfd1fb7c696d10abd97b29b052cb908a22a000860010880c5dd0102b79315f1030300890e00075001e8f394e511a2a78b990db79096f705e0e2aeb301f5cbba91050185ac0ea90302008912ef8585c301effac7baaf01bad18cf4c14ffe97e8e51ad4dda2f70507a5ba25f343000e7a01019e8c8bed0294d4c8c134d9aecf01bddaeaeb02829bc8f90505d68221b61e000625013ea3b5efc75cf683adc33bb2bbe3ed6c9faa8cc14adbe2c2eb0511828839f2030200892300062b0119f7afc2d50b8ecb9cc922b380ebc703da9989c31afeced8c10533869864a403020089230008018c0102030685b4fdef069490e98b0281e6ffa5069bbeded9028994f4f30503908618e821000625014784c6a2e93899c3cced53e399c6e330e482a1ef4cadd89be50515f0af41d30302210006380114ffeda9a913a59ffded17818da7e306b78ad4cf0a92f7fec50501bea8118e030200890ab7829dc301019992ca01add8030300890035000743010c290102db8ad702a29eb303bdeabd0285e8a103a1b4ab0560c00c9f030200891d000a04010001000504010303060300060101000100
      (by decide) ⟨96, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block135 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨163,1,false⟩],165,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 498 0x30303037ea296d69b1ea5fadbe761d4fff28941d6a19ecd018585a6b4ef0501a0a411f824000a0188010df5e4a70dcaf3e30ac8bdcd04c3d1a101c19b8b0549ee0bdf03020089020309d9bccd010485881f8903032b000c01a50103031c91bffbdd05a2c4c2f1199c8ade9f11ccb6f5fb25c5fd91a90529a7091f000901cc0102ff93d98b078a99a1970a81f687d902ae88b5dd05a5e59c9f0502afd617e71f000c01a50101c4cedd9702f5f1e5d30b898fe9dd0bc49bc1f103ec8995fb050185bf0fcb0302008967d4cde4a101edd3bfd3c57cdcf4f08b01a9b1f0959738bba5b1dd0507a6be299f44001001800156feceef01b2c7f48b01c1e9baa501e0acc6d901efce8cf30505f7b524af1e000827010486e1c0cd12a5e0a4a101acf5eaef53af9eb48b42b6b3fad90511e6a03f1e00055a01082d010fe38df5e706e1aac4e31f81cafccd02a0b8eca11ac0d9a48b0535b2e06d8f0302008923000a019201020303c48186c50382df85f902f7eedb9702e28e85d302d79ddaf10503a2ba1b8021000827014cf5e386a3148ba0ecef19d1f6ace124dfa1acc52aa5f6ecb70516f19747b703022100083a0109dfeba1830789fecdef039ff98b810ff2a2c3a50c889d80b70501d2b212cf0302008903e8f9d8a10101a9a6b101bd80030300893400060101080601060401030300000400
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block136 : (⟨[⟨3,7,true⟩,⟨7,4,false⟩,⟨11,1,true⟩,⟨37,1,true⟩,⟨103,1,false⟩,⟨157,1,false⟩],247,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      33 136 0x30100072d01020318c7020000020318c604020d00062a0113d10401000003030000020310bd0e00051e010504010201000601010300000300091001f70100061001074c010307c304010000020306ff03f4008203031100390101000284fcc1ec9f01e3e3feeefb028baaf6c1b54bf6d4faa973bdcccce3050784d02a8303020089000000002b00
      (by decide) ⟨123, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block137 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨157,1,false⟩],159,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block136 (.nil))
      17 428 0x3030303309fdea3a5019eadd3b3d97b95a4b6b734e4c6bbf311cc97bed105019de812a30302008928000a01810113e4b7ef0ed69f8b1586a3a521e6abd92896aff30503ff951fd41a001001d5011ad6c598a30bb7aff88f1893cae4a103e7e5a88510c48094970529f109951e0008270102f5ff96f50cb5fbf6e909d4d295a70491fed2a301b0d4f0e10502a59918a11f001002a301020342c7acd13ec6ddb51697e49b01b3d2f9e7018ba480cd0505dfd425871e0008270160bed695f36bcaecd09f46e69bf0d17190f7edb54caca78de70511d7e64098030200892300082d010c98ec99d915e492b8dd10f8c79df307a1b0e89f02b5e5cdb50536baf56f970302008923000a01a501030303a0a3f8fb02ecaf9cc7018ae1a8a902d2b4eead70e6fa8f05039fe61bc120000827010bc4a4b4fd38ba91b7913ff8b8f7bf4ef587f89b56b3afb8c9051791b848e41f000a4e010a97b2f1bd09f9ebced103b2bbd0bf09eb87fd9b03a3d7ff890501ced612fc030200890ae6bc818b08a7a3d6970c97ab9dd90787d7c0dd0af7df889f0501a6a7ef01c0ca030200894800060101080601060401030300000400
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block138 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩,⟨151,1,false⟩],153,2⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      17 463 0x303030379b4ade8f71dfac588b328bc8fa2fd3dbfa3d8914880edf2db050197e112d10302008927000a01bd010a97b0910103eff420a403030c000c01a30103031cd1d4f1e11f9392b58509c5f1d0cb0ab18691d720e9bbb79d0528b309ac20000827010b89e9a4a70a8faaefa30c86ade88d03afe3cfe105a6e6c8cb0502a18c18de1f000c019f0144e7ada304b6adc18f09fbcff9e106af90cb850bf4b383d7057fd510990302008901d681ede8f55bdc9ce3e901a1c1aa9ca71ec9b4a1a364aec1d9e10506fdd72aec4200107c012bcfe4db5495b4a70ec5a1c968b89c8d22e889af0505d8a825e51a000827014da5f0fe9131d7d4d0f540b3a4e8db5deac598a76cc695b08d051188fa41ba030200892300082d010af1d1aab31adef1b6df1db18c8e9122d5c1bcf525a7dc94a70535aaef71af0302008923000a019001020302ce969de935e293ad0490e9eba301e2d1f78f4bc5fd85050391a81c861f0008270120f1b7fd9f34dd909bdb0afb92d4b511c9dadec941faa0b0830515f99e4a9c03022100083a011081cc8bff0496addddb05ab99aed507d4f0d0c908e9dca1c30501d38d13ac0302008904fcf7a0f50101a9efdc01c4af030300893400060101080601060401030300000400
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block139 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],133,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block138 (.cons rankEightThird11component_15Block137 (.cons rankEightThird11component_15Block135 (.cons rankEightThird11component_15Block134 (.nil)))))
      22 68 0x1e640102bf86d3010186a50eb9030300890000100014220101f09dcb01018b8f0df9030300890e000a040100000200180a01060601030306000303060700260101000100
      (by decide) ⟨66, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block140 : (⟨[⟨3,5,false⟩,⟨7,2,true⟩,⟨11,4,true⟩,⟨37,1,true⟩,⟨103,1,true⟩],399,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      47 382 0x30301b1b6c8bf9106e3d098b19502eefdceba8b02a19addbb8705c88ab6b38d0544cf0efe25000601820106c2f0a1b1c502e5e6fc82f9078ffee7deb777a2a9abd305a1ba9587910540e70ee222000801ad0102030203030304dc93afa2d106d0b6f1b6f506f99291e4fb07cac8d2c18707f3a3f2ef8d0537e80e962900067c0104b5a8858f8706c7c0eae78301bcb881daad07d0cd9dd38102c5c4b4c6ab0536b10e8b23000801cc010193a2c5b7af05b39ea1eccb318bc1e7e507c39c90879902c189b082b30531960dde22000601a20107a093b8c2b3038de3e1aedf05ace68d9ef10184cbf5e4f503a3cea1d587052eec0dc803020089020303030303089ab6c48f9b04eae681d58705e7c9d6bca907e191808aed08ddf4d4f28f0529c70da0500005260180a389cacd23a6fca58102aae18398ef06b9d59180cb08c18f97f4b90527de0d83030200890796fbd1b7a32995c389cf08e99da5b3a106c4d0cba48505b2aa9e9cb70526cc0cfa03020089030303034f005b0101000100
      (by decide) ⟨199, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block141 : (⟨[⟨3,6,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,true⟩,⟨103,1,true⟩],771,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      37 97 0x303020309e807e708000a2e010303020006520102010005100108ed07ce04000a3c010203020308a707bd0800082a01020307fc07b306000b0e01ee07af0300060e010203020307ba07a300820303000003030303030003031600450101000100
      (by decide) ⟨385, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block142 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,true⟩],663,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block141 (.nil))
      32 96 0x2030ca808b90600061801095a01061201a108ab03000c120102030c8a089d060006140108300102030baf088c0600081401081e010aea07ff0400060c0102030ad807fb0082030300000303030303000213001b1c0103030200230101000100
      (by decide) ⟨331, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block143 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],579,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block142 (.nil))
      29 86 0x203020304000a4a010bf208f204000c10010bfc08ed04000912010632018f08e703000a100102030c8808dc06000a2201060a0103030203000501010300020302030ca708c300820303000003031200350101000100
      (by decide) ⟨289, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block144 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],489,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block143 (.nil))
      27 79 0xa66010a9609e7040018420102030aea09ca06000f12019609b603000c120102030ba509af00820800062a010620010808010601010300020302030bdb098f00820303000003031200310101000100
      (by decide) ⟨244, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block145 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],401,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block144 (.nil))
      30 51 0x60c01185c01121c01062c010203020303050011120102030200101a01070101080f0182010006060103030200350101000100
      (by decide) ⟨200, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block146 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],347,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block145 (.nil))
      23 50 0xf1001083a01051801030100151801020302030605001026010d0a010501010a110182010006060103030200290101000100
      (by decide) ⟨173, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block147 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],315,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block146 (.cons rankEightThird11component_15Block140 (.nil)))
      29 230 0x30302000c5e010601000e3701f19bdfab028bf9cdb7089888d6a959a8c4bd06e5b7cdaf0569b510d40302008920000a01d0010604010601c70104d1d0c50164c710c1030300890d000508010601a5010501a6015df7b4d7e705eee0c5bce31fa7e6f2cd01faa09794a102e7dcafa58b0555f30fe90302008902030482a79f8fab02d6d8f6a6d701abb7dfdab905acee91a2dd0481ccfad6bf0551810fc8030200890303030304818ee5abed04dc8ee99bb101ab84f78ecf01c9afcddebb0598e496bb890549ee0f9b030200897900130101111a010303030003030303030900100101000100
      (by decide) ⟨157, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block148 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],273,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block147 (.nil))
      16 306 0x86b010297c4c8cd05d2b9ced1069ca2baa707aff491d307f9dcfda905018aa3129b1f00116b010961010ac1edd4d907d68fbbed0af2b0a8c306a0a0afb709bcc19c8d053ad90bee1e000701ba010701f6010630010e81e78e9b0fd08afba704d5f7da8910b79cf1ed05bd89d0cf05018de812821f001201bd012db2bbf92ad2c9ed2a97f6eb0ec2cffb29a2d0e70e87fcf928e7fde50dcda9f70835fe0bb025000821010a85cab115a395f503acc3bb1af1fbd708fba99d0530c50aee0302008902030600030323000863010682cab1d902ca9ff0dd06c3f3a5eb6e8ad09f04e7de85ad052f800adc1d0006360106000000020346dc298e00820c00062f0110dac587d909e8eeaa8511fd8fe2830fd79dc2e7059d89ebcd0576c11190030200890303030003030303032b001a0101000100
      (by decide) ⟨136, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block149 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block148 (.nil))
      21 266 0x53201820bccb083ad0ae886df8908b4be918703cdacf5830199e4a78105018480148320000d01ed010d3801060100052e0107de8a87c10295cfa8cd07f6cffedb03b2ebb6a70190f9928d0543ef0df91e000771010901c50103030200053901052f0138b0aed93a9bfafd3ac39d832788d9833b91e18f27affb893bb9839527d79d8f08418a0da40302008900000303062e00096c010994b7a18102ccf292dd0386e7e0ab03fad2fbc704b4c8c99505418a0cfc1e00063e0106010005440102030203060002030303060b0009460101d79d88c707d0da888347df82ed02c5c8d8810bccadb2ab05018bc312b403020089030303000303032900071701101201030302000f0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block150 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],183,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block149 (.nil))
      17 256 0x30304001002a90101c1b8b290d952f3ccabdd01d29281b2e31bd199b99f019aefcec0a5056b8a15e821001873011cb1ece92195d08d09bba4a302ade69b23c7c1df0fb3f4f90bed95f51cba83d708438310f603020089000003032d00063c01060100077f0136c2bc9ccf01d8b7dcb5ab12969489c54892c9bcb902c4b0c79b930571b515be2000153b01063301c0e0a5c0b37c8dae86ff03d3f7d5f5d101c8c5c9b2b542ecc390e70579f914ee2000064601030100060e01094001060101030003030605000633018204ed929aa1038ec991fd0483f3ede305eec9a5af06e3f481950545c60ed803020089030306260005070103030200190101000100
      (by decide) ⟨91, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block151 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],151,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block150 (.nil))
      16 61 0x1814010c18010b5901820100053e010d2401071a01082c0109100106060100000000030306000810010601010301000504010303060300180101000100
      (by decide) ⟨75, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block152 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨103,1,false⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block139 (.nil))
      18 343 0x602d6011781dfed28ae84c12ba08acf318496eb33f69cf905038bc423991a000c01ef0108b68ef7c908f4a28a8d02e7afd2c31bd98cc3af15cc9a8be5051fe10a991e0008270104bdf284ff07fa8da6db01bfa681d509d89af7c9039db3d2c30501e3e01afd030200892300082e0134bf8efd01f8c5f49104a0f984ff08f1dfa6db0b9a92b7c90505bff52edc1e0010450141ef81d5010e98aa47af03030c000a5a0118c0c6e8eb0ac09eacf70895c2a2f903c08a8efd0195ae84ff052c85b87bcf1f000a2f01066e0103b5a4acf70286ddfcb303f1a4cefd03b78d94910192af86db0512e29950f71f00082d01054101a8c6dac1058cdf8ee509d88490eb05feeba8f70aca90aafd050193b68401d68f03020089240006010116360103033afdab8719a3b78329b1a4cd08b6bd8118c4aacb05018dbb12b50302008920000e0601000003030005000504010303060300060101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block153 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨103,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block152 (.cons rankEightThird11component_15Block151 (.nil)))
      20 94 0x303030304000c0187010743010b2d011df99ddf05f2f9db2aad8db51293aaa90686b8e3057ece15ad030200891d000a0601121c010b0801081001081c010e2201820100050e010704010600030303050005050103030200210101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block154 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],229,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      25 174 0x30334f2dfa516d5dfd92ea0fe9f07c79ff31f92beb905018d8510821c00084f01074b01070e01010100810400065401030100080c01070401020100053e0127cdf9af4b818ecb0d99fde55cdad9991ef3c8b305649f0edd1900063e0103030200053c01d6e99d0160d70ec80303008903030000000003030600030325edc1b33dd5d2cf2ffbc0a114c79bc506ed8997055ae00eb4030200893500060e01020306000103008108002d0101000100
      (by decide) ⟨114, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block155 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block154 (.nil))
      21 246 0x2d8f858101ffd184b101c6e9d8df559b81bb1cb3d5e90562a10bc31b0008240101f3fbe7db148690eb51a9a2c901cbefc685028992d7e30558bf0b8f03020089200012060106520109faf5c12dd4c0c51bbbc4e33fc1a6872da8aaa50501c5f611ba1a0012700101b3daa98716a1dfd53bf3b8ad018796e9dd01ace8c2b5053db109e203020089200005520103279be0fb0101b39c119803030d00122e012f81eeab4cd898e72a87a2e933f9b0fd11a8baff05019ff710d8030200891e000c0401000003030303060003dec897bb2cdebecaff33c992a8f5419eb9e4e148898dc2d705289608bd030200890303062d00260101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block156 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨101,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block155 (.nil))
      20 193 0x3030d88c5ff20f4bbdb249be4d52aeab6c92e91dfc30501aae115c21c000a74010e6e0111f7b1d107d7deb577a0cfdf02c7f4e77290e6910501c9d30ed8030200891e00180a0106060103030600030310bc8b8727bec88318b495cd32ffe6c123f5b48b0501d0c313dd200018320110ebfded31add88905ced4cf248efa8b33af8ce90501d39413ac1a00103201082e010bf2bbdb1fabccb703fbbec90ab999bd2ca7829f0501cf8412fe030200891e00080601060401030302001b0101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block157 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],547,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 53 0xb3001061c01073201020302000c200102030200081c01141a0102030303050500110a010303000003030303030900340101000100
      (by decide) ⟨273, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block158 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],443,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block157 (.nil))
      30 57 0x2030303000d0e01020302000c4201030302001010010612010c1401020303030500030308000a0a0103030303030003030800390101000100
      (by decide) ⟨221, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block159 : (⟨[⟨3,5,false⟩,⟨7,3,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],359,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block158 (.nil))
      27 63 0x20303030011120102030603000a1c010b0801020100051401000100111201050002000c0e010601010300030300050a010303030302030600330101000100
      (by decide) ⟨179, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block160 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],285,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block159 (.nil))
      22 172 0x14ddd2b7188691cb18ccf1b919dab1951aa191830537870bbe030200891d000606010203060300072801094a01052d0103bf919d010190e512f70a00092e01053401030100095901409b28b000820600072001e687c9010180e512b503030b00052f010b4f010000000006a0e5b504f7d48c07ac80ce0c94d9d20ec98694057aed129f030200892100050801080e0105060106000203040010160103030303030003030509001e0101000100
      (by decide) ⟨142, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block161 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],241,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block160 (.nil))
      21 124 0x618010303060300092c010601000f5e0102030203060002030303060b00060801090e01103c010491a9be05bdaea80a83d0b40693b0dd0ad9d2e905019cd81490030200891e000a0e01060a0105010007380103010005350107879bdf0101a39d13f503030089030305110019010106080103030200050101000100
      (by decide) ⟨120, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block162 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],195,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block161 (.nil))
      19 152 0x30303030300030308000632010601000769011a8fab8101d5f19bc57ef8d3d302b3e293e701dce9cbf5057d8f17df030200892000100181017a91c4cd02c0f4ae8528db96ef01e8a6b0db02c88bfdd1050188b9178803021f000c3601080c0106320110360106e1ac99010195dd1691030300890e000c1a01030303030605000613018203030303050600050701030302001d0101000100
      (by decide) ⟨97, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block163 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block162 (.nil))
      20 93 0x203000e1201172601030100061a01172a01062401070e010610010504010303060300050a0110300102ae95ea871f9999bf01d7b4e5a701efe3b7894ff6bd83057490188e030200890303052300050701030302001f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block164 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨101,1,false⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block156 (.cons rankEightThird11component_15Block163 (.nil)))
      21 122 0xb0c010501840110520129b5ccc15a8aefbd3880928972b5c0fb50aae3c70502a4ad118403020089030306002200073801056c010b0801081001091c010a1e0104eb049500820303050900050401030306000203000003030a000820010301000518010701010f180103030303050003030509000e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block165 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],99,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block153 (.cons rankEightThird11component_15Block127 (.cons rankEightThird11component_15Block116 (.cons rankEightThird11component_15Block25 (.cons rankEightThird11component_15Block24 (.cons rankEightThird11component_15Block164 (.nil)))))))
      22 142 0x3031e8f95f7238cb8b323f6d3bd25cb89d126b5a4db0550c617f20302008921000a06010a5c01081e0100000200074801028bf7f101ae801dc5030300890d00070c010546010604010500030317ade9af4ee2a0cb07e4cde51aa0e09923bee9b30501b6c010cb03020089220008060108040100000200180a01060601030306000303060700240101000100
      (by decide) ⟨49, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block166 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],271,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      22 176 0x3030bbdadeb0101818d10db0c000819010615010303248bd291017cc110c403030d00092b010733013eabed8b32a39eb714e3f9d92c9ef78d0edfd2af0574f010ad19000b33010504010203060300052b01030325ecabf144a7e4b50ccee3fb53c5c0d71becc09d0561d60fc61b00062901030300000000030306003887cfbb1883a28712d7efe908818bad02d5d98f0556f10f8f030200892700050801010100060801010300810400290101000100
      (by decide) ⟨135, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block167 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],197,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block166 (.nil))
      25 237 0x29eb8849902a586b1b501c2e8b2c102a8adc88301c68fc98f054f870b8b1e000a018a0109f3bf8f14ead4eb16d3ede51aa69fd91c8fb8d30501d6c513c01a00063001102e011b98d7d314b993af328c9dd12fecb1c50ff9bb970501cdfc12f81a00185a011894cba4cb3cd586d09b56a88dd491149cacf0892defb3f3ff0533df09cf1e000a5a0105ccee8d28c79581188ff5b73a84a8bb29cd88f10501b5d11297030200891e000c0401000100072c017aeef3fdff0fbe94d2a328faa6d4d55bf2cad9b975aedcdbeb052cad099103020089032300050a0108080103010007040102030603002e0101000100
      (by decide) ⟨98, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block168 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],153,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block167 (.nil))
      20 248 0x3030203078104e4008255b889f2bf24cef1fa9b7c85a9c0950c9aa5fe8963d0ddc4830538880cd62800082a0133d8c4d79502adf6f5ed910193e5b7cfcf01e79a9daca34d88df8ee10501babf15fa22000634010606010e01b6010d949be327d2f0ff14a0ebd11d8b888509d982d70501c1d615c61a000a018a010c01840101a1f9d88726e4c8d901c4f1a4f154b0c6d51c9097c7057ec60d8a1b000823012cbe8add01d898e5b501a893a49b4888a1e71882e0cd0571fc0ccf030200891f0012060103030600030304fe81a12aaee6dd14b7dae320f2d1f70afbc5fd0501d28d13e703020089000026000a0401030302001f0101000100
      (by decide) ⟨76, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block169 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],243,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      32 265 0x303020008028f010203030309e0bcc9078085fd09eabaf30783b08b0fbfa4df09ede58112a9d9d50cd899f7086ea5178c29000824010289d3abf371ecee9f01d8ab9be725f9cfb5018cb7fcfd0570d116eb1c000e630104db99d107f4abbd0fa7ff830bb8cda309c0f4b312eca0e910f4c7f905d1c2d30872f316cc25000630010203020300097f01029fdc889f02f2dede830380c9eca9039ca088f503aa8b979b057bb415be1e00082c010851010ad1d4b545fba3a5019c93efb302c8c587cf039eddd3dd057faa14f2030200892000062e01058197af05d3afc905e188f805fcbbd6068a9585057fb114da03020089000000002100060101030100380101000303000000000700
      (by decide) ⟨121, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block170 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],173,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block169 (.nil))
      25 48 0xd4001121e01071201114e01820100221e010504010d1401060101030003030000000003030303060d002c0101000100
      (by decide) ⟨86, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block171 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨89,2,true⟩],127,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block168 (.nil))
      17 107 0x1de8cb97128b97d322db9bdd1ee6dff10aa29ffb0578f718b5030200891d0012640103e7d9d127b0da9959acc1af39959abd6b9181d3050283d910d6030200891e00180a0106060103030600030313a3dfc30101b2e416b203030089140010060103030200130101000100
      (by decide) ⟨63, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block172 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨89,2,true⟩],105,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block171 (.cons rankEightThird11component_15Block170 (.nil)))
      24 99 0x60a010606010a28013f95cfb5299183f735eed49d4fa9f4e95c87c58f0502c0f513a9030200891e00061a01060100072e0159f43ab6008206000f120108320182030306040005200103010011080106060100000000030303030609002e0101000100
      (by decide) ⟨52, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block173 : (⟨[⟨3,5,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨83,2,true⟩],279,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      29 147 0x636013fb5f6b306d6c0ff2d8881c13288f4b510d8a6e7050186b111c51a00083501063101020100063301052b01030332f68ba92cbfa8bd45efd6f329a3f78742d4a5bd0570a710d60302008900002100082b010600020306003689aed947fdcbfd2ebfb09b50f7dacf37b9beed055fa510890302008903030000000029000701010302030203010000810900370101000100
      (by decide) ⟨139, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block174 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨83,2,true⟩],213,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block173 (.nil))
      26 256 0x65c0159d5dfafe3099e98f2e762819ab3e94799adca9539e5b795ab053bbf0aa81e000a5c0128d9bccd0991ed890dc8beef16b5e2bb1aecb4a10501cbcd13bf030200891e000601dc0109019201072c0163f7a4c5934b97b6bdc74787b9bca53ee7bfb9e13ad7c2b8bf0532ff09e603020089032300092c0160aceaa2b129a5bfea9549def798ff0de1eace872e9ba1fcf1050eb905b10302008922000710010506010203060002030600030303e2f6ff0bb7e99b2f8aa4d531d1a08910c5e083050194b911f62400082a01082601458aad9513c980b12eb8e5ff1df8acb338e8928105018f9411dd030200890000030322001a180103030200170101000100
      (by decide) ⟨106, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block175 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨83,2,true⟩],165,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block174 (.nil))
      21 210 0x3dccf5d90185828ef50190f5d38f01a8dcdbc301b4d09fdd050191c00e831e000824017f9ed8c336c481af01afefa2e51296d5e5018bc1f79b050183850dc40302008920001206010655010b8ef1c112e2d5f503daa5eb16ccc88f07c498850501c587159e1a0016550112a3c5ad2cf1f28b01b382f69301bbf2afdd3ed0e59f055af30bf1030200890303060003032e99c6c713e6b0c3209fc68d06cce5c11385fb8b0501c7a314f5030241000822010e1c010faa87bf0101c8e714a703030089000010000a0401030302001f0101000100
      (by decide) ⟨82, rfl⟩ (by decide +kernel)
end

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
mutual
  private theorem rankEightThird11component_15Block176 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,true⟩,⟨37,1,false⟩,⟨83,2,true⟩],129,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block175 (.nil))
      21 196 0x50978c9d53d2f6eb67b298ab1bf0fcf92fd09eb90502aacd11f0030200891e001e0a010604010600030326a6b39710b583d326afe79d05bcabf11bb78fbb050193f118811e001a340117d1d5a504b6d0e115988acf0ee4b3e31fc5edd10501a09c17c6030200891e00145d01030313bdcaf908acd6fd228fd0f302e49cff1cc796f50537db0dab03020089029eaca3aebb02c4f7ffa3c702cbafa3f78902d89ded9e8d02ded591f1cf0501a793178e030200890000490010060103030200190101000100
      (by decide) ⟨64, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block177 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨83,2,true⟩],235,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.nil)
      35 122 0x2031aef1aae0082030300000c00060a010600030304000a3d0103030200060401072b01050184010203020300073e010584948f0bebefa3119684c50356ae17851100061f0106210102030c9f88810cd78d93049d84b1035fc0169a03030089000019000601010301002f01010a0c0103030200090101000100
      (by decide) ⟨117, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block178 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,2,false⟩,⟨37,1,false⟩,⟨83,2,true⟩],159,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block177 (.nil))
      26 53 0x72c010c1401081e01071801060101030100131601081a010b1e01090c010915018203030000000003030303060c00300101000100
      (by decide) ⟨79, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block179 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩,⟨83,2,true⟩],103,3⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block176 (.cons rankEightThird11component_15Block178 (.nil)))
      18 98 0x11018e01070a010606010a280149a6b4971396bbd151c68e9122f9bcf50bd394a70502bde614dc030200890303060003030625000a1f018203030303030600090801182e0109a5d893010192bd1a97030300890e000c060103030200150101000100
      (by decide) ⟨51, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block180 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],85,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block165 (.cons rankEightThird11component_15Block172 (.nil)))
      17 175 0x7929cb7f70ff2b093a702b0dee7fd0ba4d484a10fdeced2b30507ef02be01d60302008906acf7a7010582bf16c2030330000c280147b2bba3358b949b17e693e12bf7c0d70ed2c09d0502ceb015cf030200890303060003030625000501010c0601061201070101094c01030305030007380102e3928eb902deafabb476b0da9374e58ebc02db98948605179b04ef02ef03020089002300070a010604010301000504010303050300080101000100
      (by decide) ⟨42, rfl⟩ (by decide +kernel)

  private theorem rankEightThird11component_15Block181 : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
    checkRankNineCofactorBlock_closes (B := 10 ^ 21) (.cons rankEightThird11component_15Block180 (.cons rankEightThird11component_15Block179 (.nil)))
      17 155 0x51ae98e9029bc7eae102bda1b8b502ea98f5a50380d4d3dd038bf2c2f903a2aea1b103adcc90cd080be602fe01eb030200890e819f9e07aaadf80efeba990ba9a39d040791da1aa8030300894c00070e010538010301000b34010191e4a6f50f8294dfd50df8a6a3bf0be4c9ab930adadaeefd052f8d0db10302008900000303000000290005040103030603001001010504010303050000000600
      (by decide) ⟨41, rfl⟩ (by decide +kernel)
end

theorem rankEightThird11component_15_closed : (⟨[⟨3,4,false⟩,⟨7,2,false⟩,⟨11,1,false⟩,⟨37,1,false⟩],83,4⟩ : Box).ClosedBelow (10 ^ 21) :=
  rankEightThird11component_15Block181

end OddWeirdSubproblems

open OddWeirdSubproblems
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
  exact ⟨box_closedBelow_iff_raw.mp rankEightThird11component_16_closed,
    box_closedBelow_iff_raw.mp rankEightThird11component_15_closed⟩
