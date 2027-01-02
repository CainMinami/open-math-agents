import OMAStatements.S_oeis_a252815_c2
import Mathlib

-- The former edition's proof of its theorem (from the site, by @semyonfox), copied with
-- credit; only its namespace and the name of its final theorem are adapted.

namespace OMA.S_oeis_a252815_c2

open Finset Matrix PowerSeries
open scoped PowerSeries

lemma Tr7 : transition ^ 7 = (7 : ℤ) • transition ^ 6 - (21 : ℤ) • transition ^ 5
    + (35 : ℤ) • transition ^ 4 - (35 : ℤ) • transition ^ 3 + (21 : ℤ) • transition ^ 2
    - (7 : ℤ) • transition ^ 1 + 1 := by
  decide +kernel

lemma a_rec (m : ℕ) :
    a (m + 8) = 7 * a (m + 7) - 21 * a (m + 6) + 35 * a (m + 5) - 35 * a (m + 4)
      + 21 * a (m + 3) - 7 * a (m + 2) + a (m + 1) := by
  have := congrArg (fun M => ∑ i : Fin 4, ∑ row, (transition ^ m * M) (firstRow i) row) Tr7
  simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, ← pow_add, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_eq_mul] at this
  simpa only [a, Finset.mul_sum] using this

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (((1-X)^7 : ℤ⟦X⟧) * mk a) =
      PowerSeries.coeff n (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) := by
  have e : ((1-X)^7 : ℤ⟦X⟧) = C 1 - C 7 * X^1 + C 21 * X^2 - C 35 * X^3 + C 35 * X^4 - C 21 * X^5
      + C 7 * X^6 - X^7 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) =
      C 4 * X^1 - C 11 * X^2 + C 28 * X^3 - C 37 * X^4 + C 27 * X^5 - C 11 * X^6 + C 2 * X^7 := by
    simp only [map_ofNat]; ring
  rw [e, e2]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, mul_one,
    one_mul, map_one]
  by_cases hn : n < 8
  · interval_cases n <;> simp <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have := OMA.S_oeis_a252815_c2.a_rec m
    simp [Nat.add_sub_cancel]
    linarith

end OMA.S_oeis_a252815_c2

open OMA.S_oeis_a252815_c2 PowerSeries in
open scoped PowerSeries in
theorem OMA.S_oeis_a252815_c2.parent_thm :
    (((1-X)^7 : ℤ⟦X⟧) * mk a = X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6)) ∧
    (∀ n : ℕ, 7 < n →
      a n = 7*a (n-1)-21*a (n-2)+35*a (n-3)-35*a (n-4)+21*a (n-5)-7*a (n-6)+a (n-7)) := by
  refine ⟨PowerSeries.ext OMA.S_oeis_a252815_c2.coeff_eq, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simpa using OMA.S_oeis_a252815_c2.a_rec m

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's matrix
powers. Replacing the entry x(i, j) by i + j - x(i, j) gives rows among the eight listed rows, the
first of them among the first four, and consecutive rows related by `follows`; conversely such
rows give an admissible array. The entries of the powers of `transition` count the chains of
rows. -/

namespace OMA.P252815

open OMA.S_oeis_a252815_c2 Finset Matrix

/-- The heights of a row state, column by column. -/
def ht (r : Row) (j : Fin 3) : ℕ := (![firstHeight r, secondHeight r, thirdHeight r] : Fin 3 → ℕ) j

theorem ht_row : ∀ r : Row, ht r 0 ≤ ht r 1 ∧ ht r 1 ≤ ht r 0 + 1 ∧ ht r 1 ≤ ht r 2 ∧
    ht r 2 ≤ ht r 1 + 1 ∧ ht r 2 ≤ 2 := by decide

theorem ht_inj : ∀ r r' : Row, ht r 0 = ht r' 0 → ht r 1 = ht r' 1 → ht r 2 = ht r' 2 → r = r' := by
  decide

theorem ht_surj' : ∀ a b c : Fin 3, (a : ℕ) ≤ b → (b : ℕ) ≤ a + 1 → (b : ℕ) ≤ c → (c : ℕ) ≤ b + 1 →
    ∃ r ∈ (univ : Finset Row), ht r 0 = a ∧ ht r 1 = b ∧ ht r 2 = c := by decide

theorem ht_surj (a b c : ℕ) (ha : a < 3) (hb : b < 3) (hc : c < 3) (h1 : a ≤ b) (h2 : b ≤ a + 1)
    (h3 : b ≤ c) (h4 : c ≤ b + 1) : ∃ r : Row, ht r 0 = a ∧ ht r 1 = b ∧ ht r 2 = c :=
  let ⟨r, _, hr⟩ := ht_surj' ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h1 h2 h3 h4
  ⟨r, hr⟩

theorem ht_le2 : ∀ (r : Row) (j : Fin 3), ht r j ≤ 2 := by decide

theorem first_iff : ∀ r : Row, ht r 0 = 0 ↔ (r : ℕ) < 4 := by decide

theorem ht_first : ∀ r : Row, (r : ℕ) < 4 → ∀ j : Fin 3, ht r j ≤ j := by decide

theorem follows_iff (r s : Row) : follows r s ↔ ∀ j : Fin 3, ht r j ≤ ht s j ∧ ht s j ≤ ht r j + 1 := by
  unfold follows
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩ j
    fin_cases j
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
    · exact ⟨h5, h6⟩
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2⟩

open scoped Classical

/-- A chain of row states, each following the one above. -/
def Chain {m : ℕ} (R : Fin m → Row) : Prop := ∀ i i' : Fin m, (i' : ℕ) = i + 1 → follows (R i) (R i')

theorem chain_cons {m : ℕ} (r : Row) (B : Fin (m + 1) → Row) :
    Chain (Fin.cons r B : Fin (m + 2) → Row) ↔ follows r (B 0) ∧ Chain B := by
  constructor
  · intro H
    refine ⟨?_, fun i i' hi => ?_⟩
    · have := H 0 1 rfl
      exact this
    · simpa using H i.succ i'.succ (by simp [hi])
  · rintro ⟨h0, hB⟩ i i' hi
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k =>
        have hk : k = 0 := Fin.ext (by simpa using hi)
        subst hk
        simpa using h0
    | succ k =>
      induction i' using Fin.cases with
      | zero => simp at hi
      | succ k' => simpa using hB k k' (by simpa using hi)

/-- Chains of m + 1 rows starting at `r`. -/
noncomputable def P (m : ℕ) (r : Row) : ℕ :=
  (univ.filter fun R : Fin (m + 1) → Row => R 0 = r ∧ Chain R).card

theorem P_zero (r : Row) : P 0 r = 1 := by
  unfold P
  rw [Finset.card_eq_one]
  refine ⟨fun _ => r, ?_⟩
  ext R
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext i
    rw [Fin.fin_one_eq_zero i, h]
  · rintro rfl
    exact ⟨rfl, fun i i' hi => by have := i'.isLt; omega⟩

theorem P_succ (m : ℕ) (r : Row) : P (m + 1) r = ∑ s ∈ univ.filter (follows r), P m s := by
  have h1 : (univ.filter fun R : Fin (m + 2) → Row => R 0 = r ∧ Chain R) =
      (univ.filter fun B : Fin (m + 1) → Row => follows r (B 0) ∧ Chain B).map
        ⟨fun B => Fin.cons r B, fun A B h => by simpa using congrArg Fin.tail h⟩ := by
    ext R
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨rfl, hR⟩
      refine ⟨Fin.tail R, ?_, Fin.cons_self_tail R⟩
      rw [← chain_cons, Fin.cons_self_tail]
      exact hR
    · rintro ⟨B, hB, rfl⟩
      exact ⟨rfl, (chain_cons r B).mpr hB⟩
  unfold P
  rw [h1, card_map, Finset.card_eq_sum_card_fiberwise (t := univ.filter (follows r))
    (f := fun B : Fin (m + 1) → Row => B 0) (by
      intro B hB
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hB ⊢
      exact hB.1)]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  congr 1
  ext B
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, hB⟩, h⟩; exact ⟨h, hB⟩
  · rintro ⟨h, hB⟩; exact ⟨⟨h ▸ hs, hB⟩, h⟩

theorem pow_sum (m : ℕ) : ∀ r : Row, ∑ s : Row, (transition ^ m) r s = (P m r : ℤ) := by
  induction m with
  | zero =>
    intro r
    rw [P_zero, pow_zero]
    simp [Matrix.one_apply]
  | succ m ih =>
    intro r
    rw [P_succ, pow_succ', Nat.cast_sum]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]
    rw [Finset.sum_filter]
    refine sum_congr rfl fun s _ => ?_
    unfold transition
    split_ifs <;> simp

/-- Admissible arrays correspond to chains of rows starting among the first four. -/
def ValidR {m : ℕ} (R : Fin (m + 1) → Row) : Prop := (R 0 : ℕ) < 4 ∧ Chain R

theorem a_eq (m : ℕ) : a (m + 1) = ((univ.filter fun R : Fin (m + 1) → Row => ValidR R).card : ℤ) := by
  have h1 : (univ.filter fun R : Fin (m + 1) → Row => ValidR R).card =
      ∑ r ∈ univ.filter (fun r : Row => (r : ℕ) < 4), P m r := by
    rw [Finset.card_eq_sum_card_fiberwise (t := univ.filter (fun r : Row => (r : ℕ) < 4))
      (f := fun R : Fin (m + 1) → Row => R 0) (by
        intro R hR
        simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hR ⊢
        exact hR.1)]
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_filter, mem_univ, true_and] at hr
    unfold P
    congr 1
    ext R
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, hR⟩, h⟩; exact ⟨h, hR⟩
    · rintro ⟨h, hR⟩; exact ⟨⟨h ▸ hr, hR⟩, h⟩
  have h2 : (univ.filter fun r : Row => (r : ℕ) < 4) = univ.image firstRow := by decide
  rw [h1, h2, sum_image (fun i _ j _ h => by
    have := congrArg Fin.val h
    simp only [firstRow] at this
    exact Fin.ext this)]
  simp only [a, Nat.cast_sum, pow_sum]

/-- The array of a chain of rows. -/
def F {m : ℕ} (R : Fin (m + 1) → Row) : Fin (m + 1) → Fin 3 → ℕ :=
  fun i j => (i : ℕ) + j - ht (R i) j

theorem ht_le {m : ℕ} (R : Fin (m + 1) → Row) (hR : ValidR R) :
    ∀ (k : ℕ) (hk : k < m + 1) (j : Fin 3), ht (R ⟨k, hk⟩) j ≤ k + j := by
  intro k
  induction k with
  | zero => intro hk j; have := ht_first (R 0) hR.1 j; simpa using this
  | succ k ih =>
    intro hk j
    have h1 := ih (by omega) j
    have h2 := ((follows_iff _ _).mp (hR.2 ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl) j).2
    omega

theorem F_admissible {m : ℕ} (R : Fin (m + 1) → Row) (hR : ValidR R) : Admissible (F R) := by
  have hle : ∀ (i : Fin (m + 1)) j, ht (R i) j ≤ i + j := fun i j => by
    simpa using ht_le R hR i i.isLt j
  refine ⟨fun _ => by simp [F], fun i j => ?_, fun i j j' hj => ?_, fun i i' j hi => ?_⟩
  · have := hle i j
    have := ht_le2 (R i) j
    simp only [F]
    omega
  · have h1 := hle i j
    have h2 := hle i j'
    have hr := ht_row (R i)
    simp only [F]
    fin_cases j <;> fin_cases j' <;> simp at hj ⊢ <;> omega
  · have h1 := hle i j
    have h2 := hle i' j
    have hf := ((follows_iff _ _).mp (hR.2 i i' hi) j)
    simp only [F]
    omega

theorem F_inj {m : ℕ} (R R' : Fin (m + 1) → Row) (hR : ValidR R) (hR' : ValidR R') (h : F R = F R') :
    R = R' := by
  funext i
  have e : ∀ j, ht (R i) j = ht (R' i) j := by
    intro j
    have h1 : ht (R i) j ≤ i + j := by simpa using ht_le R hR i i.isLt j
    have h2 : ht (R' i) j ≤ i + j := by simpa using ht_le R' hR' i i.isLt j
    have h3 := congrFun (congrFun h i) j
    simp only [F] at h3
    omega
  exact ht_inj _ _ (e 0) (e 1) (e 2)

theorem le_of_adm {m : ℕ} (x : Fin (m + 1) → Fin 3 → ℕ) (hx : Admissible x) :
    ∀ (k : ℕ) (hk : k < m + 1) (j : Fin 3), x ⟨k, hk⟩ j ≤ k + j := by
  obtain ⟨h0, -, h2, h3⟩ := hx
  have row : ∀ (i : Fin (m + 1)), x i 0 ≤ i → ∀ j : Fin 3, x i j ≤ i + j := by
    intro i hi j
    have a1 := h2 i 0 1 rfl
    have a2 := h2 i 1 2 rfl
    fin_cases j <;> simp <;> omega
  intro k
  induction k with
  | zero => intro hk j; exact row ⟨0, hk⟩ (by rw [h0 hk]) j
  | succ k ih =>
    intro hk j
    apply row ⟨k + 1, hk⟩
    have := ih (by omega) 0
    have := h3 ⟨k, by omega⟩ ⟨k + 1, hk⟩ 0 rfl
    simp at *
    omega

theorem exists_of_adm {m : ℕ} (x : Fin (m + 1) → Fin 3 → ℕ) (hx : Admissible x) :
    ∃ R, ValidR R ∧ F R = x := by
  have hle : ∀ (i : Fin (m + 1)) j, x i j ≤ i + j := fun i j => by
    simpa using le_of_adm x hx i i.isLt j
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hrow : ∀ i : Fin (m + 1), ∃ r : Row, ∀ j, ht r j = (i : ℕ) + j - x i j := by
    intro i
    have b0 := (h1 i 0).2; have b1 := (h1 i 1).2; have b2 := (h1 i 2).2
    have c0 := hle i 0; have c1 := hle i 1; have c2 := hle i 2
    have s1 := h2 i 0 1 rfl; have s2 := h2 i 1 2 rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at *
    obtain ⟨r, e0, e1, e2⟩ := ht_surj ((i : ℕ) + 0 - x i 0) ((i : ℕ) + 1 - x i 1)
      ((i : ℕ) + 2 - x i 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
    refine ⟨r, fun j => ?_⟩
    fin_cases j
    · simpa using e0
    · simpa using e1
    · simpa using e2
  choose R hRe using hrow
  refine ⟨R, ⟨?_, fun i i' hi => ?_⟩, ?_⟩
  · rw [← first_iff, hRe 0]
    simp [h0 (Nat.succ_pos m)]
  · rw [follows_iff]
    intro j
    rw [hRe, hRe]
    have := h3 i i' j hi
    have := hle i j
    have := hle i' j
    omega
  · funext i j
    simp only [F, hRe]
    have := hle i j
    omega

theorem count_eq (m : ℕ) : (count (m + 1) : ℤ) = a (m + 1) := by
  have hset : {x : Fin (m + 1) → Fin 3 → ℕ | Admissible x} =
      F '' ((univ.filter fun R : Fin (m + 1) → Row => ValidR R : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, coe_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨R, hR, rfl⟩ := exists_of_adm x hx
      exact ⟨R, hR, rfl⟩
    · rintro ⟨R, hR, rfl⟩
      exact F_admissible R hR
  rw [a_eq, count, hset, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro R hR R' hR' h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hR hR'
  exact F_inj R R' hR hR' h

end OMA.P252815

theorem OMA.solution : type_of% @OMA.S_oeis_a252815_c2.main :=
  ⟨fun n hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact OMA.P252815.count_eq m,
    OMA.S_oeis_a252815_c2.parent_thm⟩
