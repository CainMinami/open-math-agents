import OMAStatements.S_oeis_a143862_c2
import Mathlib

/-!
Proof for A143862 on compositions.

Credit: completing edition by @pankajarm (former edition by @Heart-galaxy and @CubeJerry).

Plan. `L n k` lists the compositions of n with k parts by their first part (`mem_L`); there are
binomial(n - 1, k - 1) of them for n, k >= 1 (`card_L`, by the hockey-stick identity). A
composition with d parts all divisible by d is d times a composition of m / d with d parts, and d
divides m; `T m` lists the compositions counted by A143862 this way (`mem_T`), so the count is
the divisor sum (`count_formula`), and 1 at m = 0 (`count_zero`). The count is then the former
edition's sequence `pa` (`pa_eq`), and the former edition's proof of Arndt's generating function
for `pa`, kept below word for word up to the renaming, gives it for the count.
-/

namespace P862
open OMA.S_oeis_a143862_c2

/-- The compositions of `n` with `k` parts, listed by their first part `n - j` (`j < n`). -/
def L (n : ℕ) : ℕ → Finset (List ℕ)
  | 0 => if n = 0 then {[]} else ∅
  | k + 1 => (Finset.range n).biUnion (fun j => (L j k).image (List.cons (n - j)))

lemma mem_L : ∀ (k n : ℕ) (l : List ℕ),
    l ∈ L n k ↔ l.length = k ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n
  | 0, n, l => by
    unfold L
    split_ifs with h
    · subst h
      simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact h
    · simp only [Finset.notMem_empty, false_iff, not_and, List.length_eq_zero_iff]
      rintro rfl; simp; omega
  | k + 1, n, l => by
    unfold L
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, mem_L k]
    constructor
    · rintro ⟨j, hj, t, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨by simp [h1], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact h2 x hx
      · simp [h3]; omega
    · rintro ⟨h1, h2, h3⟩
      match l, h1, h2, h3 with
      | x :: t, h1, h2, h3 =>
        have hx := h2 x (by simp)
        simp only [List.sum_cons] at h3
        refine ⟨t.sum, by omega, t, ⟨by simpa using h1, fun y hy => h2 y (by simp [hy]), rfl⟩, ?_⟩
        congr 1; omega

lemma sum_range_choose' (k : ℕ) : ∀ N : ℕ, ∑ j ∈ Finset.range N, j.choose k = N.choose (k + 1)
  | 0 => by simp
  | N + 1 => by rw [Finset.sum_range_succ, sum_range_choose' k N, Nat.choose_succ_succ' N]; ring

lemma card_L_succ (n k : ℕ) : (L n (k + 1)).card = ∑ j ∈ Finset.range n, (L j k).card := by
  rw [L.eq_2]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.card_image_of_injective _ (List.cons_injective)]
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨t, -, rfl⟩ := h1
    obtain ⟨s, -, hs⟩ := h2
    simp only [List.cons.injEq] at hs
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    omega

lemma card_L : ∀ (k n : ℕ), (L n (k + 1)).card = if n = 0 then 0 else (n - 1).choose k
  | 0, n => by
    rw [card_L_succ]
    simp only [L.eq_1]
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      simp
  | k + 1, n => by
    rw [card_L_succ]
    simp only [card_L k]
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      simp only [Nat.add_one_ne_zero, if_false, add_zero, Nat.add_sub_cancel, if_true]
      exact sum_range_choose' k n

/-- The compositions counted by A143862, listed by their number of parts `d`: `d` times the
compositions of `m / d` with `d` parts. -/
def T (m : ℕ) : Finset (List ℕ) :=
  (Finset.range (m + 1)).biUnion
    (fun d => if d ∣ m then (L (m / d) d).image (List.map (d * ·)) else ∅)

lemma len_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → l.length ≤ l.sum
  | [], _ => by simp
  | x :: t, h => by
    have hx := h x (by simp)
    have := len_le_sum t (fun y hy => h y (by simp [hy]))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma mem_T (m : ℕ) (l : List ℕ) :
    l ∈ T m ↔ (∀ x ∈ l, 0 < x) ∧ l.sum = m ∧ ∀ x ∈ l, l.length ∣ x := by
  unfold T
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨d, -, hl⟩
    split_ifs at hl with hd
    · simp only [Finset.mem_image, mem_L] at hl
      obtain ⟨l', ⟨h1, h2, h3⟩, rfl⟩ := hl
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have : 0 < d := h1 ▸ List.length_pos_of_mem hy
        exact Nat.mul_pos this (h2 y hy)
      · rw [List.sum_map_mul_left]
        simp only [List.map_id']
        rw [h3, Nat.mul_div_cancel' hd]
      · intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        rw [List.length_map, h1]
        exact Dvd.intro y rfl
    · simp at hl
  · rintro ⟨h1, h2, h3⟩
    have hle := len_le_sum l h1
    have hdvd : l.length ∣ m := h2 ▸ List.dvd_sum (fun x hx => h3 x hx)
    refine ⟨l.length, by omega, ?_⟩
    rw [if_pos hdvd, Finset.mem_image]
    have hmap : (l.map (· / l.length)).map (l.length * ·) = l := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      apply List.map_congr_left
      intro x hx
      exact Nat.mul_div_cancel' (h3 x hx)
    refine ⟨l.map (· / l.length), ?_, hmap⟩
    rw [mem_L]
    refine ⟨by simp, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hd : 0 < l.length := List.length_pos_of_mem hx
      exact Nat.div_pos (Nat.le_of_dvd (h1 x hx) (h3 x hx)) hd
    · have e : l.sum = l.length * (l.map (· / l.length)).sum := by
        conv_lhs => rw [← hmap]
        rw [List.sum_map_mul_left]
        simp only [List.map_id']
      rw [h2] at e
      rcases Nat.eq_zero_or_pos l.length with h0 | h0
      · have : l = [] := List.length_eq_zero_iff.mp h0
        subst this
        simp at h2 ⊢
      · rw [e, Nat.mul_div_cancel_left _ h0]

lemma card_T (m : ℕ) :
    (T m).card = ∑ d ∈ Finset.range (m + 1), if d ∣ m then (L (m / d) d).card else 0 := by
  unfold T
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro d _
    split_ifs with hd
    · rcases Nat.eq_zero_or_pos d with h0 | h0
      · subst h0
        simp [L]
      · rw [Finset.card_image_of_injective]
        exact List.map_injective_iff.mpr (fun x y h => Nat.eq_of_mul_eq_mul_left h0 h)
    · rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    by_cases hi : i ∣ m <;> by_cases hj : j ∣ m <;>
      simp only [hi, hj, if_true, if_false, Finset.notMem_empty] at h1 h2
    simp only [Finset.mem_image, mem_L] at h1 h2
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := h1
    obtain ⟨s, ⟨hs, -⟩, hs'⟩ := h2
    have := congrArg List.length hs'
    simp only [List.length_map] at this
    omega

lemma a_eq_card (m : ℕ) : a m = (T m).card := by
  have : {l : List ℕ | (∀ x ∈ l, 0 < x) ∧ l.sum = m ∧ ∀ x ∈ l, l.length ∣ x} = ↑(T m) := by
    ext l
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_T]
  rw [a, this, Set.ncard_coe_finset]

lemma count_formula (m : ℕ) (hm : 0 < m) :
    a m = ∑ d ∈ m.divisors, (m / d - 1).choose (d - 1) := by
  rw [a_eq_card, card_T, ← Finset.sum_filter]
  have hf : (Finset.range (m + 1)).filter (· ∣ m) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩; exact ⟨by have := Nat.le_of_dvd hm h; omega, h⟩
  rw [hf]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hq : 0 < m / d := Nat.div_pos (Nat.divisor_le hd) hd0
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [card_L, if_neg (by omega), Nat.add_sub_cancel]

lemma count_zero : a 0 = 1 := by
  rw [a_eq_card, card_T]
  simp [L]

/-- The former edition's definition: Hanna's divisor sum. -/
def pa (m : ℕ) : ℕ :=
  if m = 0 then 1 else ∑ d ∈ m.divisors, (m / d - 1).choose (d - 1)

lemma pa_eq (m : ℕ) : a m = pa m := by
  unfold pa
  split_ifs with h
  · subst h; exact count_zero
  · exact count_formula m (by omega)

/-! ### The former edition's proof of Arndt's generating function, for `pa`

The rest of this namespace is the former edition's proof (companion proof by @Heart-galaxy in
site PR 21609, assembled by @CubeJerry in PR 29812, shortened by @oneski in PR 210102, as merged
on main), with its `generatingFunction` and `a` renamed `pgf` and `pa`. -/

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

/-- The former edition's generating function, of the divisor sum. -/
noncomputable def pgf : PowerSeries ℚ :=
  PowerSeries.mk fun m => (pa m : ℚ)

/-- Arndt's conjectured ordinary generating function, with the sum over d ≥ 1. -/
theorem complete : pgf = 1 + ∑' d : ℕ, summand d := by
  rw [((WithPiTopology.hasSum_iff_hasSum_coeff ℚ).2 fun m => ?_ : HasSum summand (pgf - 1)).tsum_eq]
  · abel
  have key (d) : coeff m (summand d) = if d ∈ m.divisors then ((m/d-1).choose (d-1) : ℚ) else 0 := by
    rcases d with _ | e
    · simp [summand]
    have h : (1 - X^(e+1) : ℚ⟦X⟧)⁻¹ = expand (e+1) e.succ_ne_zero (mk 1) :=
      ((eq_inv_iff_mul_eq_one (by simp)).2 (by simpa using congrArg (expand (e+1) e.succ_ne_zero) (mk_one_mul_one_sub_eq_one ℚ))).symm
    rw [summand, if_neg e.succ_ne_zero, h, ← expand_X, ← map_mul, ← map_pow, mul_pow, mk_one_pow_eq_mk_choose_add, coeff_expand, coeff_X_pow_mul']
    · simp [Nat.mem_divisors]
      split_ifs <;> try simp_all
      all_goals obtain ⟨⟨q, rfl⟩, h⟩ := ‹_ ∧ _›; simp_all
      · congr 1; omega
      · simp [Nat.choose_eq_zero_of_lt (show q - 1 < e by omega)]
    · omega
  simp only [key, map_sub, pgf, coeff_mk, coeff_one, pa]
  convert hasSum_sum_of_ne_finset_zero (s := m.divisors) fun d hd => if_neg hd using 1
  split_ifs <;> simp_all
  infer_instance

end P862

open P862 OMA.S_oeis_a143862_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143862_c2.main := by
  refine ⟨count_formula, count_zero, ?_⟩
  have h : generatingFunction = pgf := by
    unfold generatingFunction pgf
    congr 1
    funext m
    rw [pa_eq]
  rw [h]
  exact complete
