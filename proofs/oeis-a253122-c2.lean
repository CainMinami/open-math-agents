import OMAStatements.S_oeis_a253122_c2
import Mathlib

/-!
Proof for A253122 on 0..1 arrays whose triple medians can be signed to sum zero.

Credit: completing edition by @pankajarm (former edition by @eliayousf and @AttaQ).

Plan. The medians are 0 or 1, so they can be signed to sum zero exactly when their sum `S` is
even (`exSigns`, `parity`, `sig`). `D k x y` is the sum of `(-1) ^ S` over the words of length `k`
that follow `x y`; reading the first letter gives `D_succ`, and two letters double it (`D_two`).
Counting the words with even `S` gives `two_a`, from which the three claims follow.
-/

namespace Q253122
open OMA.S_oeis_a253122_c2

/-- The sum of the medians of the adjacent triples. -/
def S (l : List Bool) : ℤ := ((triples l).map medianValue).sum

lemma exSigns : ∀ v : List ℤ, (∀ e ∈ v, e = 0 ∨ e = 1) → ∃ s : List ℤ, s.length = v.length ∧
    (∀ e ∈ s, e = 1 ∨ e = -1) ∧ (List.zipWith (· * ·) s v).sum = v.sum % 2
  | [], _ => ⟨[], by simp⟩
  | x :: v, hv => by
    rw [List.forall_mem_cons] at hv
    obtain ⟨s, hl, hs, h⟩ := exSigns v hv.2
    refine ⟨(1 - 2 * x * (v.sum % 2)) :: s, by simp [hl], List.forall_mem_cons.2 ⟨?_, hs⟩, ?_⟩
    all_goals obtain rfl | rfl := hv.1 <;> rcases Int.emod_two_eq v.sum with r | r <;>
      simp [h, r] <;> omega

lemma parity : ∀ s v : List ℤ, s.length = v.length → (∀ e ∈ s, e = 1 ∨ e = -1) →
    (List.zipWith (· * ·) s v).sum % 2 = v.sum % 2
  | [], [], _, _ => rfl
  | y :: s, x :: v, h, hs => by
    rw [List.forall_mem_cons] at hs
    have := parity s v (by simpa using h) hs.2
    obtain rfl | rfl := hs.1 <;> simp <;> omega

lemma sig (l : List Bool) : Signable ((triples l).map medianValue) ↔ S l % 2 = 0 := by
  constructor
  · rintro ⟨s, hl, hs, h⟩
    have := parity s _ hl hs
    rw [h] at this
    exact this.symm
  · intro h
    obtain ⟨s, hl, hs, h'⟩ := exSigns ((triples l).map medianValue) fun e he => by
      obtain ⟨⟨x, y, z⟩, -, rfl⟩ := List.mem_map.1 he
      cases x <;> cases y <;> cases z <;> decide
    exact ⟨s, hl, hs, h'.trans h⟩

/-- The signed count of the words of length `k` that follow `x y`. -/
def D (k : ℕ) (x y : Bool) : ℤ := ∑ f : Fin k → Bool, ((S (x :: y :: List.ofFn f)).negOnePow : ℤ)

lemma split (k : ℕ) (F : List Bool → ℤ) :
    ∑ f : Fin (k + 1) → Bool, F (List.ofFn f) = ∑ b, ∑ f : Fin k → Bool, F (b :: List.ofFn f) := by
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

lemma D_succ (k : ℕ) (x y : Bool) :
    D (k + 1) x y = ∑ b, ((medianValue (x, y, b)).negOnePow : ℤ) * D k y b := by
  rw [D, split k fun l => ((S (x :: y :: l)).negOnePow : ℤ)]
  simp [D, S, triples, Int.negOnePow_add, Finset.mul_sum]

lemma D_two : ∀ k x y, D (k + 2) x y = 2 * D k x y
  | 0, x, y => by cases x <;> cases y <;> rfl
  | k + 1, x, y => by
    rw [D_succ, D_succ k]
    simp [D_two k, mul_add]
    ring

lemma two_a (n : ℕ) : 2 * (a n : ℤ) = 2 ^ (n + 2) + ∑ x, ∑ y, D n x y := by
  have e : {l : List Bool | l.length = n + 2 ∧ Signable ((triples l).map medianValue)} =
      List.ofFn '' {f : Fin (n + 2) → Bool | S (List.ofFn f) % 2 = 0} := by
    ext l
    simp only [sig]
    constructor
    · rintro ⟨h, hl⟩
      obtain ⟨f, rfl⟩ : ∃ f : Fin (n + 2) → Bool, List.ofFn f = l :=
        ⟨fun i => l[i.1], List.ext_getElem (by simp [h]) fun _ _ _ => List.getElem_ofFn _⟩
      exact ⟨f, hl, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨List.length_ofFn, hf⟩
  have h (z : ℤ) : 2 * (if z % 2 = 0 then 1 else 0) = 1 + (z.negOnePow : ℤ) := by
    rcases Int.even_or_odd z with h | h
    · simp [Int.even_iff.1 h, Int.negOnePow_even z h]
    · simp [Int.odd_iff.1 h, Int.negOnePow_odd z h]
  rw [a, e, Set.ncard_image_of_injective _ List.ofFn_injective, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  simp only [Finset.mul_sum, h, Finset.sum_add_distrib]
  rw [split (n + 1) fun l => ((S l).negOnePow : ℤ),
    Finset.sum_congr rfl fun x _ => split n fun l => ((S (x :: l)).negOnePow : ℤ)]
  simp [D]

lemma D_mul (r : ℕ) (x y : Bool) : ∀ j, D (2 * j + r) x y = 2 ^ j * D r x y
  | 0 => by simp
  | j + 1 => by
    rw [show 2 * (j + 1) + r = 2 * j + r + 2 by ring, D_two, D_mul r x y j, pow_succ']
    ring

lemma val (j r : ℕ) : 2 * (a (2 * j + r) : ℤ) = 2 ^ (2 * j + r + 2) + 2 ^ j * ∑ x, ∑ y, D r x y := by
  simp only [two_a, D_mul, Finset.mul_sum]

end Q253122

open Q253122 OMA.S_oeis_a253122_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a253122_c2.main := by
  have E (j : ℕ) : a (2 * j) = 2 ^ (j + 1) + 2 ^ (2 * j + 1) := by
    have h : 2 * (a (2 * j) : ℤ) = 2 ^ (2 * j + 2) + 2 ^ j * 4 := val j 0
    zify
    simp only [pow_succ] at h ⊢
    linarith
  have O (j : ℕ) : a (2 * j + 1) = 2 ^ (2 * j + 2) := by
    have h := val j 1
    rw [show ∑ x, ∑ y, D 1 x y = 0 from rfl] at h
    zify
    simp only [pow_succ] at h ⊢
    linarith
  have R (k : ℕ) : (a (k + 4) : ℤ) = 2 * a (k + 3) + 2 * a (k + 2) - 4 * a (k + 1) := by
    have h (m) : 2 * (a (m + 2) : ℤ) = 2 ^ (m + 4) + 2 * ∑ x, ∑ y, D m x y := by
      simp only [two_a, D_two, Finset.mul_sum]
    have := h (k + 2)
    have := h (k + 1)
    have := two_a (k + 2)
    have := two_a (k + 1)
    norm_num [pow_add] at *
    linarith
  refine ⟨?_, fun n h0 h => ?_, fun n h0 h => ?_⟩
  · have h1 : a 1 = 4 := O 0
    have h2 : a 2 = 12 := E 1
    have h3 : a 3 = 16 := O 1
    rw [mul_comm _ (mk _)]
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X, h1, h2, h3]
    linear_combination R n
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
    rw [E, show 2 * j / 2 = j by omega]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    exact O j
