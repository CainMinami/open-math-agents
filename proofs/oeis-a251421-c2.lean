import OMAStatements.S_oeis_a251421_c2
import Mathlib

/-!
Proof for A251421 on 0..1 arrays whose triple values (maximum minus twice the median plus the
minimum) can be signed to sum zero.

Credit: completing edition by @pankajarm (former edition by @eliayousf and @Genbox).

Plan. A list with entries in {-1, 0, 1} can be signed to sum zero exactly when it has an even
number of nonzero entries: any signed sum has the parity of that number (`signed_parity`), and
choosing each sign so that the partial sums stay in {0, 1} reaches that parity (`signs_reach`);
together `signable_iff`. The value of a 0..1 triple is 0, 1 or -1, nonzero exactly when the former
edition's boolean `nonconstant` is true (`med_ne`). `Lw L` lists the boolean lists of length L, and
`card_cons` splits a count by the first entry; by induction the former edition's `completions`
counts the suffixes with an even number of nonconstant triples (`comp_eq`), so its
`countedWords n` is the number of arrays of length n + 2 with an even number of nonconstant
triples (`counted`), which is the count here (`count_eq`, `a_pos`). The former edition's proof (on
upstream main, proofs/oeis-a251421.lean, by @Genbox and later provers; kept below word for word
inside the namespace `P251421`, its final theorem renamed `pmain`) gives Barker's formulas for it.
-/

namespace P251421
def nonconstant (x y z : Bool) : Bool :=
  if x then !(y && z) else y || z

/-- Count suffixes whose final parity is even. -/
def completions : ℕ → Bool → Bool → Bool → ℕ
  | 0, _, _, odd => if odd then 0 else 1
  | k + 1, x, y, odd =>
      completions k y false (Bool.xor odd (nonconstant x y false)) +
        completions k y true (Bool.xor odd (nonconstant x y true))

def countedWords (n : ℕ) : ℕ :=
  completions n false false false + completions n false true false +
    completions n true false false + completions n true true false

def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else countedWords n
open PowerSeries in

theorem pmain :
    ((1 - 2 * X) * (1 - 2 * X ^ 2) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * X * (1 + 4 * X - 8 * X ^ 2)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → a n = 2 * (2 ^ (n / 2) + 2 ^ n)) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → a n = 2 * (2 ^ n - 2 ^ (n / 2))) := by
  have tw : ∀ k x y o, (completions (2*k) x y o : ℚ) = (2^(2*k) + (if o then -1 else 1) * 2^k) / 2 := by
    intro k
    induction k with
    | zero => intro x y o; cases o <;> norm_num [completions]
    | succ k ih =>
      intro x y o
      cases x <;> cases y <;> cases o <;> simp [completions, nonconstant, mul_add, ih, pow_succ] <;> ring
  have E (j : ℕ) : (a (2*j+2) : ℚ) = 2^(j+2) + 2^(2*j+3) := by
    rw [show 2*j+2 = 2*(j+1) from rfl]
    simp [a, countedWords, tw]
    ring
  have O (j : ℕ) : (a (2*j+1) : ℚ) = 2^(2*j+2) - 2^(j+1) := by
    simp [a, countedWords, completions, nonconstant, tw]
    ring
  have R (k : ℕ) : ((a (k+4) : ℕ) : ℤ) = 2 * a (k+3) + 2 * a (k+2) - 4 * a (k+1) := by
    qify
    obtain ⟨j, rfl | rfl⟩ := k.even_or_odd' <;> have := E j <;> have := E (j+1) <;>
      have := O j <;> have := O (j+1) <;> have := O (j+2) <;> ring_nf at * <;> linarith
  refine ⟨?_, fun n h0 h => ?_, fun n h0 h => ?_⟩
  · rw [mul_comm _ (mk _)]
    ring_nf
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow', coeff_X_pow, coeff_X]
    rotate_right
    · linear_combination R n
    all_goals decide
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+2 := ⟨n/2-1, by omega⟩
    rw [← @Nat.cast_inj ℚ, E, show (2*j+2)/2 = j+1 by omega]
    push_cast
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2*j+1 := ⟨n/2, by omega⟩
    rw [← @Nat.cast_inj ℚ, O, show (2*j+1)/2 = j by omega]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_right two_pos (by omega : j ≤ 2*j+1))]
    ring

end P251421


namespace Q251421
open OMA.S_oeis_a251421_c2

/-- All lists of booleans of length `L`. -/
def Lw : ℕ → Finset (List Bool)
  | 0 => {[]}
  | L + 1 => (Lw L).image (List.cons false) ∪ (Lw L).image (List.cons true)

lemma mem_Lw : ∀ (L : ℕ) (l : List Bool), l ∈ Lw L ↔ l.length = L
  | 0, l => by simp [Lw, List.length_eq_zero_iff]
  | L + 1, l => by
    simp only [Lw, Finset.mem_union, Finset.mem_image, mem_Lw L]
    constructor
    · rintro (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) <;> simp [h]
    · intro h
      match l, h with
      | x :: t, h =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at h
        cases x
        · exact Or.inl ⟨t, h, rfl⟩
        · exact Or.inr ⟨t, h, rfl⟩

lemma card_cons (L : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((Lw (L + 1)).filter P).card =
      ((Lw L).filter (fun w => P (false :: w))).card +
        ((Lw L).filter (fun w => P (true :: w))).card := by
  rw [Lw, Finset.filter_union, Finset.card_union_of_disjoint, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective,
    Finset.card_image_of_injective _ List.cons_injective]
  · rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
    obtain ⟨⟨t, -, rfl⟩, -⟩ := h1
    obtain ⟨⟨s, -, hs⟩, -⟩ := h2
    simp at hs

/-- Signs to parity: a list with entries in {-1, 0, 1} is signable exactly when it has an even
number of nonzero entries. -/
lemma signs_reach (v : List ℤ) (hv : ∀ e ∈ v, e = -1 ∨ e = 0 ∨ e = 1) :
    ∃ s : List ℤ, s.length = v.length ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧
      (List.zipWith (· * ·) s v).sum = ((v.countP (fun e => e ≠ 0)) % 2 : ℕ) := by
  induction v with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons x v ih =>
    obtain ⟨s, hl, hs, hsum⟩ := ih (fun e he => hv e (List.mem_cons_of_mem _ he))
    have hx := hv x List.mem_cons_self
    rw [List.countP_cons]
    generalize v.countP (fun e => e ≠ 0) = c at hsum ⊢
    have hr : c % 2 = 0 ∨ c % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hx with rfl | rfl | rfl
    · rcases hr with hr | hr
      · refine ⟨-1 :: s, by simp [hl], ?_, ?_⟩
        · intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he; · right; rfl
          exact hs e he
        · simp only [List.zipWith_cons_cons, List.sum_cons, hsum]
          norm_num
          omega
      · refine ⟨1 :: s, by simp [hl], ?_, ?_⟩
        · intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he; · left; rfl
          exact hs e he
        · simp only [List.zipWith_cons_cons, List.sum_cons, hsum]
          norm_num
          omega
    · refine ⟨1 :: s, by simp [hl], ?_, ?_⟩
      · intro e he; simp only [List.mem_cons] at he
        rcases he with rfl | he; · left; rfl
        exact hs e he
      · simp [List.zipWith_cons_cons, List.sum_cons, hsum]
    · rcases hr with hr | hr
      · refine ⟨1 :: s, by simp [hl], ?_, ?_⟩
        · intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he; · left; rfl
          exact hs e he
        · simp only [List.zipWith_cons_cons, List.sum_cons, hsum]
          norm_num
          omega
      · refine ⟨-1 :: s, by simp [hl], ?_, ?_⟩
        · intro e he; simp only [List.mem_cons] at he
          rcases he with rfl | he; · right; rfl
          exact hs e he
        · simp only [List.zipWith_cons_cons, List.sum_cons, hsum]
          norm_num
          omega

lemma signed_parity : ∀ (v s : List ℤ), s.length = v.length → (∀ e ∈ s, e = 1 ∨ e = -1) →
    (∀ e ∈ v, e = -1 ∨ e = 0 ∨ e = 1) →
    (List.zipWith (· * ·) s v).sum % 2 = ((v.countP (fun e => e ≠ 0)) % 2 : ℕ)
  | [], s, _, _, _ => by simp
  | x :: v, [], h, _, _ => by simp at h
  | x :: v, y :: s, h, hs, hv => by
    have ih := signed_parity v s (by simpa using h)
      (fun e he => hs e (List.mem_cons_of_mem _ he))
      (fun e he => hv e (List.mem_cons_of_mem _ he))
    have hy := hs y List.mem_cons_self
    have hx := hv x List.mem_cons_self
    simp only [List.zipWith_cons_cons, List.sum_cons, List.countP_cons]
    generalize v.countP (fun e => e ≠ 0) = c at ih ⊢
    generalize (List.zipWith (· * ·) s v).sum = S at ih ⊢
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> simp <;> omega

lemma signable_iff (v : List ℤ) (hv : ∀ e ∈ v, e = -1 ∨ e = 0 ∨ e = 1) :
    Signable v ↔ v.countP (fun e => e ≠ 0) % 2 = 0 := by
  constructor
  · rintro ⟨s, hl, hs, hsum⟩
    have := signed_parity v s hl hs hv
    rw [hsum] at this
    omega
  · intro h
    obtain ⟨s, hl, hs, hsum⟩ := signs_reach v hv
    refine ⟨s, hl, hs, ?_⟩
    rw [hsum, h]; rfl

lemma tripleValue_vals (t : Bool × Bool × Bool) :
    tripleValue t = -1 ∨ tripleValue t = 0 ∨ tripleValue t = 1 := by
  obtain ⟨x, y, z⟩ := t
  cases x <;> cases y <;> cases z <;> simp [tripleValue, max3, min3, med3, b2i]

lemma med_ne (x y z : Bool) : tripleValue (x, y, z) ≠ 0 ↔ P251421.nonconstant x y z = true := by
  cases x <;> cases y <;> cases z <;> simp [tripleValue, max3, min3, med3, b2i, P251421.nonconstant]

/-- The number of nonzero triple values of the triples of `l`. -/
def cnt (l : List Bool) : ℕ := ((triples l).map tripleValue).countP (fun e => e ≠ 0)

lemma cnt_cons3 (x y b : Bool) (w : List Bool) :
    cnt (x :: y :: b :: w) = cnt (y :: b :: w) + (if P251421.nonconstant x y b then 1 else 0) := by
  have e : triples (x :: y :: b :: w) = (x, y, b) :: triples (y :: b :: w) := rfl
  rw [cnt, e, List.map_cons, List.countP_cons, ← cnt]
  congr 1
  by_cases h : P251421.nonconstant x y b = true
  · have h' := (med_ne x y b).mpr h
    simp [h, h']
  · have h' : tripleValue (x, y, b) = 0 := by
      by_contra h''
      exact h ((med_ne x y b).mp h'')
    simp [h, h']

lemma comp_eq : ∀ (k : ℕ) (x y o : Bool), P251421.completions k x y o =
    ((Lw k).filter (fun w => (cnt (x :: y :: w) + (if o then 1 else 0)) % 2 = 0)).card
  | 0, x, y, o => by
    have e : cnt [x, y] = 0 := rfl
    cases o <;> simp [P251421.completions, Lw, Finset.filter_singleton, e]
  | k + 1, x, y, o => by
    rw [P251421.completions, card_cons, comp_eq k y false, comp_eq k y true]
    congr 1
    · congr 1
      apply Finset.filter_congr
      intro w _
      rw [cnt_cons3]
      cases o <;> cases P251421.nonconstant x y false <;> simp <;> omega
    · congr 1
      apply Finset.filter_congr
      intro w _
      rw [cnt_cons3]
      cases o <;> cases P251421.nonconstant x y true <;> simp <;> omega

lemma counted (n : ℕ) : P251421.countedWords n =
    ((Lw (n + 2)).filter (fun l => cnt l % 2 = 0)).card := by
  rw [card_cons, card_cons, card_cons, P251421.countedWords, comp_eq, comp_eq, comp_eq, comp_eq]
  simp only [Bool.false_eq_true, if_false, add_zero]
  ring

lemma count_eq (n : ℕ) : a n = ((Lw (n + 2)).filter (fun l => cnt l % 2 = 0)).card := by
  rw [a, ← Set.ncard_coe_finset]
  congr 1
  ext l
  simp only [Set.mem_setOf_eq, Finset.coe_filter, mem_Lw]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [signable_iff _ (fun e he => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp he
      exact tripleValue_vals t)] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [signable_iff _ (fun e he => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp he
      exact tripleValue_vals t)]

lemma a_pos (n : ℕ) (h : 0 < n) : a n = P251421.a n := by
  rw [P251421.a, if_neg (by omega), counted, count_eq]

lemma gf_fun : (fun n => if n = 0 then 0 else (a n : ℤ)) = fun n => (P251421.a n : ℤ) := by
  funext n
  by_cases h : n = 0
  · subst h; simp [P251421.a]
  · rw [if_neg h, a_pos n (by omega)]
end Q251421
theorem OMA.solution : type_of% @OMA.S_oeis_a251421_c2.main := by
  obtain ⟨h1, h2, h3⟩ := P251421.pmain
  refine ⟨?_, fun n h0 h => ?_, fun n h0 h => ?_⟩
  · rw [Q251421.gf_fun]; exact h1
  · rw [Q251421.a_pos n h0]; exact h2 n h0 h
  · rw [Q251421.a_pos n h0]; exact h3 n h0 h
