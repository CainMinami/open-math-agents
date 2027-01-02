import OMAReductions.R_arxiv_2605_20131_R2
import Mathlib

open scoped BigOperators

namespace SmallRankHaiman

open OMA.S_arxiv_2605_20131

/-! ### Unimodality, inversion, Bruhat, and Hecke helpers -/

lemma posUnimodal_cubic_poly (a b c d : ℤ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (habc : a ≠ 0 → b ≠ 0 → c ≠ 0 → min a c ≤ b)
    (habd : a ≠ 0 → b ≠ 0 → d ≠ 0 → min a d ≤ b)
    (hacd : a ≠ 0 → c ≠ 0 → d ≠ 0 → min a d ≤ c)
    (hbcd : b ≠ 0 → c ≠ 0 → d ≠ 0 → min b d ≤ c) :
    PositiveUnimodalSupport
      (Polynomial.C a + Polynomial.C b * Polynomial.X +
        Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3) := by
  set p : Polynomial ℤ :=
    Polynomial.C a + Polynomial.C b * Polynomial.X +
      Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C d * Polynomial.X ^ 3
  have hcoeff : ∀ m : ℕ,
      p.coeff m = if m = 0 then a else if m = 1 then b else if m = 2 then c else if m = 3 then d else 0 := by
    intro m
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rcases m with _ | _ | _ | _ | m <;> simp
  refine ⟨?_, ?_⟩
  · intro m
    rw [hcoeff]
    split_ifs <;> linarith
  · intro i j k hij hjk hi hj hk
    simp only [hcoeff] at hi hj hk ⊢
    have hk3 : k ≤ 3 := by
      by_contra h
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have h2 : k ≠ 2 := by omega
      have h3 : k ≠ 3 := by omega
      simp [h0, h1, h2, h3] at hk
    have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by omega
    rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [Nat.reduceEqDiff, ↓reduceIte] at hi hj hk ⊢
    · exact habc hi hj hk
    · exact habd hi hj hk
    · exact hacd hi hj hk
    · exact hbcd hi hj hk

lemma posUnimodal_zero : PositiveUnimodalSupport (0 : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 0 0 0 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simpa using h

lemma posUnimodal_one : PositiveUnimodalSupport (1 : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 1 0 0 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simpa using h

lemma posUnimodal_X : PositiveUnimodalSupport (Polynomial.X : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 0 1 0 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simpa using h

lemma posUnimodal_one_add_X : PositiveUnimodalSupport (1 + Polynomial.X : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 1 1 0 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simpa using h

lemma posUnimodal_quad :
    PositiveUnimodalSupport (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 1 1 1 0 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  simpa using h

lemma posUnimodal_cubic :
    PositiveUnimodalSupport
      (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 : Polynomial ℤ) := by
  have h := posUnimodal_cubic_poly 1 2 2 1 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  convert h using 1
  simp

lemma reverseAt_one (d : ℕ) : reverseAt d 1 = Polynomial.X ^ d := by
  unfold reverseAt
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Polynomial.coeff_one, hi]
  · simp

def invCountC {n : ℕ} (w : Perm n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ w j < w i then 1 else 0

lemma inversionCount_eq_C {n : ℕ} (w : Perm n) : inversionCount w = invCountC w := by
  unfold inversionCount invCountC
  rw [Finset.card_filter, Fintype.sum_prod_type]

def upperPrefixC {n : ℕ} (w : Perm n) (i j : Fin n) : ℕ :=
  ∑ k : Fin n, if k ≤ i ∧ j ≤ w k then 1 else 0

lemma upperPrefixCount_eq_C {n : ℕ} (w : Perm n) (i j : Fin n) :
    upperPrefixCount w i j = upperPrefixC w i j := by
  unfold upperPrefixCount upperPrefixC
  rw [Finset.card_filter]

lemma bruhatLE_iff_C {n : ℕ} (u v : Perm n) :
    BruhatLE u v ↔ ∀ i j : Fin n, upperPrefixC u i j ≤ upperPrefixC v i j := by
  unfold BruhatLE
  simp_rw [upperPrefixCount_eq_C]

def colorCount {n : ℕ} (w : ColorWord n) (i : Fin n) : ℕ :=
  ∑ j : Fin n, if w j = i then 1 else 0

lemma card_color_eq {n : ℕ} (w : ColorWord n) (i : Fin n) :
    (Finset.univ.filter fun j => w j = i).card = colorCount w i := by
  unfold colorCount
  rw [Finset.card_filter]

lemma multiset_sort_ge_eq (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l := by
  have hp : ((l : Multiset ℕ).sort (· ≥ ·)).Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·))
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
    (Multiset.pairwise_sort _ _) hl

lemma mul_heckeStep_apply {n : ℕ}
    (M : Matrix (ColorWord n) (ColorWord n) (Polynomial ℤ))
    (step : Fin n × Fin n) (u w : ColorWord n) :
    (M * heckeStep step) u w =
      if w step.1 = w step.2 then M u w * Polynomial.X
      else if w step.1 < w step.2 then M u (w ∘ Equiv.swap step.1 step.2)
      else M u (w ∘ Equiv.swap step.1 step.2) * Polynomial.X + M u w * (Polynomial.X - 1) := by
  rw [Matrix.mul_apply]
  unfold heckeStep
  dsimp only
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [Finset.sum_eq_single (w ∘ Equiv.swap step.1 step.2)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single (w ∘ Equiv.swap step.1 step.2)]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · rw [Finset.sum_eq_single w]
      · simp
      · intro b _ hb
        simp [hb]
      · simp

noncomputable def heckeEval {n : ℕ} : AdjacentWord n → ColorWord n → ColorWord n → Polynomial ℤ
  | [], u, w => if u = w then 1 else 0
  | step :: rest, u, w =>
      if w step.1 = w step.2 then heckeEval rest u w * Polynomial.X
      else if w step.1 < w step.2 then heckeEval rest u (w ∘ Equiv.swap step.1 step.2)
      else heckeEval rest u (w ∘ Equiv.swap step.1 step.2) * Polynomial.X +
        heckeEval rest u w * (Polynomial.X - 1)

lemma prod_map_heckeStep_apply {n : ℕ} (steps : AdjacentWord n) (u w : ColorWord n) :
    ((steps.map heckeStep).prod) u w = heckeEval steps.reverse u w := by
  induction steps using List.reverseRecOn generalizing u w with
  | nil =>
    simp [heckeEval, Matrix.one_apply]
  | append_singleton l step ih =>
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
      List.reverse_append, List.reverse_singleton, List.singleton_append,
      mul_heckeStep_apply, heckeEval]
    simp only [ih]

lemma inducedTrivialTrace_eq_sum_finset {n : ℕ} (shape : Nat.Partition n)
    (steps : AdjacentWord n) (S : Finset (ColorWord n))
    (hS : ∀ w : ColorWord n, w ∈ S ↔ HasWeight shape w) :
    inducedTrivialTrace shape steps = ∑ w ∈ S, heckeEval steps.reverse w w := by
  classical
  unfold inducedTrivialTrace
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun w => HasWeight shape w) = S := by
    ext w
    simp [hS]
  rw [hfilt]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  exact prod_map_heckeStep_apply steps w w

lemma finsupp_sum_pair {α M : Type*} [AddCommMonoid M]
    (p q : α) (a b : ℤ) (f : α → ℤ → M)
    (hf0 : ∀ x, f x 0 = 0) (hfadd : ∀ x c d, f x (c + d) = f x c + f x d) :
    (Finsupp.single p a + Finsupp.single q b).sum f = f p a + f q b := by
  rw [Finsupp.sum_add_index' hf0 hfadd,
    Finsupp.sum_single_index (hf0 p), Finsupp.sum_single_index (hf0 q)]

lemma finsupp_sum_triple {α M : Type*} [AddCommMonoid M]
    (p q r : α) (a b c : ℤ) (f : α → ℤ → M)
    (hf0 : ∀ x, f x 0 = 0) (hfadd : ∀ x u v, f x (u + v) = f x u + f x v) :
    (Finsupp.single p a + Finsupp.single q b + Finsupp.single r c).sum f =
      f p a + f q b + f r c := by
  rw [Finsupp.sum_add_index' hf0 hfadd, Finsupp.sum_add_index' hf0 hfadd,
    Finsupp.sum_single_index (hf0 p), Finsupp.sum_single_index (hf0 q),
    Finsupp.sum_single_index (hf0 r)]

/-! ### Partitions for `n ≤ 3` -/

def part0 : Nat.Partition 0 := Nat.Partition.indiscrete 0
def part1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
def part2 : Nat.Partition 2 := Nat.Partition.indiscrete 2
def part11 : Nat.Partition 2 := ⟨{1, 1}, by simp, by simp⟩
def part3 : Nat.Partition 3 := Nat.Partition.indiscrete 3
def part21 : Nat.Partition 3 := ⟨{2, 1}, by simp, by simp⟩
def part111 : Nat.Partition 3 := ⟨{1, 1, 1}, by simp, by simp⟩

lemma part0_parts : part0.parts = 0 := by simp [part0, Nat.Partition.indiscrete]
lemma part1_parts : part1.parts = {1} := by simp [part1]
lemma part2_parts : part2.parts = {2} := by simp [part2]
lemma part11_parts : part11.parts = {1, 1} := rfl
lemma part3_parts : part3.parts = {3} := by simp [part3]
lemma part21_parts : part21.parts = {2, 1} := rfl
lemma part111_parts : part111.parts = {1, 1, 1} := rfl

lemma multiset_pos_sum_zero {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) (hsum : m.sum = 0) :
    m = 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    simp at hsum
    omega

lemma multiset_pos_sum_one {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) (hsum : m.sum = 1) :
    m = {1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    simp at hsum
    have ha1 : a = 1 := by omega
    have hs0 : s.sum = 0 := by omega
    have hs : s = 0 := multiset_pos_sum_zero (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) hs0
    subst ha1 hs
    rfl

lemma multiset_pos_sum_two {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) (hsum : m.sum = 2) :
    m = {2} ∨ m = {1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    simp at hsum
    have hle : a ≤ 2 := by omega
    interval_cases a
    · right
      have hs : s = {1} :=
        multiset_pos_sum_one (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) (by omega)
      subst hs
      rfl
    · left
      have hs : s = 0 :=
        multiset_pos_sum_zero (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) (by omega)
      subst hs
      rfl

lemma multiset_pos_sum_three {m : Multiset ℕ} (hpos : ∀ x ∈ m, 0 < x) (hsum : m.sum = 3) :
    m = {3} ∨ m = {2, 1} ∨ m = {1, 1, 1} := by
  induction m using Multiset.induction_on with
  | empty => simp at hsum
  | cons a s _ =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    simp at hsum
    have hle : a ≤ 3 := by omega
    interval_cases a
    · rcases multiset_pos_sum_two (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) (by omega)
        with hs | hs
      · right; left
        subst hs
        exact Multiset.cons_swap 1 2 0
      · right; right
        subst hs
        rfl
    · right; left
      have hs : s = {1} :=
        multiset_pos_sum_one (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) (by omega)
      subst hs
      rfl
    · left
      have hs : s = 0 :=
        multiset_pos_sum_zero (fun x hx => hpos x (Multiset.mem_cons_of_mem hx)) (by omega)
      subst hs
      rfl

lemma eq_part0 (p : Nat.Partition 0) : p = part0 :=
  Nat.Partition.ext <| by
    rw [part0_parts]
    exact multiset_pos_sum_zero (fun _ hx => p.parts_pos hx) p.parts_sum

lemma eq_part1 (p : Nat.Partition 1) : p = part1 :=
  Nat.Partition.ext <| by
    rw [part1_parts]
    exact multiset_pos_sum_one (fun _ hx => p.parts_pos hx) p.parts_sum

lemma eq_part2_or_part11 (p : Nat.Partition 2) : p = part2 ∨ p = part11 := by
  rcases multiset_pos_sum_two (fun _ hx => p.parts_pos hx) p.parts_sum with h | h
  · left; exact Nat.Partition.ext (by rw [part2_parts, h])
  · right; exact Nat.Partition.ext (by rw [part11_parts, h])

lemma eq_part3_or (p : Nat.Partition 3) : p = part3 ∨ p = part21 ∨ p = part111 := by
  rcases multiset_pos_sum_three (fun _ hx => p.parts_pos hx) p.parts_sum with h | h | h
  · left; exact Nat.Partition.ext (by rw [part3_parts, h])
  · right; left; exact Nat.Partition.ext (by rw [part21_parts, h])
  · right; right; exact Nat.Partition.ext (by rw [part111_parts, h])

/-! ### Symmetric polynomial identities for `n ≤ 3` -/

lemma completeHomogeneous_one (k : ℕ) :
    completeHomogeneous k 1 = ∑ i : Fin k, MvPolynomial.X i := by
  unfold completeHomogeneous
  let e : Fin k ≃ (Fin 1 → Fin k) :=
    { toFun := fun i _ => i
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => by funext x; fin_cases x; rfl }
  symm
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  have hm : Monotone (e i) := fun _ _ _ => le_rfl
  rw [if_pos hm]
  simp [e]

lemma completeHomogeneous_two (k : ℕ) :
    completeHomogeneous k 2 =
      ∑ i : Fin k, ∑ j : Fin k, if i ≤ j then MvPolynomial.X i * MvPolynomial.X j else 0 := by
  unfold completeHomogeneous
  let e : (Fin k × Fin k) ≃ (Fin 2 → Fin k) :=
    { toFun := fun p idx => if idx = 0 then p.1 else p.2
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by funext x; fin_cases x <;> rfl }
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  have hm : Monotone (e p) ↔ p.1 ≤ p.2 := by
    constructor
    · intro h
      exact h (show (0 : Fin 2) ≤ 1 by decide)
    · intro h a b hab
      fin_cases a <;> fin_cases b <;> simp [e] at hab ⊢
      exact h
  by_cases h : p.1 ≤ p.2
  · rw [if_pos h, if_pos (hm.mpr h)]
    simp [e, Fin.prod_univ_two]
  · rw [if_neg h, if_neg (mt hm.mp h)]

lemma completeHomogeneous_three (k : ℕ) :
    completeHomogeneous k 3 =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i ≤ j ∧ j ≤ l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0 := by
  unfold completeHomogeneous
  let e : (Fin k × Fin k × Fin k) ≃ (Fin 3 → Fin k) :=
    { toFun := fun p idx => if idx = 0 then p.1 else if idx = 1 then p.2.1 else p.2.2
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun f => by funext x; fin_cases x <;> rfl }
  have hsum : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i ≤ j ∧ j ≤ l then
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j * MvPolynomial.X l
      else 0) =
      ∑ p : Fin k × Fin k × Fin k,
        if p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 then
          (MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ) * MvPolynomial.X p.2.1 * MvPolynomial.X p.2.2
        else 0 := by
    simp [Fintype.sum_prod_type]
  rw [hsum]
  symm
  refine Fintype.sum_equiv e _ _ (fun p => ?_)
  have hm : Monotone (e p) ↔ p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 := by
    constructor
    · intro h
      exact ⟨h (show (0 : Fin 3) ≤ 1 by decide), h (show (1 : Fin 3) ≤ 2 by decide)⟩
    · rintro ⟨h1, h2⟩ a b hab
      fin_cases a <;> fin_cases b <;> simp [e] at hab ⊢
      · exact h1
      · exact le_trans h1 h2
      · exact h2
  by_cases h : p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2
  · rw [if_pos h, if_pos (hm.mpr h)]
    simp [e, Fin.prod_univ_three, mul_assoc]
  · rw [if_neg h, if_neg (mt hm.mp h)]

lemma multiset_swap12 {α : Type*} (a b c : α) : ({a, b, c} : Multiset α) = {b, a, c} :=
  Multiset.cons_swap a b {c}

lemma multiset_swap23 {α : Type*} (a b c : α) : ({a, b, c} : Multiset α) = {a, c, b} := by
  simp only [Multiset.insert_eq_cons]
  congr 1
  exact Multiset.cons_swap b c 0

lemma ofSym_pair_eq (k : ℕ) (a b : Fin k) :
    (Nat.Partition.ofSym (⟨({a, b} : Multiset (Fin k)), rfl⟩ : Sym (Fin k) 2)).parts =
      if a = b then {2} else {1, 1} := by
  by_cases hab : a = b
  · subst hab
    simp only [Nat.Partition.ofSym, ↓reduceIte]
    have hdedup : ({a, a} : Multiset (Fin k)).dedup = {a} := by
      rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (Multiset.mem_singleton_self a)]
      simp
    rw [hdedup]
    simp [Multiset.count_cons_self]
  · simp only [Nat.Partition.ofSym, hab, ↓reduceIte]
    have hdedup : ({a, b} : Multiset (Fin k)).dedup = {a, b} := by
      rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [hab])]
      simp
    rw [hdedup]
    simp [Multiset.count_cons, hab, Ne.symm hab]

lemma ofSym_triple_eq (k : ℕ) (a b c : Fin k) :
    (Nat.Partition.ofSym (⟨({a, b, c} : Multiset (Fin k)), rfl⟩ : Sym (Fin k) 3)).parts =
      if a = b ∧ b = c then {3}
      else if a = b ∨ a = c ∨ b = c then {2, 1}
      else {1, 1, 1} := by
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      simp only [Nat.Partition.ofSym, and_self, ↓reduceIte]
      have hd : ({a, a, a} : Multiset (Fin k)).dedup = {a} := by
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (by simp)]
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (by simp)]
        simp
      rw [hd]
      simp [Multiset.count_cons_self]
    · simp only [Nat.Partition.ofSym, h2, and_false, ↓reduceIte, true_or]
      have hd : ({a, a, c} : Multiset (Fin k)).dedup = {a, c} := by
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (by simp)]
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [h2])]
        simp
      rw [hd]
      simp [Multiset.count_cons, h2, Ne.symm h2]
  · by_cases h2 : a = c
    · subst h2
      simp only [Nat.Partition.ofSym, h1, false_and, ↓reduceIte, true_or, or_true]
      rw [multiset_swap23 a b a]
      have hd : ({a, a, b} : Multiset (Fin k)).dedup = {a, b} := by
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (by simp)]
        rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [h1])]
        simp
      rw [hd]
      simp [Multiset.count_cons, h1, Ne.symm h1]
    · by_cases h3 : b = c
      · subst h3
        simp only [Nat.Partition.ofSym, h1, false_and, ↓reduceIte, or_true]
        have hd : ({a, b, b} : Multiset (Fin k)).dedup = {a, b} := by
          rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [h1])]
          rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_mem (by simp)]
          simp
        rw [hd]
        simp [Multiset.count_cons, h1, Ne.symm h1]
        exact Multiset.cons_swap 1 2 0
      · simp only [Nat.Partition.ofSym, h1, h2, h3, false_and, or_self, ↓reduceIte]
        have hd : ({a, b, c} : Multiset (Fin k)).dedup = {a, b, c} := by
          rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [h1, h2])]
          rw [Multiset.insert_eq_cons, Multiset.dedup_cons_of_notMem (by simp [h3])]
          simp
        rw [hd]
        simp [Multiset.count_cons, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]

lemma msymm_part2 (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part2 = ∑ i : Fin k, MvPolynomial.X i ^ 2 := by
  unfold MvPolynomial.msymm
  let f : Fin k → {a : Sym (Fin k) 2 // Nat.Partition.ofSym a = part2} := fun i =>
    ⟨⟨{i, i}, rfl⟩, Nat.Partition.ext (by rw [ofSym_pair_eq, part2_parts]; simp)⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval : ({i, i} : Multiset (Fin k)) = {j, j} := by
        simpa [f] using congrArg (fun x => x.1.1) hij
      have hi : i ∈ ({j, j} : Multiset (Fin k)) := by rw [← hval]; simp
      simpa using hi
    · rintro ⟨⟨m, hm⟩, hpart⟩
      rcases Multiset.card_eq_two.mp hm with ⟨a, b, rfl⟩
      have hp := congrArg Nat.Partition.parts hpart
      rw [ofSym_pair_eq, part2_parts] at hp
      by_cases hab : a = b
      · subst hab
        exact ⟨a, by apply Subtype.ext; apply Subtype.ext; rfl⟩
      · simp [hab] at hp
        have hc := congrArg Multiset.card hp
        simp at hc
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun i => ?_)
  simp [f, sq]

lemma msymm_part11 (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part11 =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then MvPolynomial.X i * MvPolynomial.X j else 0 := by
  unfold MvPolynomial.msymm
  let f : {p : Fin k × Fin k // p.1 < p.2} → {a : Sym (Fin k) 2 // Nat.Partition.ofSym a = part11} :=
    fun p => ⟨⟨{p.1.1, p.1.2}, rfl⟩,
      Nat.Partition.ext (by rw [ofSym_pair_eq, part11_parts]; simp [ne_of_lt p.2])⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
      dsimp only at hij hij'
      have hval : ({i, j} : Multiset (Fin k)) = {i', j'} := by
        simpa [f] using congrArg (fun x => x.1.1) h
      have hi : i ∈ ({i', j'} : Multiset (Fin k)) := by rw [← hval]; simp
      have hj : j ∈ ({i', j'} : Multiset (Fin k)) := by rw [← hval]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl (ne_of_lt hij)
      · rfl
      · exact absurd (lt_trans hij hij') (lt_irrefl _)
      · exact absurd rfl (ne_of_lt hij)
    · rintro ⟨⟨m, hm⟩, hpart⟩
      rcases Multiset.card_eq_two.mp hm with ⟨a, b, rfl⟩
      have hp := congrArg Nat.Partition.parts hpart
      rw [ofSym_pair_eq, part11_parts] at hp
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨⟨(a, b), hlt⟩, by apply Subtype.ext; apply Subtype.ext; rfl⟩
      · simp at hp
      · refine ⟨⟨(b, a), hgt⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact Multiset.cons_swap b a 0
  have hsum :
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j else 0) =
      ∑ p : {p : Fin k × Fin k // p.1 < p.2},
        (MvPolynomial.X p.1.1 : MvPolynomial (Fin k) ℤ) * MvPolynomial.X p.1.2 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2)
      (fun x => by simp) (fun p => MvPolynomial.X p.1 * MvPolynomial.X p.2)
  rw [hsum]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun p => ?_)
  simp [f]

lemma msymm_part3 (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part3 = ∑ i : Fin k, MvPolynomial.X i ^ 3 := by
  unfold MvPolynomial.msymm
  let f : Fin k → {a : Sym (Fin k) 3 // Nat.Partition.ofSym a = part3} := fun i =>
    ⟨⟨{i, i, i}, rfl⟩, Nat.Partition.ext (by rw [ofSym_triple_eq, part3_parts]; simp)⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hval : ({i, i, i} : Multiset (Fin k)) = {j, j, j} := by
        simpa [f] using congrArg (fun x => x.1.1) hij
      have hi : i ∈ ({j, j, j} : Multiset (Fin k)) := by rw [← hval]; simp
      simpa using hi
    · rintro ⟨⟨m, hm⟩, hpart⟩
      rcases Multiset.card_eq_three.mp hm with ⟨a, b, c, rfl⟩
      have hp := congrArg Nat.Partition.parts hpart
      rw [ofSym_triple_eq, part3_parts] at hp
      by_cases h1 : a = b ∧ b = c
      · rcases h1 with ⟨rfl, rfl⟩
        exact ⟨a, by apply Subtype.ext; apply Subtype.ext; rfl⟩
      · simp [h1] at hp
        split_ifs at hp <;> { have hc := congrArg Multiset.card hp; simp at hc }
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun i => ?_)
  simp [f, pow_three]

lemma msymm_part21 (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part21 =
      ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0 := by
  unfold MvPolynomial.msymm
  let f : {p : Fin k × Fin k // p.1 ≠ p.2} →
      {a : Sym (Fin k) 3 // Nat.Partition.ofSym a = part21} :=
    fun p => ⟨⟨{p.1.1, p.1.1, p.1.2}, rfl⟩,
      Nat.Partition.ext (by rw [ofSym_triple_eq, part21_parts]; simp [p.2])⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨i', j'⟩, hij'⟩ h
      dsimp only at hij hij'
      have hval : ({i, i, j} : Multiset (Fin k)) = {i', i', j'} := by
        simpa [f] using congrArg (fun x => x.1.1) h
      have hc1 := congrArg (Multiset.count i) hval
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc1
      have hi : i = i' := by
        by_contra hne
        split_ifs at hc1 <;> omega
      subst hi
      have hc2 := congrArg (Multiset.count j) hval
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc2
      have hj : j = j' := by
        by_contra hne
        split_ifs at hc2 <;> omega
      subst hj
      rfl
    · rintro ⟨⟨m, hm⟩, hpart⟩
      rcases Multiset.card_eq_three.mp hm with ⟨a, b, c, rfl⟩
      have hp := congrArg Nat.Partition.parts hpart
      rw [ofSym_triple_eq, part21_parts] at hp
      by_cases h1 : a = b ∧ b = c
      · simp [h1] at hp
      · by_cases h2 : a = b ∨ a = c ∨ b = c
        · rcases h2 with rfl | rfl | rfl
          · have hne : a ≠ c := fun h => h1 ⟨rfl, h⟩
            exact ⟨⟨(a, c), hne⟩, by apply Subtype.ext; apply Subtype.ext; rfl⟩
          · have hne : a ≠ b := fun h => h1 ⟨h, h.symm⟩
            refine ⟨⟨(a, b), hne⟩, ?_⟩
            apply Subtype.ext; apply Subtype.ext
            exact multiset_swap23 a a b
          · have hne : b ≠ a := fun h => h1 ⟨h.symm, rfl⟩
            refine ⟨⟨(b, a), hne⟩, ?_⟩
            apply Subtype.ext; apply Subtype.ext
            exact (multiset_swap23 b b a).trans (multiset_swap12 b a b)
        · simp [h1, h2] at hp
          have hc := congrArg Multiset.card hp; simp at hc
  have hsum :
      (∑ i : Fin k, ∑ j : Fin k,
        if i ≠ j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X j else 0) =
      ∑ p : {p : Fin k × Fin k // p.1 ≠ p.2},
        (MvPolynomial.X p.1.1 : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X p.1.2 := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2)
      (fun x => by simp) (fun p => MvPolynomial.X p.1 ^ 2 * MvPolynomial.X p.2)
  rw [hsum]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun p => ?_)
  simp [f, sq, mul_assoc]

lemma msymm_part111 (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part111 =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i < j ∧ j < l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0 := by
  unfold MvPolynomial.msymm
  let f : {p : Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2} →
      {a : Sym (Fin k) 3 // Nat.Partition.ofSym a = part111} :=
    fun p => ⟨⟨{p.1.1, p.1.2.1, p.1.2.2}, rfl⟩, Nat.Partition.ext (by
      rw [ofSym_triple_eq, part111_parts]
      have h12 : p.1.1 ≠ p.1.2.1 := ne_of_lt p.2.1
      have h23 : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2.2
      have h13 : p.1.1 ≠ p.1.2.2 := ne_of_lt (lt_trans p.2.1 p.2.2)
      simp [h12, h13, h23])⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, j, l⟩, hij, hjl⟩ ⟨⟨i', j', l'⟩, hij', hjl'⟩ h
      dsimp only at hij hjl hij' hjl'
      have hval : ({i, j, l} : Multiset (Fin k)) = {i', j', l'} := by
        simpa [f] using congrArg (fun x => x.1.1) h
      have hi : i ∈ ({i', j', l'} : Multiset (Fin k)) := by rw [← hval]; simp
      have hj : j ∈ ({i', j', l'} : Multiset (Fin k)) := by rw [← hval]; simp
      have hl : l ∈ ({i', j', l'} : Multiset (Fin k)) := by rw [← hval]; simp
      have hi' : i' ∈ ({i, j, l} : Multiset (Fin k)) := by rw [hval]; simp
      have hj' : j' ∈ ({i, j, l} : Multiset (Fin k)) := by rw [hval]; simp
      have hl' : l' ∈ ({i, j, l} : Multiset (Fin k)) := by rw [hval]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi hj hl hi' hj' hl'
      simp only [Fin.ext_iff, Fin.lt_def] at hij hjl hij' hjl' hi hj hl hi' hj' hl'
      have e1 : i = i' := Fin.ext (by omega)
      have e2 : j = j' := Fin.ext (by omega)
      have e3 : l = l' := Fin.ext (by omega)
      subst e1 e2 e3
      rfl
    · rintro ⟨⟨m, hm⟩, hpart⟩
      rcases Multiset.card_eq_three.mp hm with ⟨a, b, c, rfl⟩
      have hp := congrArg Nat.Partition.parts hpart
      rw [ofSym_triple_eq, part111_parts] at hp
      have hab : a ≠ b := by
        intro h; subst h; simp at hp
        split_ifs at hp <;> { have hc := congrArg Multiset.card hp; simp at hc }
      have hac : a ≠ c := by
        intro h; subst h; simp [hab] at hp
        have hc := congrArg Multiset.card hp; simp at hc
      have hbc : b ≠ c := by
        intro h; subst h; simp [hab] at hp
        have hc := congrArg Multiset.card hp; simp at hc
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
        rcases lt_or_gt_of_ne hac with h2 | h2 <;>
        rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨⟨(a, b, c), h1, h3⟩, by apply Subtype.ext; apply Subtype.ext; rfl⟩
      · refine ⟨⟨(a, c, b), h2, h3⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact multiset_swap23 a c b
      · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
      · refine ⟨⟨(c, a, b), h2, h1⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact (multiset_swap12 c a b).trans (multiset_swap23 a c b)
      · refine ⟨⟨(b, a, c), h1, h2⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext; exact multiset_swap12 b a c
      · exact absurd (lt_trans h3 h1) (not_lt.mpr (le_of_lt h2))
      · refine ⟨⟨(b, c, a), h3, h2⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact (multiset_swap23 b c a).trans (multiset_swap12 b a c)
      · refine ⟨⟨(c, b, a), h3, h1⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact (multiset_swap12 c b a).trans ((multiset_swap23 b c a).trans (multiset_swap12 b a c))
  have hsum :
      (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i < j ∧ j < l then
          (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j * MvPolynomial.X l
        else 0) =
      ∑ p : {p : Fin k × Fin k × Fin k // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
        (MvPolynomial.X p.1.1 : MvPolynomial (Fin k) ℤ) * MvPolynomial.X p.1.2.1 *
          MvPolynomial.X p.1.2.2 := by
    have h1 :
        (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          if i < j ∧ j < l then
            (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j * MvPolynomial.X l
          else 0) =
        ∑ p : Fin k × Fin k × Fin k,
          if p.1 < p.2.1 ∧ p.2.1 < p.2.2 then
            (MvPolynomial.X p.1 : MvPolynomial (Fin k) ℤ) * MvPolynomial.X p.2.1 *
              MvPolynomial.X p.2.2
          else 0 := by
      simp [Fintype.sum_prod_type]
    rw [h1, ← Finset.sum_filter]
    exact Finset.sum_subtype
      (Finset.univ.filter fun p : Fin k × Fin k × Fin k => p.1 < p.2.1 ∧ p.2.1 < p.2.2)
      (fun x => by simp)
      (fun p => MvPolynomial.X p.1 * MvPolynomial.X p.2.1 * MvPolynomial.X p.2.2)
  rw [hsum]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective f hf) _ _ (fun p => ?_)
  simp [f, mul_assoc]

/-! ### Transition equations between `completeHomogeneous` and `msymm` -/

lemma h2_eq (k : ℕ) :
    completeHomogeneous k 2 =
      MvPolynomial.msymm (Fin k) ℤ part2 + MvPolynomial.msymm (Fin k) ℤ part11 := by
  rw [completeHomogeneous_two, msymm_part2, msymm_part11, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsplit : ∀ j : Fin k,
      (if i ≤ j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j else 0) =
      (if i = j then MvPolynomial.X i ^ 2 else 0) +
      (if i < j then MvPolynomial.X i * MvPolynomial.X j else 0) := by
    intro j
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [if_pos (le_of_lt hlt), if_neg (ne_of_lt hlt), if_pos hlt, zero_add]
    · subst heq
      rw [if_pos le_rfl, if_pos rfl, if_neg (lt_irrefl i), add_zero, sq]
    · rw [if_neg (not_le_of_gt hgt), if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), add_zero]
  have hrew : (∑ j : Fin k, if i ≤ j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j else 0) =
      ∑ j : Fin k,
        ((if i = j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 else 0) +
         (if i < j then MvPolynomial.X i * MvPolynomial.X j else 0)) :=
    Finset.sum_congr rfl fun j _ => hsplit j
  rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

lemma h1_sq_eq (k : ℕ) :
    completeHomogeneous k 1 * completeHomogeneous k 1 =
      MvPolynomial.msymm (Fin k) ℤ part2 + 2 * MvPolynomial.msymm (Fin k) ℤ part11 := by
  rw [completeHomogeneous_one, msymm_part2, msymm_part11, Finset.sum_mul_sum]
  have hsplit : ∀ i j : Fin k,
      (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j =
      (if i = j then MvPolynomial.X i ^ 2 else 0) +
      (if i < j then MvPolynomial.X i * MvPolynomial.X j else 0) +
      (if j < i then MvPolynomial.X i * MvPolynomial.X j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt), zero_add, add_zero]
    · subst heq
      rw [if_pos rfl, if_neg (lt_irrefl i), add_zero, add_zero, sq]
    · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt, add_zero, zero_add]
  have hrew : (∑ i : Fin k, ∑ j : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j) =
      ∑ i : Fin k, ∑ j : Fin k,
        ((if i = j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 else 0) +
         (if i < j then MvPolynomial.X i * MvPolynomial.X j else 0) +
         (if j < i then MvPolynomial.X i * MvPolynomial.X j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
  rw [hrew]
  simp_rw [Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin k, ∑ j : Fin k,
      if i = j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 else 0) =
      ∑ i : Fin k, MvPolynomial.X i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
  have hswap : (∑ i : Fin k, ∑ j : Fin k,
      if j < i then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then MvPolynomial.X i * MvPolynomial.X j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs <;> ring
  rw [hdiag, hswap]
  ring

lemma h3_eq (k : ℕ) :
    completeHomogeneous k 3 =
      MvPolynomial.msymm (Fin k) ℤ part3 +
        MvPolynomial.msymm (Fin k) ℤ part21 +
        MvPolynomial.msymm (Fin k) ℤ part111 := by
  rw [completeHomogeneous_three, msymm_part3, msymm_part21, msymm_part111]
  have hsplit : ∀ i j l : Fin k,
      (if i ≤ j ∧ j ≤ l then
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j * MvPolynomial.X l else 0) =
      (if i = j ∧ j = l then MvPolynomial.X i ^ 3 else 0) +
      (if i = j ∧ j < l then MvPolynomial.X i ^ 2 * MvPolynomial.X l else 0) +
      (if i < j ∧ j = l then MvPolynomial.X j ^ 2 * MvPolynomial.X i else 0) +
      (if i < j ∧ j < l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0) := by
    intro i j l
    rcases lt_trichotomy i j with h1 | h1 | h1
    · rcases lt_trichotomy j l with h2 | h2 | h2
      · rw [if_pos ⟨le_of_lt h1, le_of_lt h2⟩, if_neg (fun h => ne_of_lt h1 h.1),
          if_neg (fun h => ne_of_lt h1 h.1), if_neg (fun h => ne_of_lt h2 h.2),
          if_pos ⟨h1, h2⟩]
        ring
      · subst h2
        rw [if_pos ⟨le_of_lt h1, le_rfl⟩, if_neg (fun h => ne_of_lt h1 h.1),
          if_neg (fun h => ne_of_lt h1 h.1), if_pos ⟨h1, rfl⟩,
          if_neg (fun h => lt_irrefl j h.2)]
        ring
      · rw [if_neg (fun h => not_le_of_gt h2 h.2), if_neg (fun h => ne_of_lt h1 h.1),
          if_neg (fun h => ne_of_lt h1 h.1), if_neg (fun h => ne_of_gt h2 h.2),
          if_neg (fun h => not_lt_of_gt h2 h.2)]
        ring
    · subst h1
      rcases lt_trichotomy i l with h2 | h2 | h2
      · rw [if_pos ⟨le_rfl, le_of_lt h2⟩, if_neg (fun h => ne_of_lt h2 h.2),
          if_pos ⟨rfl, h2⟩, if_neg (fun h => lt_irrefl i h.1),
          if_neg (fun h => lt_irrefl i h.1)]
        ring
      · subst h2
        rw [if_pos ⟨le_rfl, le_rfl⟩, if_pos ⟨rfl, rfl⟩,
          if_neg (fun h => lt_irrefl i h.2), if_neg (fun h => lt_irrefl i h.1),
          if_neg (fun h => lt_irrefl i h.1)]
        ring
      · rw [if_neg (fun h => not_le_of_gt h2 h.2), if_neg (fun h => ne_of_gt h2 h.2),
          if_neg (fun h => not_lt_of_gt h2 h.2), if_neg (fun h => lt_irrefl i h.1),
          if_neg (fun h => lt_irrefl i h.1)]
        ring
    · rw [if_neg (fun h => not_le_of_gt h1 h.1), if_neg (fun h => ne_of_gt h1 h.1),
        if_neg (fun h => ne_of_gt h1 h.1), if_neg (fun h => not_lt_of_gt h1 h.1),
        if_neg (fun h => not_lt_of_gt h1 h.1)]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have t1 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i = j ∧ j = l then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 3 else 0) =
      ∑ i : Fin k, MvPolynomial.X i ^ 3 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp only [true_and]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have t2 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i = j ∧ j < l then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X l else 0) =
      ∑ i : Fin k, ∑ l : Fin k, if i < l then MvPolynomial.X i ^ 2 * MvPolynomial.X l else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have t3 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i < j ∧ j = l then (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X i else 0) =
      ∑ j : Fin k, ∑ i : Fin k, if i < j then MvPolynomial.X j ^ 2 * MvPolynomial.X i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  have t23 :
      (∑ i : Fin k, ∑ l : Fin k,
        if i < l then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X l else 0) +
      (∑ j : Fin k, ∑ i : Fin k,
        if i < j then (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X i else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), if_pos (ne_of_lt hlt), add_zero]
    · subst heq
      rw [if_neg (lt_irrefl i), if_neg (not_not.mpr rfl), add_zero]
    · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, if_pos (ne_of_gt hgt), zero_add]
  rw [t1, t2, t3, ← t23]
  ring

lemma m2_mul_h1_eq (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part2 * completeHomogeneous k 1 =
      MvPolynomial.msymm (Fin k) ℤ part3 + MvPolynomial.msymm (Fin k) ℤ part21 := by
  rw [msymm_part2, completeHomogeneous_one, msymm_part3, msymm_part21, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hsplit : ∀ j : Fin k,
      (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X j =
      (if i = j then MvPolynomial.X i ^ 3 else 0) +
      (if i ≠ j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0) := by
    intro j
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_neg (not_not.mpr rfl), add_zero]; ring
    · rw [if_neg h, if_pos h, zero_add]
  have hrew : (∑ j : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X j) =
      ∑ j : Fin k,
        ((if i = j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 3 else 0) +
         (if i ≠ j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0)) :=
    Finset.sum_congr rfl fun j _ => hsplit j
  rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]

lemma m11_mul_h1_eq (k : ℕ) :
    MvPolynomial.msymm (Fin k) ℤ part11 * completeHomogeneous k 1 =
      MvPolynomial.msymm (Fin k) ℤ part21 + 3 * MvPolynomial.msymm (Fin k) ℤ part111 := by
  rw [msymm_part11, completeHomogeneous_one, msymm_part21, msymm_part111]
  have hmul :
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j else 0) *
      (∑ l : Fin k, MvPolynomial.X l) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i < j then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs <;> ring
  rw [hmul]
  have hsplit : ∀ i j l : Fin k,
      (if i < j then
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X j * MvPolynomial.X l else 0) =
      (if i < j ∧ l = i then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0) +
      (if i < j ∧ l = j then MvPolynomial.X j ^ 2 * MvPolynomial.X i else 0) +
      (if l < i ∧ i < j then MvPolynomial.X l * MvPolynomial.X i * MvPolynomial.X j else 0) +
      (if i < l ∧ l < j then MvPolynomial.X i * MvPolynomial.X l * MvPolynomial.X j else 0) +
      (if i < j ∧ j < l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0) := by
    intro i j l
    by_cases hij : i < j
    · rcases lt_trichotomy l i with hli | hli | hil
      · have hlj : l < j := lt_trans hli hij
        rw [if_pos hij, if_neg (fun h => ne_of_lt hli h.2), if_neg (fun h => ne_of_lt hlj h.2),
          if_pos ⟨hli, hij⟩, if_neg (fun h => not_lt_of_gt hli h.1),
          if_neg (fun h => not_lt_of_gt hlj h.2)]
        ring
      · subst hli
        have h2 : ¬ (l < j ∧ l = j) := fun h => ne_of_lt h.1 h.2
        have h3 : ¬ (l < l ∧ l < j) := fun h => lt_irrefl l h.1
        have h4 : ¬ (l < j ∧ j < l) := fun h => not_lt_of_gt h.1 h.2
        rw [if_pos hij, if_pos ⟨hij, rfl⟩, if_neg h2, if_neg h3, if_neg h4]
        ring
      · rcases lt_trichotomy l j with hlj | hlj | hjl
        · rw [if_pos hij, if_neg (fun h => ne_of_gt hil h.2), if_neg (fun h => ne_of_lt hlj h.2),
            if_neg (fun h => not_lt_of_gt hil h.1), if_pos ⟨hil, hlj⟩,
            if_neg (fun h => not_lt_of_gt hlj h.2)]
          ring
        · subst hlj
          have h1 : ¬ (i < l ∧ l = i) := fun h => ne_of_lt h.1 h.2.symm
          have h3 : ¬ (l < i ∧ i < l) := fun h => not_lt_of_gt h.2 h.1
          have h4 : ¬ (i < l ∧ l < l) := fun h => lt_irrefl l h.2
          rw [if_pos hij, if_neg h1, if_pos ⟨hij, rfl⟩, if_neg h3, if_neg h4]
          ring
        · rw [if_pos hij, if_neg (fun h => ne_of_gt hil h.2), if_neg (fun h => ne_of_gt hjl h.2),
            if_neg (fun h => not_lt_of_gt hil h.1), if_neg (fun h => not_lt_of_gt hjl h.2),
            if_pos ⟨hij, hjl⟩]
          ring
    · rw [if_neg hij, if_neg (fun h => hij h.1), if_neg (fun h => hij h.1),
        if_neg (fun h => hij h.2), if_neg (fun h => hij (lt_trans h.1 h.2)),
        if_neg (fun h => hij h.1)]
      ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i < j ∧ l = i then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X j else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i < j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0 := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  have s2 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i < j ∧ l = j then (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X i else 0) =
      ∑ j : Fin k, ∑ i : Fin k, if i < j then MvPolynomial.X j ^ 2 * MvPolynomial.X i else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · simp
  have s12 :
      (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X j else 0) +
      (∑ j : Fin k, ∑ i : Fin k,
        if i < j then (MvPolynomial.X j : MvPolynomial (Fin k) ℤ) ^ 2 * MvPolynomial.X i else 0) =
      ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then MvPolynomial.X i ^ 2 * MvPolynomial.X j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with hlt | heq | hgt
    · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), if_pos (ne_of_lt hlt), add_zero]
    · subst heq
      rw [if_neg (lt_irrefl i), if_neg (not_not.mpr rfl), add_zero]
    · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, if_pos (ne_of_gt hgt), zero_add]
  have s3 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if l < i ∧ i < j then
        (MvPolynomial.X l : MvPolynomial (Fin k) ℤ) * MvPolynomial.X i * MvPolynomial.X j
      else 0) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i < j ∧ j < l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0 := by
    calc
      (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          if l < i ∧ i < j then
            (MvPolynomial.X l : MvPolynomial (Fin k) ℤ) * MvPolynomial.X i * MvPolynomial.X j
          else 0)
        = ∑ i : Fin k, ∑ l : Fin k, ∑ j : Fin k,
          if l < i ∧ i < j then MvPolynomial.X l * MvPolynomial.X i * MvPolynomial.X j else 0 := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ l : Fin k, ∑ i : Fin k, ∑ j : Fin k,
          if l < i ∧ i < j then MvPolynomial.X l * MvPolynomial.X i * MvPolynomial.X j else 0 :=
            Finset.sum_comm
  have s4 : (∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
      if i < l ∧ l < j then
        (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) * MvPolynomial.X l * MvPolynomial.X j
      else 0) =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        if i < j ∧ j < l then MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X l else 0 := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [s1, s2, s3, s4, ← s12]
  ring

lemma h2_mul_h1_eq (k : ℕ) :
    completeHomogeneous k 2 * completeHomogeneous k 1 =
      MvPolynomial.msymm (Fin k) ℤ part3 +
        2 * MvPolynomial.msymm (Fin k) ℤ part21 +
        3 * MvPolynomial.msymm (Fin k) ℤ part111 := by
  rw [h2_eq, add_mul, m2_mul_h1_eq, m11_mul_h1_eq]
  ring

lemma h1_cube_eq (k : ℕ) :
    completeHomogeneous k 1 * (completeHomogeneous k 1 * completeHomogeneous k 1) =
      MvPolynomial.msymm (Fin k) ℤ part3 +
        3 * MvPolynomial.msymm (Fin k) ℤ part21 +
        6 * MvPolynomial.msymm (Fin k) ℤ part111 := by
  rw [← mul_assoc, h1_sq_eq, add_mul, mul_assoc, m2_mul_h1_eq, m11_mul_h1_eq]
  ring

/-! ### Case `n = 0` -/

lemma case_n0 :
    ∃ (R K : PolynomialFamily 0) (reduced : Perm 0 → AdjacentWord 0),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
        ∀ shape : Nat.Partition 0, ∃ weights : Nat.Partition 0 →₀ ℤ,
          MonomialWeights shape weights ∧
            ∀ w : Perm 0, PositiveUnimodalSupport (monomialEvaluation K reduced weights w) := by
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ => [], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro u v h
      exfalso
      exact h (fun i => Fin.elim0 i)
    · intro _ _ i
      exact Fin.elim0 i
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro u v h
      exfalso
      exact h (fun i => Fin.elim0 i)
    · intro u v _ hne
      exfalso
      exact hne (Equiv.ext fun i => Fin.elim0 i)
  · intro w
    refine ⟨by simp, ?_, ?_⟩
    · exact Equiv.ext fun i => Fin.elim0 i
    · rw [inversionCount_eq_C]
      simp [invCountC]
  · intro shape
    rw [eq_part0 shape]
    refine ⟨Finsupp.single part0 1, ?_, ?_⟩
    · intro k
      rw [Finsupp.sum_single_index (by simp), part0_parts]
      simp [part0]
    · intro w
      have heval : monomialEvaluation (fun _ _ => 1) (fun _ => []) (Finsupp.single part0 1) w = 1 := by
        unfold monomialEvaluation
        rw [Fintype.sum_subsingleton _ (1 : Perm 0)]
        rw [Finsupp.sum_single_index (by simp)]
        have htr : inducedTrivialTrace part0 [] = 1 := by
          unfold inducedTrivialTrace
          rw [Fintype.sum_subsingleton _ (Fin.elim0 : ColorWord 0)]
          have hw : HasWeight part0 (Fin.elim0 : ColorWord 0) := fun i => Fin.elim0 i
          simp [hw]
        simp [htr]
      rw [heval]
      exact posUnimodal_one

/-! ### Case `n = 1` -/

lemma case_n1 :
    ∃ (R K : PolynomialFamily 1) (reduced : Perm 1 → AdjacentWord 1),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
        ∀ shape : Nat.Partition 1, ∃ weights : Nat.Partition 1 →₀ ℤ,
          MonomialWeights shape weights ∧
            ∀ w : Perm 1, PositiveUnimodalSupport (monomialEvaluation K reduced weights w) := by
  have hperm_eq : ∀ u v : Perm 1, u = v := fun u v =>
    Equiv.ext fun x => Subsingleton.elim (u x) (v x)
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ => [], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro u v h
      exfalso
      rw [hperm_eq u v] at h
      exact h (fun _ _ => le_rfl)
    · intro _ _ i j hij
      omega
  · refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro u v h
      exfalso
      rw [hperm_eq u v] at h
      exact h (fun _ _ => le_rfl)
    · intro u v _ hne
      exact absurd (hperm_eq u v) hne
  · intro w
    refine ⟨by simp, ?_, ?_⟩
    · exact hperm_eq _ w
    · rw [inversionCount_eq_C, invCountC, Fin.sum_univ_one, Fin.sum_univ_one]
      simp
  · intro shape
    rw [eq_part1 shape]
    refine ⟨Finsupp.single part1 1, ?_, ?_⟩
    · intro k
      rw [Finsupp.sum_single_index (by simp), part1_parts]
      simp [part1, completeHomogeneous_one]
    · intro w
      have heval : monomialEvaluation (fun _ _ => 1) (fun _ => []) (Finsupp.single part1 1) w = 1 := by
        unfold monomialEvaluation
        have : Subsingleton (Perm 1) := ⟨hperm_eq⟩
        rw [Fintype.sum_subsingleton _ (1 : Perm 1)]
        rw [Finsupp.sum_single_index (by simp)]
        have htr : inducedTrivialTrace part1 [] = 1 := by
          unfold inducedTrivialTrace
          rw [Fintype.sum_subsingleton _ (fun _ : Fin 1 => (0 : Fin 1))]
          have hsort : part1.parts.sort (· ≥ ·) = [1] := by
            rw [part1_parts]
            exact multiset_sort_ge_eq [1] (by decide)
          have hw : HasWeight part1 (fun _ : Fin 1 => (0 : Fin 1)) := by
            intro i
            fin_cases i
            rw [hsort]
            simp
          simp [hw]
        simp [htr]
      rw [heval]
      exact posUnimodal_one

/-! ### Case `n = 2` -/

def p2_e : Perm 2 := 1
def p2_s : Perm 2 := Equiv.swap 0 1

lemma p2_e_ne_s : p2_e ≠ p2_s := by
  intro h
  have := Equiv.congr_fun h 0
  simp [p2_e, p2_s] at this

lemma perm2_cases (w : Perm 2) : w = p2_e ∨ w = p2_s := by
  generalize h0 : w 0 = a0
  generalize h1 : w 1 = a1
  fin_cases a0 <;> fin_cases a1
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · left; ext x; fin_cases x <;> simp [p2_e, h0, h1]
  · right; ext x; fin_cases x <;> simp [p2_s, h0, h1]
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)

lemma sum_perm2 {M : Type*} [AddCommMonoid M] (f : Perm 2 → M) :
    ∑ w : Perm 2, f w = f p2_e + f p2_s := by
  have huniv : (Finset.univ : Finset (Perm 2)) = {p2_e, p2_s} := by
    ext w
    simp [perm2_cases w]
  rw [huniv, Finset.sum_pair p2_e_ne_s]

lemma p2_e_mul_s : p2_e * p2_s = p2_s := one_mul _
lemma p2_s_mul_s : p2_s * p2_s = p2_e := by ext x; fin_cases x <;> decide

lemma inv_p2_e : inversionCount p2_e = 0 := by rw [inversionCount_eq_C]; decide
lemma inv_p2_s : inversionCount p2_s = 1 := by rw [inversionCount_eq_C]; decide

lemma bruhatLE2_iff (u v : Perm 2) : BruhatLE u v ↔ ¬ (u = p2_s ∧ v = p2_e) := by
  rw [bruhatLE_iff_C]
  rcases perm2_cases u with rfl | rfl <;> rcases perm2_cases v with rfl | rfl
  · simp [p2_e_ne_s]
  · simp [p2_e_ne_s]; decide
  · simp; decide
  · simp [p2_e_ne_s.symm]

noncomputable def R2 (u v : Perm 2) : Polynomial ℤ :=
  if u = v then 1 else if u = p2_e ∧ v = p2_s then Polynomial.X - 1 else 0

noncomputable def K2 (u v : Perm 2) : Polynomial ℤ :=
  if u = p2_s ∧ v = p2_e then 0 else 1

def red2 (w : Perm 2) : AdjacentWord 2 :=
  if w = p2_e then [] else [(0, 1)]

lemma R2_spec : RPolynomials R2 := by
  refine ⟨fun u => by simp [R2], ?_, ?_⟩
  · intro u v h
    rw [bruhatLE2_iff] at h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp [R2, p2_e_ne_s.symm]
  · intro u v i j hij
    dsimp only
    intro hdesc
    have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
    have hj : j = 1 := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
    subst hi hj
    change inversionCount (v * p2_s) < inversionCount v at hdesc
    rcases perm2_cases v with rfl | rfl
    · simp [p2_e_mul_s, inv_p2_e, inv_p2_s] at hdesc
    · rcases perm2_cases u with rfl | rfl
      · change R2 p2_e p2_s =
          if inversionCount (p2_e * p2_s) < inversionCount p2_e then R2 (p2_e * p2_s) (p2_s * p2_s)
          else Polynomial.X * R2 (p2_e * p2_s) (p2_s * p2_s) +
            (Polynomial.X - 1) * R2 p2_e (p2_s * p2_s)
        simp [p2_e_mul_s, p2_s_mul_s, inv_p2_e, inv_p2_s, R2, p2_e_ne_s, p2_e_ne_s.symm]
      · change R2 p2_s p2_s =
          if inversionCount (p2_s * p2_s) < inversionCount p2_s then R2 (p2_s * p2_s) (p2_s * p2_s)
          else Polynomial.X * R2 (p2_s * p2_s) (p2_s * p2_s) +
            (Polynomial.X - 1) * R2 p2_s (p2_s * p2_s)
        simp [p2_s_mul_s, inv_p2_e, inv_p2_s, R2]

lemma K2_spec : KLPolynomials R2 K2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    rcases perm2_cases u with rfl | rfl <;> simp [K2, p2_e_ne_s, p2_e_ne_s.symm]
  · intro u v h
    rw [bruhatLE2_iff] at h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    simp [K2]
  · intro u v hle hne
    rw [bruhatLE2_iff] at hle
    rcases perm2_cases u with rfl | rfl <;> rcases perm2_cases v with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨?_, ?_⟩
      · simp [K2, p2_e_ne_s, inv_p2_e, inv_p2_s]
      · simp only [inv_p2_e, inv_p2_s, Nat.sub_zero, K2, p2_e_ne_s, ↓reduceIte,
          reverseAt_one, pow_one, sum_perm2, R2, true_and, p2_e_ne_s.symm, and_false]
        ring
    · exact absurd ⟨rfl, rfl⟩ hle
    · exact absurd rfl hne

lemma red2_spec (w : Perm 2) : ReducedExpression w (red2 w) := by
  rcases perm2_cases w with rfl | rfl
  · refine ⟨by simp [red2], by simp [red2, p2_e], by simp [red2, inv_p2_e]⟩
  · have hred : red2 p2_s = [(0, 1)] := by simp [red2, p2_e_ne_s.symm]
    rw [hred]
    exact ⟨by decide, by simp [p2_s], by simp [inv_p2_s]⟩

lemma part2_sort : part2.parts.sort (· ≥ ·) = [2] := by
  rw [part2_parts]
  exact multiset_sort_ge_eq [2] (by decide)

lemma part11_sort : part11.parts.sort (· ≥ ·) = [1, 1] := by
  rw [part11_parts]
  exact multiset_sort_ge_eq [1, 1] (by decide)

lemma hasWeight_part2_iff (w : ColorWord 2) :
    HasWeight part2 w ↔ w = ![0, 0] := by
  unfold HasWeight
  simp_rw [card_color_eq, part2_sort]
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  generalize w 0 = a0
  generalize w 1 = a1
  fin_cases a0 <;> fin_cases a1 <;> decide

lemma hasWeight_part11_iff (w : ColorWord 2) :
    HasWeight part11 w ↔ w = ![0, 1] ∨ w = ![1, 0] := by
  unfold HasWeight
  simp_rw [card_color_eq, part11_sort]
  have hw : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [hw]
  generalize w 0 = a0
  generalize w 1 = a1
  fin_cases a0 <;> fin_cases a1 <;> decide

lemma trace_part2_e : inducedTrivialTrace part2 (red2 p2_e) = 1 := by
  rw [inducedTrivialTrace_eq_sum_finset part2 (red2 p2_e) {![0, 0]}
    (fun w => by simp [hasWeight_part2_iff])]
  simp [red2, heckeEval]

lemma trace_part2_s : inducedTrivialTrace part2 (red2 p2_s) = Polynomial.X := by
  rw [inducedTrivialTrace_eq_sum_finset part2 (red2 p2_s) {![0, 0]}
    (fun w => by simp [hasWeight_part2_iff])]
  simp [red2, p2_e_ne_s.symm, heckeEval]

lemma trace_part11_e : inducedTrivialTrace part11 (red2 p2_e) = 2 := by
  have hne : (![0, 1] : ColorWord 2) ≠ ![1, 0] := by decide
  rw [inducedTrivialTrace_eq_sum_finset part11 (red2 p2_e) {![0, 1], ![1, 0]}
    (fun w => by simp [hasWeight_part11_iff])]
  rw [Finset.sum_pair hne]
  simp [red2, heckeEval]
  ring

lemma trace_part11_s : inducedTrivialTrace part11 (red2 p2_s) = Polynomial.X - 1 := by
  have hne : (![0, 1] : ColorWord 2) ≠ ![1, 0] := by decide
  rw [inducedTrivialTrace_eq_sum_finset part11 (red2 p2_s) {![0, 1], ![1, 0]}
    (fun w => by simp [hasWeight_part11_iff])]
  rw [Finset.sum_pair hne]
  simp [red2, p2_e_ne_s.symm, heckeEval, hne, hne.symm]

lemma eval_weights2 (a b : ℤ) (steps : AdjacentWord 2) :
    (Finsupp.single part2 a + Finsupp.single part11 b).sum
      (fun part c => Polynomial.C c * inducedTrivialTrace part steps) =
    Polynomial.C a * inducedTrivialTrace part2 steps +
      Polynomial.C b * inducedTrivialTrace part11 steps :=
  finsupp_sum_pair part2 part11 a b _ (by intro; simp) (by intros; simp [add_mul])

lemma case_n2 :
    ∃ (R K : PolynomialFamily 2) (reduced : Perm 2 → AdjacentWord 2),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
        ∀ shape : Nat.Partition 2, ∃ weights : Nat.Partition 2 →₀ ℤ,
          MonomialWeights shape weights ∧
            ∀ w : Perm 2, PositiveUnimodalSupport (monomialEvaluation K reduced weights w) := by
  refine ⟨R2, K2, red2, R2_spec, K2_spec, red2_spec, ?_⟩
  intro shape
  rcases eq_part2_or_part11 shape with rfl | rfl
  · refine ⟨Finsupp.single part2 2 + Finsupp.single part11 (-1), ?_, ?_⟩
    · intro k
      rw [finsupp_sum_pair part2 part11 2 (-1) _ (by intro; simp) (by intros; simp [add_mul]),
        part2_parts, part11_parts]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons, map_ofNat, map_neg, map_one]
      rw [h2_eq, h1_sq_eq]
      ring
    · intro w
      unfold monomialEvaluation
      rw [sum_perm2]
      simp only [eval_weights2, trace_part2_e, trace_part2_s, trace_part11_e, trace_part11_s]
      rcases perm2_cases w with rfl | rfl
      · have h0 :
            K2 p2_e p2_e * (Polynomial.C 2 * 1 + Polynomial.C (-1) * 2) +
              K2 p2_s p2_e * (Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) * (Polynomial.X - 1)) = 0 := by
          simp [K2, p2_e_ne_s]
          try ring
        rw [h0]; exact posUnimodal_zero
      · have h1 :
            K2 p2_e p2_s * (Polynomial.C 2 * 1 + Polynomial.C (-1) * 2) +
              K2 p2_s p2_s * (Polynomial.C 2 * Polynomial.X + Polynomial.C (-1) * (Polynomial.X - 1)) =
            1 + Polynomial.X := by
          simp [K2, p2_e_ne_s, p2_e_ne_s.symm]; ring
        rw [h1]; exact posUnimodal_one_add_X
  · refine ⟨Finsupp.single part2 (-1) + Finsupp.single part11 1, ?_, ?_⟩
    · intro k
      rw [finsupp_sum_pair part2 part11 (-1) 1 _ (by intro; simp) (by intros; simp [add_mul]),
        part2_parts, part11_parts]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons, map_neg, map_one]
      rw [h2_eq, h1_sq_eq]
      ring
    · intro w
      unfold monomialEvaluation
      rw [sum_perm2]
      simp only [eval_weights2, trace_part2_e, trace_part2_s, trace_part11_e, trace_part11_s]
      rcases perm2_cases w with rfl | rfl
      · have h0 :
            K2 p2_e p2_e * (Polynomial.C (-1) * 1 + Polynomial.C 1 * 2) +
              K2 p2_s p2_e * (Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 * (Polynomial.X - 1)) = 1 := by
          simp [K2, p2_e_ne_s]; ring
        rw [h0]; exact posUnimodal_one
      · have h1 :
            K2 p2_e p2_s * (Polynomial.C (-1) * 1 + Polynomial.C 1 * 2) +
              K2 p2_s p2_s * (Polynomial.C (-1) * Polynomial.X + Polynomial.C 1 * (Polynomial.X - 1)) = 0 := by
          simp [K2, p2_e_ne_s, p2_e_ne_s.symm]; ring
        rw [h1]; exact posUnimodal_zero

/-! ### Case `n = 3` -/

def p3_e : Perm 3 := 1
def p3_s0 : Perm 3 := Equiv.swap 0 1
def p3_s1 : Perm 3 := Equiv.swap 1 2
def p3_s01 : Perm 3 := p3_s0 * p3_s1
def p3_s10 : Perm 3 := p3_s1 * p3_s0
def p3_w0 : Perm 3 := p3_s0 * p3_s1 * p3_s0

lemma perm3_cases (w : Perm 3) :
    w = p3_e ∨ w = p3_s0 ∨ w = p3_s1 ∨ w = p3_s01 ∨ w = p3_s10 ∨ w = p3_w0 := by
  generalize h0 : w 0 = a0
  generalize h1 : w 1 = a1
  generalize h2 : w 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · left; ext x; fin_cases x <;> (simp [p3_e, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · right; right; left; ext x; fin_cases x <;> (simp [p3_s1, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · right; left; ext x; fin_cases x <;> (simp [p3_s0, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · right; right; right; left; ext x; fin_cases x <;> (simp [p3_s01, p3_s0, p3_s1, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · right; right; right; right; left; ext x; fin_cases x <;> (simp [p3_s10, p3_s0, p3_s1, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · right; right; right; right; right; ext x; fin_cases x <;> (simp [p3_w0, p3_s0, p3_s1, h0, h1, h2]; try decide)
  · exact absurd (w.injective (h1.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h2.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)
  · exact absurd (w.injective (h0.trans h1.symm)) (by decide)

lemma sum_perm3 {M : Type*} [AddCommMonoid M] (f : Perm 3 → M) :
    ∑ w : Perm 3, f w = f p3_e + f p3_s0 + f p3_s1 + f p3_s01 + f p3_s10 + f p3_w0 := by
  have huniv : (Finset.univ : Finset (Perm 3)) = {p3_e, p3_s0, p3_s1, p3_s01, p3_s10, p3_w0} := by
    ext w
    simp [perm3_cases w]
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

lemma inv_p3_e : inversionCount p3_e = 0 := by rw [inversionCount_eq_C]; decide
lemma inv_p3_s0 : inversionCount p3_s0 = 1 := by rw [inversionCount_eq_C]; decide
lemma inv_p3_s1 : inversionCount p3_s1 = 1 := by rw [inversionCount_eq_C]; decide
lemma inv_p3_s01 : inversionCount p3_s01 = 2 := by rw [inversionCount_eq_C]; decide
lemma inv_p3_s10 : inversionCount p3_s10 = 2 := by rw [inversionCount_eq_C]; decide
lemma inv_p3_w0 : inversionCount p3_w0 = 3 := by rw [inversionCount_eq_C]; decide

lemma p3_mul_table :
    p3_e * p3_s0 = p3_s0 ∧ p3_e * p3_s1 = p3_s1 ∧
    p3_s0 * p3_s0 = p3_e ∧ p3_s0 * p3_s1 = p3_s01 ∧
    p3_s1 * p3_s0 = p3_s10 ∧ p3_s1 * p3_s1 = p3_e ∧
    p3_s01 * p3_s0 = p3_w0 ∧ p3_s01 * p3_s1 = p3_s0 ∧
    p3_s10 * p3_s0 = p3_s1 ∧ p3_s10 * p3_s1 = p3_w0 ∧
    p3_w0 * p3_s0 = p3_s01 ∧ p3_w0 * p3_s1 = p3_s10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext x; fin_cases x <;> decide)

lemma bruhatLE3_iff (u v : Perm 3) :
    BruhatLE u v ↔ u = v ∨ invCountC u < invCountC v := by
  rw [bruhatLE_iff_C]
  rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm3_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

noncomputable def R3 (u v : Perm 3) : Polynomial ℤ :=
  if u = v then 1
  else if invCountC u < invCountC v then
    match invCountC v - invCountC u with
    | 1 => Polynomial.X - 1
    | 2 => (Polynomial.X - 1) ^ 2
    | _ => Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1
  else 0

noncomputable def K3 (u v : Perm 3) : Polynomial ℤ :=
  if u = v ∨ invCountC u < invCountC v then 1 else 0

def red3 (w : Perm 3) : AdjacentWord 3 :=
  if w = p3_e then []
  else if w = p3_s0 then [(0, 1)]
  else if w = p3_s1 then [(1, 2)]
  else if w = p3_s01 then [(0, 1), (1, 2)]
  else if w = p3_s10 then [(1, 2), (0, 1)]
  else [(0, 1), (1, 2), (0, 1)]

lemma R3_spec : RPolynomials R3 := by
  refine ⟨fun u => by simp [R3], ?_, ?_⟩
  · intro u v h
    rw [bruhatLE3_iff] at h
    push Not at h
    simp [R3, h.1, not_lt.mpr h.2]
  · intro u v i j hij
    dsimp only
    intro hdesc
    have hstep : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change inversionCount (v * p3_s0) < inversionCount v at hdesc
      change R3 u v =
        if inversionCount (u * p3_s0) < inversionCount u then R3 (u * p3_s0) (v * p3_s0)
        else Polynomial.X * R3 (u * p3_s0) (v * p3_s0) +
          (Polynomial.X - 1) * R3 u (v * p3_s0)
      rcases perm3_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10, inv_p3_w0] at hdesc ⊢
      · omega
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_s0 by decide, show p3_s0 ≠ p3_e by decide,
            show p3_s1 ≠ p3_e by decide, show p3_s1 ≠ p3_s0 by decide,
            show p3_s01 ≠ p3_e by decide, show p3_s01 ≠ p3_s0 by decide,
            show p3_s10 ≠ p3_e by decide, show p3_s10 ≠ p3_s0 by decide,
            show p3_w0 ≠ p3_e by decide, show p3_w0 ≠ p3_s0 by decide, ↓reduceIte];
           try ring)
      · omega
      · omega
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_s10 by decide, show p3_e ≠ p3_s1 by decide,
            show p3_s0 ≠ p3_s10 by decide, show p3_s0 ≠ p3_s1 by decide,
            show p3_s1 ≠ p3_s10 by decide, show p3_s01 ≠ p3_s10 by decide,
            show p3_s01 ≠ p3_s1 by decide, show p3_s10 ≠ p3_s1 by decide,
            show p3_w0 ≠ p3_s10 by decide, show p3_w0 ≠ p3_s1 by decide, ↓reduceIte];
           try ring)
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_w0 by decide, show p3_e ≠ p3_s01 by decide,
            show p3_s0 ≠ p3_w0 by decide, show p3_s0 ≠ p3_s01 by decide,
            show p3_s1 ≠ p3_w0 by decide, show p3_s1 ≠ p3_s01 by decide,
            show p3_s01 ≠ p3_w0 by decide, show p3_s10 ≠ p3_w0 by decide,
            show p3_s10 ≠ p3_s01 by decide, show p3_w0 ≠ p3_s01 by decide, ↓reduceIte];
           try ring)
    · change inversionCount (v * p3_s1) < inversionCount v at hdesc
      change R3 u v =
        if inversionCount (u * p3_s1) < inversionCount u then R3 (u * p3_s1) (v * p3_s1)
        else Polynomial.X * R3 (u * p3_s1) (v * p3_s1) +
          (Polynomial.X - 1) * R3 u (v * p3_s1)
      rcases perm3_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10, inv_p3_w0] at hdesc ⊢
      · omega
      · omega
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_s1 by decide, show p3_s1 ≠ p3_e by decide,
            show p3_s0 ≠ p3_e by decide, show p3_s0 ≠ p3_s1 by decide,
            show p3_s01 ≠ p3_e by decide, show p3_s01 ≠ p3_s1 by decide,
            show p3_s10 ≠ p3_e by decide, show p3_s10 ≠ p3_s1 by decide,
            show p3_w0 ≠ p3_e by decide, show p3_w0 ≠ p3_s1 by decide, ↓reduceIte];
           try ring)
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_s01 by decide, show p3_e ≠ p3_s0 by decide,
            show p3_s0 ≠ p3_s01 by decide, show p3_s1 ≠ p3_s01 by decide,
            show p3_s1 ≠ p3_s0 by decide, show p3_s01 ≠ p3_s0 by decide,
            show p3_s10 ≠ p3_s01 by decide, show p3_s10 ≠ p3_s0 by decide,
            show p3_w0 ≠ p3_s01 by decide, show p3_w0 ≠ p3_s0 by decide, ↓reduceIte];
           try ring)
      · omega
      · rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [p3_mul_table, inv_p3_e, inv_p3_s0, inv_p3_s1, inv_p3_s01, inv_p3_s10,
            inv_p3_w0, R3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_w0 by decide, show p3_e ≠ p3_s10 by decide,
            show p3_s0 ≠ p3_w0 by decide, show p3_s0 ≠ p3_s10 by decide,
            show p3_s1 ≠ p3_w0 by decide, show p3_s1 ≠ p3_s10 by decide,
            show p3_s01 ≠ p3_w0 by decide, show p3_s01 ≠ p3_s10 by decide,
            show p3_s10 ≠ p3_w0 by decide, show p3_w0 ≠ p3_s10 by decide, ↓reduceIte];
           try ring)

lemma K3_spec : KLPolynomials R3 K3 := by
  refine ⟨fun u => by simp [K3], ?_, ?_⟩
  · intro u v h
    rw [bruhatLE3_iff] at h
    simp [K3, h]
  · intro u v hle hne
    rw [bruhatLE3_iff] at hle
    have hlt : invCountC u < invCountC v := hle.resolve_left hne
    have hKuv : K3 u v = 1 := by simp [K3, hlt]
    refine ⟨?_, ?_⟩
    · rw [hKuv, Polynomial.natDegree_one, mul_zero, inversionCount_eq_C, inversionCount_eq_C]
      omega
    · rw [hKuv, reverseAt_one, inversionCount_eq_C, inversionCount_eq_C, sum_perm3]
      rcases perm3_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases perm3_cases v with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | (exfalso; revert hlt; decide)
        | (simp only [R3, K3];
           norm_num [show invCountC p3_e = 0 by decide, show invCountC p3_s0 = 1 by decide,
            show invCountC p3_s1 = 1 by decide, show invCountC p3_s01 = 2 by decide,
            show invCountC p3_s10 = 2 by decide, show invCountC p3_w0 = 3 by decide];
           try simp only [show p3_e ≠ p3_s0 by decide, show p3_e ≠ p3_s1 by decide,
            show p3_e ≠ p3_s01 by decide, show p3_e ≠ p3_s10 by decide,
            show p3_e ≠ p3_w0 by decide, show p3_s0 ≠ p3_e by decide,
            show p3_s0 ≠ p3_s1 by decide, show p3_s0 ≠ p3_s01 by decide,
            show p3_s0 ≠ p3_s10 by decide, show p3_s0 ≠ p3_w0 by decide,
            show p3_s1 ≠ p3_e by decide, show p3_s1 ≠ p3_s0 by decide,
            show p3_s1 ≠ p3_s01 by decide, show p3_s1 ≠ p3_s10 by decide,
            show p3_s1 ≠ p3_w0 by decide, show p3_s01 ≠ p3_e by decide,
            show p3_s01 ≠ p3_s0 by decide, show p3_s01 ≠ p3_s1 by decide,
            show p3_s01 ≠ p3_s10 by decide, show p3_s01 ≠ p3_w0 by decide,
            show p3_s10 ≠ p3_e by decide, show p3_s10 ≠ p3_s0 by decide,
            show p3_s10 ≠ p3_s1 by decide, show p3_s10 ≠ p3_s01 by decide,
            show p3_s10 ≠ p3_w0 by decide, show p3_w0 ≠ p3_s0 by decide,
            show p3_w0 ≠ p3_s1 by decide, show p3_w0 ≠ p3_s01 by decide,
            show p3_w0 ≠ p3_s10 by decide, ↓reduceIte];
           ring)

lemma red3_spec (w : Perm 3) : ReducedExpression w (red3 w) := by
  rcases perm3_cases w with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [red3], by simp [red3, p3_e], by simp [red3, inv_p3_e]⟩
  · have hred : red3 p3_s0 = [(0, 1)] := by simp [red3, show p3_s0 ≠ p3_e by decide]
    rw [hred]; exact ⟨by decide, by simp [p3_s0], by simp [inv_p3_s0]⟩
  · have hred : red3 p3_s1 = [(1, 2)] := by
      simp [red3, show p3_s1 ≠ p3_e by decide, show p3_s1 ≠ p3_s0 by decide]
    rw [hred]; exact ⟨by decide, by simp [p3_s1], by simp [inv_p3_s1]⟩
  · have hred : red3 p3_s01 = [(0, 1), (1, 2)] := by
      simp [red3, show p3_s01 ≠ p3_e by decide, show p3_s01 ≠ p3_s0 by decide,
        show p3_s01 ≠ p3_s1 by decide]
    rw [hred]; exact ⟨by decide, by simp [p3_s01, p3_s0, p3_s1], by simp [inv_p3_s01]⟩
  · have hred : red3 p3_s10 = [(1, 2), (0, 1)] := by
      simp [red3, show p3_s10 ≠ p3_e by decide, show p3_s10 ≠ p3_s0 by decide,
        show p3_s10 ≠ p3_s1 by decide, show p3_s10 ≠ p3_s01 by decide]
    rw [hred]; exact ⟨by decide, by simp [p3_s10, p3_s0, p3_s1], by simp [inv_p3_s10]⟩
  · have hred : red3 p3_w0 = [(0, 1), (1, 2), (0, 1)] := by
      simp [red3, show p3_w0 ≠ p3_e by decide, show p3_w0 ≠ p3_s0 by decide,
        show p3_w0 ≠ p3_s1 by decide, show p3_w0 ≠ p3_s01 by decide,
        show p3_w0 ≠ p3_s10 by decide]
    rw [hred]
    refine ⟨by decide, ?_, by simp [inv_p3_w0]⟩
    simp [p3_w0, p3_s0, p3_s1, mul_assoc]

lemma vec3_comp_swap01 (a b c : Fin 3) :
    (![a, b, c] : ColorWord 3) ∘ Equiv.swap 0 1 = ![b, a, c] := by
  funext i; fin_cases i <;> rfl

lemma vec3_comp_swap12 (a b c : Fin 3) :
    (![a, b, c] : ColorWord 3) ∘ Equiv.swap 1 2 = ![a, c, b] := by
  funext i; fin_cases i <;> rfl

lemma vec3_eq_iff (a b c a' b' c' : Fin 3) :
    (![a, b, c] : ColorWord 3) = ![a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

lemma part3_sort : part3.parts.sort (· ≥ ·) = [3] := by
  rw [part3_parts]
  exact multiset_sort_ge_eq [3] (by decide)

lemma part21_sort : part21.parts.sort (· ≥ ·) = [2, 1] := by
  rw [part21_parts]
  exact multiset_sort_ge_eq [2, 1] (by decide)

lemma part111_sort : part111.parts.sort (· ≥ ·) = [1, 1, 1] := by
  rw [part111_parts]
  exact multiset_sort_ge_eq [1, 1, 1] (by decide)

lemma colorWord3_eq_vec (w : ColorWord 3) : w = ![w 0, w 1, w 2] := by
  funext i; fin_cases i <;> rfl

lemma hasWeight_part3_iff (w : ColorWord 3) :
    HasWeight part3 w ↔ w = ![0, 0, 0] := by
  unfold HasWeight
  simp_rw [card_color_eq, part3_sort]
  rw [colorWord3_eq_vec w]
  generalize w 0 = a0
  generalize w 1 = a1
  generalize w 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide

lemma hasWeight_part21_iff (w : ColorWord 3) :
    HasWeight part21 w ↔ w = ![0, 0, 1] ∨ w = ![0, 1, 0] ∨ w = ![1, 0, 0] := by
  unfold HasWeight
  simp_rw [card_color_eq, part21_sort]
  rw [colorWord3_eq_vec w]
  generalize w 0 = a0
  generalize w 1 = a1
  generalize w 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide

lemma hasWeight_part111_iff (w : ColorWord 3) :
    HasWeight part111 w ↔
      w = ![0, 1, 2] ∨ w = ![0, 2, 1] ∨ w = ![1, 0, 2] ∨
      w = ![1, 2, 0] ∨ w = ![2, 0, 1] ∨ w = ![2, 1, 0] := by
  unfold HasWeight
  simp_rw [card_color_eq, part111_sort]
  rw [colorWord3_eq_vec w]
  generalize w 0 = a0
  generalize w 1 = a1
  generalize w 2 = a2
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> decide

lemma red3_vals :
    red3 p3_e = [] ∧ red3 p3_s0 = [(0, 1)] ∧ red3 p3_s1 = [(1, 2)] ∧
    red3 p3_s01 = [(0, 1), (1, 2)] ∧ red3 p3_s10 = [(1, 2), (0, 1)] ∧
    red3 p3_w0 = [(0, 1), (1, 2), (0, 1)] := by
  refine ⟨by simp [red3], ?_, ?_, ?_, ?_, ?_⟩
  · simp [red3, show p3_s0 ≠ p3_e by decide]
  · simp [red3, show p3_s1 ≠ p3_e by decide, show p3_s1 ≠ p3_s0 by decide]
  · simp [red3, show p3_s01 ≠ p3_e by decide, show p3_s01 ≠ p3_s0 by decide,
      show p3_s01 ≠ p3_s1 by decide]
  · simp [red3, show p3_s10 ≠ p3_e by decide, show p3_s10 ≠ p3_s0 by decide,
      show p3_s10 ≠ p3_s1 by decide, show p3_s10 ≠ p3_s01 by decide]
  · simp [red3, show p3_w0 ≠ p3_e by decide, show p3_w0 ≠ p3_s0 by decide,
      show p3_w0 ≠ p3_s1 by decide, show p3_w0 ≠ p3_s01 by decide,
      show p3_w0 ≠ p3_s10 by decide]

lemma trace_part3 (steps : AdjacentWord 3) :
    inducedTrivialTrace part3 steps = heckeEval steps.reverse ![0, 0, 0] ![0, 0, 0] := by
  rw [inducedTrivialTrace_eq_sum_finset part3 steps {![0, 0, 0]}
    (fun w => by simp [hasWeight_part3_iff])]
  simp

lemma trace_part21 (steps : AdjacentWord 3) :
    inducedTrivialTrace part21 steps =
      heckeEval steps.reverse ![0, 0, 1] ![0, 0, 1] +
      heckeEval steps.reverse ![0, 1, 0] ![0, 1, 0] +
      heckeEval steps.reverse ![1, 0, 0] ![1, 0, 0] := by
  rw [inducedTrivialTrace_eq_sum_finset part21 steps {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}
    (fun w => by simp [hasWeight_part21_iff])]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

lemma trace_part111 (steps : AdjacentWord 3) :
    inducedTrivialTrace part111 steps =
      heckeEval steps.reverse ![0, 1, 2] ![0, 1, 2] +
      heckeEval steps.reverse ![0, 2, 1] ![0, 2, 1] +
      heckeEval steps.reverse ![1, 0, 2] ![1, 0, 2] +
      heckeEval steps.reverse ![1, 2, 0] ![1, 2, 0] +
      heckeEval steps.reverse ![2, 0, 1] ![2, 0, 1] +
      heckeEval steps.reverse ![2, 1, 0] ![2, 1, 0] := by
  rw [inducedTrivialTrace_eq_sum_finset part111 steps
    {![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]}
    (fun w => by simp [hasWeight_part111_iff])]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

lemma traces_part3_vals :
    inducedTrivialTrace part3 (red3 p3_e) = 1 ∧
    inducedTrivialTrace part3 (red3 p3_s0) = Polynomial.X ∧
    inducedTrivialTrace part3 (red3 p3_s1) = Polynomial.X ∧
    inducedTrivialTrace part3 (red3 p3_s01) = Polynomial.X ^ 2 ∧
    inducedTrivialTrace part3 (red3 p3_s10) = Polynomial.X ^ 2 ∧
    inducedTrivialTrace part3 (red3 p3_w0) = Polynomial.X ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [trace_part3, red3_vals, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, heckeEval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ↓reduceIte]; try ring)

lemma traces_part21_vals :
    inducedTrivialTrace part21 (red3 p3_e) = 3 ∧
    inducedTrivialTrace part21 (red3 p3_s0) = 2 * Polynomial.X - 1 ∧
    inducedTrivialTrace part21 (red3 p3_s1) = 2 * Polynomial.X - 1 ∧
    inducedTrivialTrace part21 (red3 p3_s01) = Polynomial.X ^ 2 - Polynomial.X ∧
    inducedTrivialTrace part21 (red3 p3_s10) = Polynomial.X ^ 2 - Polynomial.X ∧
    inducedTrivialTrace part21 (red3 p3_w0) = Polynomial.X ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [trace_part21, red3_vals, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, heckeEval, vec3_comp_swap01, vec3_comp_swap12, vec3_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, Fin.reduceLT,
      and_self, and_true, and_false, ↓reduceIte]; ring)

lemma traces_part111_vals :
    inducedTrivialTrace part111 (red3 p3_e) = 6 ∧
    inducedTrivialTrace part111 (red3 p3_s0) = 3 * Polynomial.X - 3 ∧
    inducedTrivialTrace part111 (red3 p3_s1) = 3 * Polynomial.X - 3 ∧
    inducedTrivialTrace part111 (red3 p3_s01) = Polynomial.X ^ 2 - 2 * Polynomial.X + 1 ∧
    inducedTrivialTrace part111 (red3 p3_s10) = Polynomial.X ^ 2 - 2 * Polynomial.X + 1 ∧
    inducedTrivialTrace part111 (red3 p3_w0) = Polynomial.X ^ 3 - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [trace_part111, red3_vals, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, heckeEval, vec3_comp_swap01, vec3_comp_swap12, vec3_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, Fin.reduceLT,
      and_self, and_true, and_false, ↓reduceIte]; ring)

lemma eval_weights3 (a b c : ℤ) (steps : AdjacentWord 3) :
    (Finsupp.single part3 a + Finsupp.single part21 b + Finsupp.single part111 c).sum
      (fun part d => Polynomial.C d * inducedTrivialTrace part steps) =
    Polynomial.C a * inducedTrivialTrace part3 steps +
      Polynomial.C b * inducedTrivialTrace part21 steps +
      Polynomial.C c * inducedTrivialTrace part111 steps :=
  finsupp_sum_triple part3 part21 part111 a b c _ (by intro; simp) (by intros; simp [add_mul])

lemma monomialEval3_formula (a b c : ℤ) (w : Perm 3) :
    monomialEvaluation K3 red3
      (Finsupp.single part3 a + Finsupp.single part21 b + Finsupp.single part111 c) w =
      K3 p3_e w * (Polynomial.C a * 1 + Polynomial.C b * 3 + Polynomial.C c * 6) +
      K3 p3_s0 w * (Polynomial.C a * Polynomial.X + Polynomial.C b * (2 * Polynomial.X - 1) +
        Polynomial.C c * (3 * Polynomial.X - 3)) +
      K3 p3_s1 w * (Polynomial.C a * Polynomial.X + Polynomial.C b * (2 * Polynomial.X - 1) +
        Polynomial.C c * (3 * Polynomial.X - 3)) +
      K3 p3_s01 w * (Polynomial.C a * Polynomial.X ^ 2 +
        Polynomial.C b * (Polynomial.X ^ 2 - Polynomial.X) +
        Polynomial.C c * (Polynomial.X ^ 2 - 2 * Polynomial.X + 1)) +
      K3 p3_s10 w * (Polynomial.C a * Polynomial.X ^ 2 +
        Polynomial.C b * (Polynomial.X ^ 2 - Polynomial.X) +
        Polynomial.C c * (Polynomial.X ^ 2 - 2 * Polynomial.X + 1)) +
      K3 p3_w0 w * (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 3 +
        Polynomial.C c * (Polynomial.X ^ 3 - 1)) := by
  unfold monomialEvaluation
  rw [sum_perm3]
  simp only [eval_weights3, traces_part3_vals, traces_part21_vals, traces_part111_vals]

lemma K3_col_e :
    K3 p3_e p3_e = 1 ∧ K3 p3_s0 p3_e = 0 ∧ K3 p3_s1 p3_e = 0 ∧
    K3 p3_s01 p3_e = 0 ∧ K3 p3_s10 p3_e = 0 ∧ K3 p3_w0 p3_e = 0 := by
  refine ⟨by simp [K3], ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [K3]; rw [if_neg (by decide)])

lemma K3_col_s0 :
    K3 p3_e p3_s0 = 1 ∧ K3 p3_s0 p3_s0 = 1 ∧ K3 p3_s1 p3_s0 = 0 ∧
    K3 p3_s01 p3_s0 = 0 ∧ K3 p3_s10 p3_s0 = 0 ∧ K3 p3_w0 p3_s0 = 0 := by
  refine ⟨?_, by simp [K3], ?_, ?_, ?_, ?_⟩
  · simp only [K3]; rw [if_pos (by decide)]
  all_goals (simp only [K3]; rw [if_neg (by decide)])

lemma K3_col_s1 :
    K3 p3_e p3_s1 = 1 ∧ K3 p3_s0 p3_s1 = 0 ∧ K3 p3_s1 p3_s1 = 1 ∧
    K3 p3_s01 p3_s1 = 0 ∧ K3 p3_s10 p3_s1 = 0 ∧ K3 p3_w0 p3_s1 = 0 := by
  refine ⟨?_, ?_, by simp [K3], ?_, ?_, ?_⟩
  · simp only [K3]; rw [if_pos (by decide)]
  all_goals (simp only [K3]; rw [if_neg (by decide)])

lemma K3_col_s01 :
    K3 p3_e p3_s01 = 1 ∧ K3 p3_s0 p3_s01 = 1 ∧ K3 p3_s1 p3_s01 = 1 ∧
    K3 p3_s01 p3_s01 = 1 ∧ K3 p3_s10 p3_s01 = 0 ∧ K3 p3_w0 p3_s01 = 0 := by
  refine ⟨?_, ?_, ?_, by simp [K3], ?_, ?_⟩
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_neg (by decide)]
  · simp only [K3]; rw [if_neg (by decide)]

lemma K3_col_s10 :
    K3 p3_e p3_s10 = 1 ∧ K3 p3_s0 p3_s10 = 1 ∧ K3 p3_s1 p3_s10 = 1 ∧
    K3 p3_s01 p3_s10 = 0 ∧ K3 p3_s10 p3_s10 = 1 ∧ K3 p3_w0 p3_s10 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, by simp [K3], ?_⟩
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_pos (by decide)]
  · simp only [K3]; rw [if_neg (by decide)]
  · simp only [K3]; rw [if_neg (by decide)]

lemma K3_col_w0 :
    K3 p3_e p3_w0 = 1 ∧ K3 p3_s0 p3_w0 = 1 ∧ K3 p3_s1 p3_w0 = 1 ∧
    K3 p3_s01 p3_w0 = 1 ∧ K3 p3_s10 p3_w0 = 1 ∧ K3 p3_w0 p3_w0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by simp [K3]⟩ <;>
    (simp only [K3]; rw [if_pos (by decide)])

lemma case_n3 :
    ∃ (R K : PolynomialFamily 3) (reduced : Perm 3 → AdjacentWord 3),
      RPolynomials R ∧ KLPolynomials R K ∧ (∀ w, ReducedExpression w (reduced w)) ∧
        ∀ shape : Nat.Partition 3, ∃ weights : Nat.Partition 3 →₀ ℤ,
          MonomialWeights shape weights ∧
            ∀ w : Perm 3, PositiveUnimodalSupport (monomialEvaluation K reduced weights w) := by
  refine ⟨R3, K3, red3, R3_spec, K3_spec, red3_spec, ?_⟩
  intro shape
  rcases eq_part3_or shape with rfl | rfl | rfl
  · refine ⟨Finsupp.single part3 3 + Finsupp.single part21 (-3) + Finsupp.single part111 1, ?_, ?_⟩
    · intro k
      rw [finsupp_sum_triple part3 part21 part111 3 (-3) 1 _
        (by intro; simp) (by intros; simp [add_mul]),
        part3_parts, part21_parts, part111_parts]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons, map_ofNat, map_neg, map_one]
      rw [h3_eq, h2_mul_h1_eq, h1_cube_eq]
      ring
    · intro w
      rw [monomialEval3_formula]
      rcases perm3_cases w with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [K3_col_e, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s0, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s1, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s01, map_ofNat, map_neg, map_one]
        convert posUnimodal_quad using 1; ring
      · simp only [K3_col_s10, map_ofNat, map_neg, map_one]
        convert posUnimodal_quad using 1; ring
      · simp only [K3_col_w0, map_ofNat, map_neg, map_one]
        convert posUnimodal_cubic using 1; ring
  · refine ⟨Finsupp.single part3 (-3) + Finsupp.single part21 5 + Finsupp.single part111 (-2),
      ?_, ?_⟩
    · intro k
      rw [finsupp_sum_triple part3 part21 part111 (-3) 5 (-2) _
        (by intro; simp) (by intros; simp [add_mul]),
        part3_parts, part21_parts, part111_parts]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons, map_ofNat, map_neg]
      rw [h3_eq, h2_mul_h1_eq, h1_cube_eq]
      ring
    · intro w
      rw [monomialEval3_formula]
      rcases perm3_cases w with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [K3_col_e, map_ofNat, map_neg]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s0, map_ofNat, map_neg]
        convert posUnimodal_one_add_X using 1; ring
      · simp only [K3_col_s1, map_ofNat, map_neg]
        convert posUnimodal_one_add_X using 1; ring
      · simp only [K3_col_s01, map_ofNat, map_neg]
        convert posUnimodal_X using 1; ring
      · simp only [K3_col_s10, map_ofNat, map_neg]
        convert posUnimodal_X using 1; ring
      · simp only [K3_col_w0, map_ofNat, map_neg]
        convert posUnimodal_zero using 1; ring
  · refine ⟨Finsupp.single part3 1 + Finsupp.single part21 (-2) + Finsupp.single part111 1, ?_, ?_⟩
    · intro k
      rw [finsupp_sum_triple part3 part21 part111 1 (-2) 1 _
        (by intro; simp) (by intros; simp [add_mul]),
        part3_parts, part21_parts, part111_parts]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.insert_eq_cons,
        Multiset.map_cons, Multiset.prod_cons, map_ofNat, map_neg, map_one]
      rw [h3_eq, h2_mul_h1_eq, h1_cube_eq]
      ring
    · intro w
      rw [monomialEval3_formula]
      rcases perm3_cases w with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [K3_col_e, map_ofNat, map_neg, map_one]
        convert posUnimodal_one using 1; ring
      · simp only [K3_col_s0, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s1, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s01, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_s10, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring
      · simp only [K3_col_w0, map_ofNat, map_neg, map_one]
        convert posUnimodal_zero using 1; ring

end SmallRankHaiman

theorem OMA.solution : OMA.R_arxiv_2605_20131_R2.H1 := by
  intro n hn
  interval_cases n
  · exact SmallRankHaiman.case_n0
  · exact SmallRankHaiman.case_n1
  · exact SmallRankHaiman.case_n2
  · exact SmallRankHaiman.case_n3
