import OMAReductions.R_mo_168099_R2

-- Step mo-168099.R2.H3: hypothesis H3 of reduction mo-168099.R2
-- Credit: @CainMinami
-- Formalization of the reverse-spine recursion and large-surplus proof of @mahdip72 (PR #260662).

namespace OMA.P_mo_168099_R2_H3

open Finset OMA.S_mo_168099

/-! ### Block 1: Binary words, density double-counting, valid trees, and auxiliary trees -/

def wordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | j + 1 => (wordsOfLen j).image (false :: ·) ∪ (wordsOfLen j).image (true :: ·)

lemma mem_wordsOfLen {j : ℕ} {l : List Bool} : l ∈ wordsOfLen j ↔ l.length = j := by
  induction j generalizing l with
  | zero => simp [wordsOfLen]
  | succ j ih =>
    simp only [wordsOfLen, mem_union, mem_image, ih]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ht]
    · intro hl
      cases l with
      | nil => simp at hl
      | cons b t =>
        cases b
        · left; exact ⟨t, by simpa using hl, rfl⟩
        · right; exact ⟨t, by simpa using hl, rfl⟩

lemma card_wordsOfLen (j : ℕ) : (wordsOfLen j).card = 2 ^ j := by
  induction j with
  | zero => simp [wordsOfLen]
  | succ j ih =>
    rw [wordsOfLen, card_union_of_disjoint]
    · rw [card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
          card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2), ih]
      ring
    · rw [disjoint_left]
      intro l h1 h2
      rcases mem_image.mp h1 with ⟨t1, _, rfl⟩
      rcases mem_image.mp h2 with ⟨t2, _, h⟩
      simp at h

def allWords (r : ℕ) : Finset (List Bool) :=
  (Finset.range (r + 1)).biUnion wordsOfLen

lemma mem_allWords {r : ℕ} {l : List Bool} : l ∈ allWords r ↔ l.length ≤ r := by
  simp only [allWords, mem_biUnion, mem_range, mem_wordsOfLen]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨l.length, by omega, rfl⟩

lemma choose_mul_sub_eq {n i : ℕ} (hi : i < n) :
    (n - i) * n.choose i = n * (n - 1).choose i := by
  cases n with
  | zero => omega
  | succ m =>
    have hmi : i ≤ m := by omega
    have hsub : m + 1 - i = (m - i) + 1 := by omega
    simp only [Nat.add_sub_cancel]
    rw [← Nat.choose_symm (by omega : i ≤ m + 1), hsub]
    rw [mul_comm (m - i + 1), ← Nat.add_one_mul_choose_eq m (m - i)]
    rw [Nat.choose_symm (by omega : i ≤ m)]

section Densities

variable {α : Type*} [DecidableEq α]

def sliceIn (x : α) (B : Finset (Finset α)) : Finset (Finset α) :=
  (B.filter (x ∈ ·)).image (·.erase x)

lemma mem_sliceIn {x : α} {B : Finset (Finset α)} {S : Finset α} (hx : x ∉ S) :
    S ∈ sliceIn x B ↔ insert x S ∈ B := by
  simp only [sliceIn, mem_image, mem_filter]
  constructor
  · rintro ⟨A, ⟨hAB, hxA⟩, rfl⟩
    rwa [insert_erase hxA]
  · intro h
    exact ⟨insert x S, ⟨h, mem_insert_self x S⟩, erase_insert hx⟩

lemma sliceIn_union (x : α) (B₁ B₂ : Finset (Finset α)) :
    sliceIn x (B₁ ∪ B₂) = sliceIn x B₁ ∪ sliceIn x B₂ := by
  simp [sliceIn, filter_union, image_union]

lemma sliceIn_comm {x y : α} (hxy : x ≠ y) (B : Finset (Finset α)) {S : Finset α}
    (hx : x ∉ S) (hy : y ∉ S) :
    S ∈ sliceIn x (sliceIn y B) ↔ S ∈ sliceIn y (sliceIn x B) := by
  rw [mem_sliceIn hx, mem_sliceIn (by simp [hy, hxy.symm]),
      mem_sliceIn hy, mem_sliceIn (by simp [hx, hxy]), insert_comm]

def cnt (U : Finset α) (B : Finset (Finset α)) (i : ℕ) : ℕ :=
  (B ∩ U.powersetCard i).card

def p (U : Finset α) (B : Finset (Finset α)) (i : ℕ) : ℚ :=
  (cnt U B i : ℚ) / (U.card.choose i : ℚ)

lemma p_nonneg (U : Finset α) (B : Finset (Finset α)) (i : ℕ) : 0 ≤ p U B i := by
  unfold p; positivity

lemma cnt_zero_sliceIn {U : Finset α} {B : Finset (Finset α)} {x : α} :
    cnt (U.erase x) (sliceIn x B) 0 = if ({x} : Finset α) ∈ B then 1 else 0 := by
  unfold cnt
  rw [powersetCard_zero]
  by_cases h : ({x} : Finset α) ∈ B
  · have hmem : (∅ : Finset α) ∈ sliceIn x B := by
      rw [mem_sliceIn (notMem_empty x)]; simpa using h
    rw [if_pos h]
    have : sliceIn x B ∩ {∅} = {∅} := by
      ext S; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
    rw [this, card_singleton]
  · have hmem : (∅ : Finset α) ∉ sliceIn x B := by
      rw [mem_sliceIn (notMem_empty x)]; simpa using h
    rw [if_neg h]
    have : sliceIn x B ∩ {∅} = ∅ := by
      ext S; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h1, rfl⟩; exact hmem h1
    rw [this, card_empty]

lemma p_zero_sliceIn {U : Finset α} {B : Finset (Finset α)} {x : α} :
    p (U.erase x) (sliceIn x B) 0 = if ({x} : Finset α) ∈ B then 1 else 0 := by
  unfold p
  rw [cnt_zero_sliceIn, Nat.choose_zero_right]
  split_ifs <;> simp

lemma cnt_sliceIn_eq {U : Finset α} {B : Finset (Finset α)} {x : α} (hx : x ∈ U) (i : ℕ) :
    cnt (U.erase x) (sliceIn x B) i = ((B ∩ U.powersetCard (i + 1)).filter (x ∈ ·)).card := by
  unfold cnt
  refine Finset.card_bij (fun S _ => insert x S) ?_ ?_ ?_
  · intro S hS
    simp only [mem_inter, mem_powersetCard, mem_filter] at hS ⊢
    rcases hS with ⟨hS_sl, hS_sub, hS_card⟩
    have hxS : x ∉ S := fun h => (mem_erase.mp (hS_sub h)).1 rfl
    refine ⟨⟨(mem_sliceIn hxS).mp hS_sl, ?_, ?_⟩, mem_insert_self x S⟩
    · exact insert_subset hx (hS_sub.trans (erase_subset x U))
    · rw [card_insert_of_notMem hxS, hS_card]
  · intro S₁ hS₁ S₂ hS₂ heq
    have hx₁ : x ∉ S₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp (mem_inter.mp hS₁).2).1 h)).1 rfl
    have hx₂ : x ∉ S₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp (mem_inter.mp hS₂).2).1 h)).1 rfl
    have := congrArg (·.erase x) heq
    simpa [erase_insert hx₁, erase_insert hx₂] using this
  · intro A hA
    simp only [mem_filter, mem_inter, mem_powersetCard] at hA
    rcases hA with ⟨⟨hAB, hAU, hAcard⟩, hxA⟩
    refine ⟨A.erase x, ?_, insert_erase hxA⟩
    simp only [mem_inter, mem_powersetCard]
    refine ⟨?_, erase_subset_erase x hAU, ?_⟩
    · rw [mem_sliceIn (notMem_erase x A), insert_erase hxA]; exact hAB
    · rw [card_erase_of_mem hxA, hAcard]; simp

lemma sum_cnt_sliceIn (U : Finset α) (B : Finset (Finset α)) (i : ℕ) :
    ∑ x ∈ U, cnt (U.erase x) (sliceIn x B) i = (i + 1) * cnt U B (i + 1) := by
  have h1 : ∑ x ∈ U, cnt (U.erase x) (sliceIn x B) i =
      ∑ x ∈ U, ((B ∩ U.powersetCard (i + 1)).filter (x ∈ ·)).card :=
    sum_congr rfl fun x hx => cnt_sliceIn_eq hx i
  rw [h1]
  simp_rw [card_filter]
  rw [sum_comm]
  have h2 : ∀ A ∈ B ∩ U.powersetCard (i + 1),
      ∑ x ∈ U, (if x ∈ A then 1 else 0) = i + 1 := by
    intro A hA
    rcases mem_powersetCard.mp (mem_inter.mp hA).2 with ⟨hAU, hAc⟩
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hAU, hAc]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  rfl

lemma avg_p_sliceIn (U : Finset α) (B : Finset (Finset α)) (i : ℕ) (hi : i < U.card) :
    (∑ x ∈ U, p (U.erase x) (sliceIn x B) i) / (U.card : ℚ) = p U B (i + 1) := by
  unfold p
  have hcard : ∀ x ∈ U, (U.erase x).card = U.card - 1 := fun x hx => card_erase_of_mem hx
  have hsum : ∑ x ∈ U, (cnt (U.erase x) (sliceIn x B) i : ℚ) / (((U.erase x).card.choose i : ℕ) : ℚ) =
      (∑ x ∈ U, (cnt (U.erase x) (sliceIn x B) i : ℚ)) / (((U.card - 1).choose i : ℕ) : ℚ) := by
    rw [sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [hcard x hx]
  rw [hsum, ← Nat.cast_sum, sum_cnt_sliceIn]
  have hchoose_pos1 : (0 : ℚ) < ((U.card - 1).choose i : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ U.card - 1)
  have hchoose_pos2 : (0 : ℚ) < (U.card.choose (i + 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : i + 1 ≤ U.card)
  have hU_pos : (0 : ℚ) < U.card := by exact_mod_cast (by omega : 0 < U.card)
  have hid : U.card * (U.card - 1).choose i = (i + 1) * U.card.choose (i + 1) := by
    cases hn : U.card with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have := Nat.add_one_mul_choose_eq m i
      linarith
  have hidQ : (U.card : ℚ) * ((U.card - 1).choose i : ℕ) =
      ((i + 1 : ℕ) : ℚ) * (U.card.choose (i + 1) : ℕ) := by exact_mod_cast hid
  rw [div_div, div_eq_div_iff (by positivity) (by positivity)]
  push_cast at hidQ ⊢
  linear_combination (cnt U B (i + 1) : ℚ) * hidQ.symm

lemma p_erase_le {U : Finset α} {B : Finset (Finset α)} {x : α} (hx : x ∈ U) {i : ℕ}
    (hi : i < U.card) :
    p (U.erase x) B i ≤ ((U.card : ℚ) / ((U.card - i : ℕ) : ℚ)) * p U B i := by
  unfold p
  rw [card_erase_of_mem hx]
  have hcnt : cnt (U.erase x) B i ≤ cnt U B i := by
    unfold cnt
    exact card_le_card (inter_subset_inter_left (powersetCard_mono (erase_subset x U)))
  have hcntQ : (cnt (U.erase x) B i : ℚ) ≤ (cnt U B i : ℚ) := by exact_mod_cast hcnt
  have hpos1 : (0 : ℚ) < ((U.card - 1).choose i : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ U.card - 1)
  have hpos2 : (0 : ℚ) < (U.card.choose i : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ U.card)
  have hpos3 : (0 : ℚ) < ((U.card - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < U.card - i)
  have hidQ : ((U.card - i : ℕ) : ℚ) * (U.card.choose i : ℕ) =
      (U.card : ℚ) * ((U.card - 1).choose i : ℕ) := by exact_mod_cast choose_mul_sub_eq hi
  calc (cnt (U.erase x) B i : ℚ) / ((U.card - 1).choose i : ℕ)
      ≤ (cnt U B i : ℚ) / ((U.card - 1).choose i : ℕ) := by
        exact div_le_div_of_nonneg_right hcntQ hpos1.le
    _ = ((U.card : ℚ) / ((U.card - i : ℕ) : ℚ)) * ((cnt U B i : ℚ) / (U.card.choose i : ℕ)) := by
        rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (cnt U B i : ℚ) * hidQ

lemma cnt_union_le (U : Finset α) (B₁ B₂ : Finset (Finset α)) (i : ℕ) :
    cnt U (B₁ ∪ B₂) i ≤ cnt U B₁ i + cnt U B₂ i := by
  unfold cnt
  rw [union_inter_distrib_right]
  exact card_union_le _ _

lemma p_union_le (U : Finset α) (B₁ B₂ : Finset (Finset α)) (i : ℕ) :
    p U (B₁ ∪ B₂) i ≤ p U B₁ i + p U B₂ i := by
  unfold p
  rw [← add_div]
  have h := cnt_union_le U B₁ B₂ i
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma p_sliceIn_comm {U : Finset α} {x y : α} (hxy : x ≠ y) (B : Finset (Finset α)) (i : ℕ) :
    p ((U.erase y).erase x) (sliceIn x (sliceIn y B)) i =
      p ((U.erase x).erase y) (sliceIn y (sliceIn x B)) i := by
  unfold p cnt
  rw [erase_right_comm]
  congr 3
  ext S
  simp only [mem_inter, mem_powersetCard]
  refine and_congr_left fun hS => ?_
  have hx : x ∉ S := fun h => (mem_erase.mp (mem_erase.mp (hS.1 h)).2).1 rfl
  have hy : y ∉ S := fun h => (mem_erase.mp (hS.1 h)).1 rfl
  exact sliceIn_comm hxy B hx hy

end Densities

section Trees

variable {α : Type*} [DecidableEq α]

structure ValidTree (r : ℕ) (U : Finset α) (B : Finset (Finset α)) where
  f : List Bool → Finset α
  root_empty : f [] = ∅
  subset_U : ∀ l, l.length ≤ r → f l ⊆ U
  inj : ∀ l₁ l₂, l₁.length ≤ r → l₂.length ≤ r → f l₁ = f l₂ → l₁ = l₂
  mono : ∀ l b, l.length < r → f l ⊂ f (l ++ [b])
  avoid : ∀ l, l.length ≤ r → l ≠ [] → f l ∉ B
  rank_bound : ∀ l, l.length ≤ r → (f l).card = l.length ∨ (f l).card = l.length + 1

def shiftedAt (f : List Bool → Finset α) (i : ℕ) : ℕ :=
  ((wordsOfLen i).filter (fun l => (f l).card = i + 1)).card

def liftedLabels (r : ℕ) (x : α) (f : List Bool → Finset α) : Finset (Finset α) :=
  (allWords r).image (fun l => insert x (f l))

def combineTrees {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U)
    (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTree r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTree r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f))) :
    ValidTree (r + 1) U B where
  f := fun l => match l with
    | [] => ∅
    | false :: t => insert x (T₁.f t)
    | true :: t => insert y (T₂.f t)
  root_empty := rfl
  subset_U := by
    intro l hl
    cases l with
    | nil => exact empty_subset U
    | cons b t =>
      have ht : t.length ≤ r := by simpa using hl
      cases b
      · exact insert_subset hxU ((T₁.subset_U t ht).trans (erase_subset x U))
      · exact insert_subset hyU ((T₂.subset_U t ht).trans (erase_subset y U))
  inj := by
    intro l₁ l₂ h₁ h₂ heq
    have hx1 : ∀ t, t.length ≤ r → x ∉ T₁.f t := fun t ht h =>
      (mem_erase.mp (T₁.subset_U t ht h)).1 rfl
    have hy2 : ∀ t, t.length ≤ r → y ∉ T₂.f t := fun t ht h =>
      (mem_erase.mp (T₂.subset_U t ht h)).1 rfl
    have hdisj : ∀ t₁ t₂, t₁.length ≤ r → t₂.length ≤ r →
        insert x (T₁.f t₁) ≠ insert y (T₂.f t₂) := by
      intro t₁ t₂ ht₁ ht₂ h
      have hmemL : insert x (T₁.f t₁) ∈ liftedLabels r x T₁.f :=
        mem_image.mpr ⟨t₁, mem_allWords.mpr ht₁, rfl⟩
      by_cases ht2nil : t₂ = []
      · subst ht2nil
        rw [T₂.root_empty, insert_empty_eq] at h
        exact hyB (mem_union_right _ (h ▸ hmemL))
      · have : T₂.f t₂ ∈ sliceIn y (B ∪ liftedLabels r x T₁.f) := by
          rw [mem_sliceIn (hy2 t₂ ht₂), ← h]
          exact mem_union_right _ hmemL
        exact T₂.avoid t₂ ht₂ ht2nil this
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons b t =>
        cases b
        · exact absurd heq.symm (Finset.insert_ne_empty _ _)
        · exact absurd heq.symm (Finset.insert_ne_empty _ _)
    | cons b₁ t₁ =>
      cases l₂ with
      | nil =>
        cases b₁
        · exact absurd heq (Finset.insert_ne_empty _ _)
        · exact absurd heq (Finset.insert_ne_empty _ _)
      | cons b₂ t₂ =>
        have ht₁ : t₁.length ≤ r := by simpa using h₁
        have ht₂ : t₂.length ≤ r := by simpa using h₂
        cases b₁ <;> cases b₂
        · simp only at heq
          have h' := congrArg (·.erase x) heq
          rw [erase_insert (hx1 t₁ ht₁), erase_insert (hx1 t₂ ht₂)] at h'
          exact congrArg (false :: ·) (T₁.inj t₁ t₂ ht₁ ht₂ h')
        · exact absurd heq (hdisj t₁ t₂ ht₁ ht₂)
        · exact absurd heq.symm (hdisj t₂ t₁ ht₂ ht₁)
        · simp only at heq
          have h' := congrArg (·.erase y) heq
          rw [erase_insert (hy2 t₁ ht₁), erase_insert (hy2 t₂ ht₂)] at h'
          exact congrArg (true :: ·) (T₂.inj t₁ t₂ ht₁ ht₂ h')
  mono := by
    intro l b hl
    cases l with
    | nil =>
      cases b
      · simp [T₁.root_empty]
      · simp [T₂.root_empty]
    | cons b₀ t =>
      have ht : t.length < r := by simpa using hl
      cases b₀
      · simp only [List.cons_append]
        have hx' : x ∉ T₁.f (t ++ [b]) := fun h =>
          (mem_erase.mp (T₁.subset_U (t ++ [b]) (by simp; omega) h)).1 rfl
        have hsub := T₁.mono t b ht
        exact Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_insert x hsub.subset, fun heq => by
          have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t ht.le h)).1 rfl
          have h' := congrArg (·.erase x) heq
          rw [erase_insert hx1, erase_insert hx'] at h'
          exact hsub.ne h'⟩
      · simp only [List.cons_append]
        have hy' : y ∉ T₂.f (t ++ [b]) := fun h =>
          (mem_erase.mp (T₂.subset_U (t ++ [b]) (by simp; omega) h)).1 rfl
        have hsub := T₂.mono t b ht
        exact Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_insert y hsub.subset, fun heq => by
          have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht.le h)).1 rfl
          have h' := congrArg (·.erase y) heq
          rw [erase_insert hy2, erase_insert hy'] at h'
          exact hsub.ne h'⟩
  avoid := by
    intro l hl hne
    cases l with
    | nil => exact absurd rfl hne
    | cons b t =>
      have ht : t.length ≤ r := by simpa using hl
      cases b
      · by_cases htn : t = []
        · subst htn; simpa [T₁.root_empty] using hxB
        · intro hmem
          have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t ht h)).1 rfl
          exact T₁.avoid t ht htn ((mem_sliceIn hx1).mpr hmem)
      · by_cases htn : t = []
        · subst htn
          intro hmem
          exact hyB (mem_union_left _ (by simpa [T₂.root_empty] using hmem))
        · intro hmem
          have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht h)).1 rfl
          exact T₂.avoid t ht htn ((mem_sliceIn hy2).mpr (mem_union_left _ hmem))
  rank_bound := by
    intro l hl
    cases l with
    | nil => left; simp
    | cons b t =>
      have ht : t.length ≤ r := by simpa using hl
      cases b
      · have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t ht h)).1 rfl
        simp only [List.length_cons, card_insert_of_notMem hx1]
        rcases T₁.rank_bound t ht with h | h <;> [left; right] <;> omega
      · have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht h)).1 rfl
        simp only [List.length_cons, card_insert_of_notMem hy2]
        rcases T₂.rank_bound t ht with h | h <;> [left; right] <;> omega

lemma shiftedAt_combine_one {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U)
    (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTree r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTree r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f))) :
    shiftedAt (combineTrees hxU hyU hxB T₁ hyB T₂).f 1 = 0 := by
  unfold shiftedAt
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l hl
  have hlen := mem_wordsOfLen.mp hl
  cases l with
  | nil => simp at hlen
  | cons b t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst ht
    cases b <;> simp [combineTrees, T₁.root_empty, T₂.root_empty]

lemma shiftedAt_combine_succ {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U)
    (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTree r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTree r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f)))
    {j : ℕ} (hj : j ≤ r) :
    shiftedAt (combineTrees hxU hyU hxB T₁ hyB T₂).f (j + 1) =
      shiftedAt T₁.f j + shiftedAt T₂.f j := by
  unfold shiftedAt
  rw [wordsOfLen, filter_union, card_union_of_disjoint]
  · congr 1
    · rw [filter_image, card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      refine congrArg Finset.card (filter_congr fun t ht => ?_)
      have htl : t.length ≤ r := (mem_wordsOfLen.mp ht).le.trans hj
      have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t htl h)).1 rfl
      simp [combineTrees, card_insert_of_notMem hx1]
    · rw [filter_image, card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      refine congrArg Finset.card (filter_congr fun t ht => ?_)
      have htl : t.length ≤ r := (mem_wordsOfLen.mp ht).le.trans hj
      have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t htl h)).1 rfl
      simp [combineTrees, card_insert_of_notMem hy2]
  · rw [disjoint_left]
    intro l h1 h2
    rcases mem_image.mp (mem_filter.mp h1).1 with ⟨t1, _, rfl⟩
    rcases mem_image.mp (mem_filter.mp h2).1 with ⟨t2, _, h⟩
    simp at h

def adjoinNonroot {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x : α} (hxU : x ∈ U)
    (T : ValidTree r (U.erase x) (sliceIn x B))
    (hcard : ∀ l, l.length ≤ r → (T.f l).card = l.length) :
    ValidTree r U B where
  f := fun l => if l = [] then ∅ else insert x (T.f l)
  root_empty := by simp
  subset_U := by
    intro l hl
    split_ifs
    · exact empty_subset U
    · exact insert_subset hxU ((T.subset_U l hl).trans (erase_subset x U))
  inj := by
    intro l₁ l₂ h₁ h₂ heq
    have hx : ∀ l, l.length ≤ r → x ∉ T.f l := fun l hl h => (mem_erase.mp (T.subset_U l hl h)).1 rfl
    by_cases hn1 : l₁ = [] <;> by_cases hn2 : l₂ = []
    · rw [hn1, hn2]
    · simp only [if_pos hn1, if_neg hn2] at heq
      exact absurd heq.symm (Finset.insert_ne_empty _ _)
    · simp only [if_neg hn1, if_pos hn2] at heq
      exact absurd heq (Finset.insert_ne_empty _ _)
    · simp only [if_neg hn1, if_neg hn2] at heq
      have h' := congrArg (·.erase x) heq
      rw [erase_insert (hx l₁ h₁), erase_insert (hx l₂ h₂)] at h'
      exact T.inj l₁ l₂ h₁ h₂ h'
  mono := by
    intro l b hl
    have hne : l ++ [b] ≠ [] := by simp
    have hx' : x ∉ T.f (l ++ [b]) := fun h =>
      (mem_erase.mp (T.subset_U (l ++ [b]) (by simp; omega) h)).1 rfl
    by_cases hn : l = []
    · simp [if_pos hn]
    · simp only [if_neg hn, if_neg hne]
      have hsub := T.mono l b hl
      have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl.le h)).1 rfl
      exact Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset_insert x hsub.subset, fun heq => by
        have h' := congrArg (·.erase x) heq
        rw [erase_insert hx1, erase_insert hx'] at h'
        exact hsub.ne h'⟩
  avoid := by
    intro l hl hne
    simp only [if_neg hne]
    intro hmem
    have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl h)).1 rfl
    exact T.avoid l hl hne ((mem_sliceIn hx1).mpr hmem)
  rank_bound := by
    intro l hl
    by_cases hn : l = []
    · subst hn; left; simp
    · simp only [if_neg hn]
      have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl h)).1 rfl
      right; rw [card_insert_of_notMem hx1, hcard l hl]

/-! ### Auxiliary tree for Section 3 (uniform in t) -/

def sHist (q : ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | t + 1 =>
    let S := sHist q t
    let next : ℚ := S t - ∑ i ∈ Finset.Icc 1 (t + 1),
      ((2 : ℚ) ^ (i - 1) * S (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ)
    fun k => if k ≤ t then S k else next

lemma sHist_eq_of_le {q t₁ t₂ k : ℕ} (h1 : k ≤ t₁) (h2 : k ≤ t₂) :
    sHist q t₁ k = sHist q t₂ k := by
  suffices ∀ n, k ≤ n → sHist q n k = sHist q k k by
    rw [this t₁ h1, this t₂ h2]
  intro n hn
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [sHist, if_pos hkm]; exact ih hkm
    · have hk : k = m + 1 := by omega
      rw [hk]

def sVal (q t : ℕ) : ℚ := sHist q t t

lemma sVal_zero (q : ℕ) : sVal q 0 = 1 := rfl

lemma sVal_succ (q t : ℕ) :
    sVal q (t + 1) = sVal q t - ∑ i ∈ Finset.Icc 1 (t + 1),
      ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by
  unfold sVal
  simp only [sHist, show ¬ (t + 1 ≤ t) by omega, if_false]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_Icc] at hi
  rw [sHist_eq_of_le (by omega) le_rfl]

lemma auxTree_exists (q : ℕ) (hq : 1 ≤ q) :
    ∀ t : ℕ, (∀ k ≤ t, 0 < sVal q k) →
    ∀ {U : Finset α} {B : Finset (Finset α)},
      U.card = q - 1 + t →
      (∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p U B i) < sVal q t →
      ∃ T : ValidTree t U B, ∀ l, l.length ≤ t → (T.f l).card = l.length := by
  intro t
  induction t with
  | zero =>
    intro _ U B _ _
    refine ⟨{
      f := fun _ => ∅
      root_empty := rfl
      subset_U := fun _ _ => empty_subset U
      inj := fun l₁ l₂ h₁ h₂ _ => by
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁),
            List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₂)]
      mono := fun _ _ hl => absurd hl (Nat.not_lt_zero _)
      avoid := fun l hl hne => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)) hne
      rank_bound := fun l hl => by left; simp [Nat.le_zero.mp hl]
    }, fun l hl => by simp [Nat.le_zero.mp hl]⟩
  | succ t ih =>
    intro hs U B hU hcost
    have hUcard : U.card = q + t := by omega
    have hUpos : 0 < U.card := by omega
    have hst_pos : 0 < sVal q t := hs t (Nat.le_succ t)
    have h_s_le : sVal q (t + 1) ≤ sVal q t := by
      rw [sVal_succ]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 1),
          ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) :=
        sum_nonneg fun i hi => by
          have : 0 < sVal q (t + 1 - i) := hs _ (by simp only [mem_Icc] at hi; omega)
          positivity
      linarith
    let score (B' : Finset (Finset α)) (x : α) : ℚ :=
      sVal q t * (if ({x} : Finset α) ∈ B' then 1 else 0) +
        ∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p (U.erase x) (sliceIn x B') i
    have havg : ∀ B' : Finset (Finset α),
        (∑ x ∈ U, score B' x) / (U.card : ℚ) =
          ∑ i ∈ Finset.Icc 1 (t + 1), sVal q (t + 1 - i) * p U B' i := by
      intro B'
      have hrew : ∀ x ∈ U, score B' x =
          ∑ j ∈ Finset.range (t + 1), sVal q (t - j) * p (U.erase x) (sliceIn x B') j := by
        intro x _
        dsimp only [score]
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, p_zero_sliceIn, add_comm]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
        · intro j hj; simp only [mem_range] at hj
          exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
        · intro i hi; simp only [mem_Icc] at hi
          have : i - 1 + 1 = i := by omega
          rw [this]
      rw [sum_congr rfl hrew, sum_comm, sum_div]
      have hterm : ∀ j ∈ Finset.range (t + 1),
          (∑ x ∈ U, sVal q (t - j) * p (U.erase x) (sliceIn x B') j) / (U.card : ℚ) =
            sVal q (t - j) * p U B' (j + 1) := by
        intro j hj
        rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U B' j (by simp only [mem_range] at hj; omega)]
      rw [sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi; simp only [mem_Icc] at hi
        exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
      · intro j _; congr 2; omega
    have pick_x : ∀ B' : Finset (Finset α),
        (∑ i ∈ Finset.Icc 1 (t + 1), sVal q (t + 1 - i) * p U B' i) < sVal q t →
        ∃ x ∈ U, score B' x < sVal q t := by
      intro B' hlt
      rw [← havg B', div_lt_iff₀ (by exact_mod_cast hUpos : (0 : ℚ) < U.card)] at hlt
      by_contra! hall
      have hge : (U.card : ℚ) * sVal q t ≤ ∑ x ∈ U, score B' x := by
        calc (U.card : ℚ) * sVal q t = ∑ _x ∈ U, sVal q t := by simp
          _ ≤ ∑ x ∈ U, score B' x := sum_le_sum fun x hx => hall x hx
      linarith
    obtain ⟨x, hxU, hxscore⟩ := pick_x B (hcost.trans_le h_s_le)
    have hscore_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p (U.erase x) (sliceIn x B) i :=
      sum_nonneg fun i hi => mul_nonneg (hs _ (by simp only [mem_Icc] at hi; omega)).le (p_nonneg _ _ _)
    have hxB : ({x} : Finset α) ∉ B := by
      intro hmem
      simp only [score, if_pos hmem, mul_one] at hxscore
      linarith
    have hx_sub : (∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p (U.erase x) (sliceIn x B) i) < sVal q t := by
      simp only [score, if_neg hxB, mul_zero, zero_add] at hxscore
      exact hxscore
    obtain ⟨T₁, hT₁_card⟩ := ih (fun k hk => hs k (hk.trans (Nat.le_succ t)))
      (by rw [card_erase_of_mem hxU]; omega) hx_sub
    let L₁ := liftedLabels t x T₁.f
    let B' := B ∪ L₁
    have hcntL : ∀ i ∈ Finset.Icc 1 (t + 1), cnt U L₁ i ≤ 2 ^ (i - 1) := by
      intro i hi
      simp only [mem_Icc] at hi
      have hsub : L₁ ∩ U.powersetCard i ⊆ (wordsOfLen (i - 1)).image (fun l => insert x (T₁.f l)) := by
        intro A hA
        rcases mem_inter.mp hA with ⟨hAL, hAp⟩
        rcases mem_image.mp hAL with ⟨l, hl, rfl⟩
        have hlen := mem_allWords.mp hl
        have hx1 : x ∉ T₁.f l := fun h => (mem_erase.mp (T₁.subset_U l hlen h)).1 rfl
        have hcard : (insert x (T₁.f l)).card = i := (mem_powersetCard.mp hAp).2
        rw [card_insert_of_notMem hx1, hT₁_card l hlen] at hcard
        exact mem_image.mpr ⟨l, mem_wordsOfLen.mpr (by omega), rfl⟩
      calc cnt U L₁ i ≤ ((wordsOfLen (i - 1)).image (fun l => insert x (T₁.f l))).card :=
            card_le_card hsub
        _ ≤ (wordsOfLen (i - 1)).card := card_image_le
        _ = 2 ^ (i - 1) := card_wordsOfLen (i - 1)
    have hcost' : (∑ i ∈ Finset.Icc 1 (t + 1), sVal q (t + 1 - i) * p U B' i) < sVal q t := by
      have hdiff : ∑ i ∈ Finset.Icc 1 (t + 1), sVal q (t + 1 - i) * p U B' i ≤
          (∑ i ∈ Finset.Icc 1 (t + 1), sVal q (t + 1 - i) * p U B i) +
          ∑ i ∈ Finset.Icc 1 (t + 1),
            ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i hi => ?_
        have hs_nn : 0 ≤ sVal q (t + 1 - i) := (hs _ (by simp only [mem_Icc] at hi; omega)).le
        have hp_le := p_union_le U B L₁ i
        have hpL : p U L₁ i ≤ ((2 : ℚ) ^ (i - 1)) / (((q + t).choose i : ℕ) : ℚ) := by
          unfold p
          rw [hUcard]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcntL i hi) (by positivity)
        calc sVal q (t + 1 - i) * p U B' i
            ≤ sVal q (t + 1 - i) * (p U B i + p U L₁ i) :=
              mul_le_mul_of_nonneg_left hp_le hs_nn
          _ = sVal q (t + 1 - i) * p U B i + sVal q (t + 1 - i) * p U L₁ i := mul_add _ _ _
          _ ≤ sVal q (t + 1 - i) * p U B i +
              ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by
              gcongr
              calc sVal q (t + 1 - i) * p U L₁ i
                  ≤ sVal q (t + 1 - i) * (((2 : ℚ) ^ (i - 1)) / (((q + t).choose i : ℕ) : ℚ)) :=
                    mul_le_mul_of_nonneg_left hpL hs_nn
                _ = ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by ring
      rw [sVal_succ] at hcost
      linarith
    obtain ⟨y, hyU, hyscore⟩ := pick_x B' hcost'
    have hyscore_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p (U.erase y) (sliceIn y B') i :=
      sum_nonneg fun i hi => mul_nonneg (hs _ (by simp only [mem_Icc] at hi; omega)).le (p_nonneg _ _ _)
    have hyB' : ({y} : Finset α) ∉ B' := by
      intro hmem
      simp only [score, if_pos hmem, mul_one] at hyscore
      linarith
    have hy_sub : (∑ i ∈ Finset.Icc 1 t, sVal q (t - i) * p (U.erase y) (sliceIn y B') i) < sVal q t := by
      simp only [score, if_neg hyB', mul_zero, zero_add] at hyscore
      exact hyscore
    obtain ⟨T₂, hT₂_card⟩ := ih (fun k hk => hs k (hk.trans (Nat.le_succ t)))
      (by rw [card_erase_of_mem hyU]; omega) hy_sub
    refine ⟨combineTrees hxU hyU hxB T₁ hyB' T₂, ?_⟩
    intro l hl
    cases l with
    | nil => simp [combineTrees]
    | cons b s =>
      have hs' : s.length ≤ t := by simpa using hl
      cases b
      · have hx1 : x ∉ T₁.f s := fun h => (mem_erase.mp (T₁.subset_U s hs' h)).1 rfl
        simp [combineTrees, card_insert_of_notMem hx1, hT₁_card s hs']
      · have hy2 : y ∉ T₂.f s := fun h => (mem_erase.mp (T₂.subset_U s hs' h)).1 rfl
        simp [combineTrees, card_insert_of_notMem hy2, hT₂_card s hs']

end Trees

/-! ### Block 2: Recursion definitions and Sufficiency Criterion (Sections 2-5) -/

structure Row where
  b : ℚ
  a : ℚ
  w : ℕ → ℚ
  f : ℕ → ℚ

def Uval (H : ℕ → Row) (q r i : ℕ) : ℚ :=
  (2 : ℚ) ^ (i - 1) * (H r).w (i - 1) / (((q + r).choose (i - 1) : ℕ) : ℚ)

def Vval (H : ℕ → Row) (q r i : ℕ) : ℚ :=
  (2 : ℚ) ^ (i - 1) * (H r).w i / (((q + r).choose i : ℕ) : ℚ)

def Cval (H : ℕ → Row) (q r : ℕ) : ℚ :=
  ((q + r + 1 : ℚ)⁻¹) * ∑ i ∈ Finset.Icc 2 (r + 1),
    (((i - 1 : ℕ) : ℚ) * Uval H q r i +
      (H r).f (r + 2 - i) * max ((i : ℚ) * Vval H q r i - ((i - 1 : ℕ) : ℚ) * Uval H q r i) 0)

def HsumVal (H : ℕ → Row) (r ℓ : ℕ) : ℚ :=
  if 1 ≤ ℓ ∧ ℓ ≤ 3 then 8 + ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (H v).f ℓ else 0

def zVal (H : ℕ → Row) (r ℓ : ℕ) : ℚ :=
  ((2 : ℚ) ^ r)⁻¹ * HsumVal H r ℓ

def Tval (H : ℕ → Row) (q r : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 2 (r + 1),
    ((if 3 < r + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) * Uval H q r i +
      zVal H r (r + 2 - i) * max (Vval H q r i - Uval H q r i) 0)

def aNext (H : ℕ → Row) (q r : ℕ) : ℚ :=
  if r + 1 < 3 then 0
  else if r + 1 = 3 then sVal q 3 * min 1 (min ((H 2).w 1 / sVal q 2) ((H 2).w 2 / sVal q 1))
  else max 0 (min (H r).a ((H r).b - Tval H q r))

def hist (q : ℕ) : ℕ → ℕ → Row
  | 0 => fun _ => { b := 1, a := 0, w := fun i => if i ≤ 1 then 1 else 0, f := fun _ => 0 }
  | r + 1 =>
    let H := hist q r
    let an := aNext H q r
    let act : ℚ := if 8 ≤ r + 1 ∧ 0 < an then an else 0
    let bn : ℚ := ((q + r : ℚ) * (H r).b + act) / (q + r + 1 : ℚ) - Cval H q r
    let wn : ℕ → ℚ := fun i =>
      if i = 0 then bn
      else if i < r + 1 then
        (H r).w (i - 1) +
          (if 8 ≤ r + 1 ∧ 0 < an then (H (r + 1 - i)).a / ((q + (r + 1 - i) : ℕ) : ℚ) else 0)
      else (H r).w (i - 1)
    let fn : ℕ → ℚ := fun ℓ =>
      if 1 ≤ ℓ ∧ ℓ ≤ 3 ∧ 8 ≤ r + 1 ∧ 0 < an then
        max ((H r).f ℓ) (((2 : ℚ) ^ (r + 1))⁻¹ * (8 + ∑ v ∈ Finset.Icc 3 r, (2 : ℚ) ^ v * (H v).f ℓ))
      else (H r).f ℓ
    fun k => if k ≤ r then H k else { b := bn, a := an, w := wn, f := fn }

lemma hist_eq_of_le {q r₁ r₂ k : ℕ} (h1 : k ≤ r₁) (h2 : k ≤ r₂) :
    hist q r₁ k = hist q r₂ k := by
  suffices ∀ n, k ≤ n → hist q n k = hist q k k by
    rw [this r₁ h1, this r₂ h2]
  intro n hn
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [hist, if_pos hkm]; exact ih hkm
    · have hk : k = m + 1 := by omega
      rw [hk]

def row (q r : ℕ) : Row := hist q r r
def bb (q r : ℕ) : ℚ := (row q r).b
def aa (q r : ℕ) : ℚ := (row q r).a
def ww (q r i : ℕ) : ℚ := (row q r).w i
def ff (q r ℓ : ℕ) : ℚ := (row q r).f ℓ
def UU (q r i : ℕ) : ℚ := Uval (row q) q r i
def VV (q r i : ℕ) : ℚ := Vval (row q) q r i
def CC (q r : ℕ) : ℚ := Cval (row q) q r
def Hsum (q r ℓ : ℕ) : ℚ := HsumVal (row q) r ℓ
def zz (q r ℓ : ℕ) : ℚ := zVal (row q) r ℓ
def TT (q r : ℕ) : ℚ := Tval (row q) q r

lemma hist_eq_row {q r k : ℕ} (hk : k ≤ r) : hist q r k = row q k :=
  hist_eq_of_le hk le_rfl

lemma Uval_hist (q r i : ℕ) : Uval (hist q r) q r i = UU q r i := by
  unfold UU Uval; rw [hist_eq_row le_rfl]

lemma Vval_hist (q r i : ℕ) : Vval (hist q r) q r i = VV q r i := by
  unfold VV Vval; rw [hist_eq_row le_rfl]

lemma Cval_hist (q r : ℕ) : Cval (hist q r) q r = CC q r := by
  unfold CC Cval Uval Vval; rw [hist_eq_row le_rfl]

lemma HsumVal_hist (q r ℓ : ℕ) : HsumVal (hist q r) r ℓ = Hsum q r ℓ := by
  unfold Hsum HsumVal
  split_ifs
  · congr 1
    refine sum_congr rfl fun v hv => ?_
    rw [hist_eq_row (by simp only [mem_Icc] at hv; omega)]
  · rfl

lemma zVal_hist (q r ℓ : ℕ) : zVal (hist q r) r ℓ = zz q r ℓ := by
  unfold zz zVal; rw [HsumVal_hist]; rfl

lemma Tval_hist (q r : ℕ) : Tval (hist q r) q r = TT q r := by
  unfold TT Tval
  refine sum_congr rfl fun i _ => ?_
  rw [Uval_hist, Vval_hist, zVal_hist]; rfl

lemma aNext_hist (q r : ℕ) : aNext (hist q r) q r = aNext (row q) q r := by
  unfold aNext
  split_ifs with h1 h2
  · rfl
  · rw [hist_eq_row (by omega : 2 ≤ r)]
  · rw [hist_eq_row le_rfl, Tval_hist]; rfl

lemma bb_zero (q : ℕ) : bb q 0 = 1 := rfl
lemma aa_zero (q : ℕ) : aa q 0 = 0 := rfl
lemma ww_zero (q i : ℕ) : ww q 0 i = if i ≤ 1 then 1 else 0 := rfl
lemma ff_zero (q ℓ : ℕ) : ff q 0 ℓ = 0 := rfl

lemma aa_succ (q r : ℕ) : aa q (r + 1) = aNext (row q) q r := by
  unfold aa row
  simp only [hist, show ¬ (r + 1 ≤ r) by omega, if_false]
  exact aNext_hist q r

lemma aa_one (q : ℕ) : aa q 1 = 0 := by simp [aa_succ, aNext]
lemma aa_two (q : ℕ) : aa q 2 = 0 := by simp [aa_succ, aNext]

lemma aa_three (q : ℕ) :
    aa q 3 = sVal q 3 * min 1 (min (ww q 2 1 / sVal q 2) (ww q 2 2 / sVal q 1)) := by
  simp [aa_succ, aNext, ww]

lemma aa_succ_of_ge3 {q r : ℕ} (hr : 3 ≤ r) :
    aa q (r + 1) = max 0 (min (aa q r) (bb q r - TT q r)) := by
  rw [aa_succ, aNext, if_neg (by omega), if_neg (by omega)]
  rfl

lemma bb_succ (q r : ℕ) :
    bb q (r + 1) =
      ((q + r : ℚ) * bb q r + (if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1) else 0)) /
        (q + r + 1 : ℚ) - CC q r := by
  unfold bb row
  simp only [hist, show ¬ (r + 1 ≤ r) by omega, if_false]
  rw [hist_eq_row le_rfl, Cval_hist, aNext_hist, ← aa_succ]

lemma ww_succ_zero (q r : ℕ) : ww q (r + 1) 0 = bb q (r + 1) := by
  unfold ww bb row
  simp only [hist, show ¬ (r + 1 ≤ r) by omega, if_false, ite_true]

lemma ww_zero_eq_bb (q r : ℕ) : ww q r 0 = bb q r := by
  cases r with
  | zero => rfl
  | succ r => exact ww_succ_zero q r

lemma ww_succ_pos {q r i : ℕ} (hi : 1 ≤ i) :
    ww q (r + 1) i =
      if i < r + 1 then
        ww q r (i - 1) +
          (if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1 - i) / ((q + (r + 1 - i) : ℕ) : ℚ) else 0)
      else ww q r (i - 1) := by
  unfold ww row
  simp only [hist, show ¬ (r + 1 ≤ r) by omega, if_false, show i ≠ 0 by omega]
  rw [hist_eq_row le_rfl, aNext_hist, ← aa_succ]
  split_ifs with h1 h2
  · rw [hist_eq_row (by omega : r + 1 - i ≤ r)]; rfl
  · rfl
  · rfl

lemma ff_succ (q r ℓ : ℕ) :
    ff q (r + 1) ℓ =
      if 1 ≤ ℓ ∧ ℓ ≤ 3 ∧ 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then
        max (ff q r ℓ) (((2 : ℚ) ^ (r + 1))⁻¹ * Hsum q (r + 1) ℓ)
      else ff q r ℓ := by
  unfold ff row
  simp only [hist, show ¬ (r + 1 ≤ r) by omega, if_false]
  rw [hist_eq_row le_rfl, aNext_hist, ← aa_succ]
  have hsum : ∑ v ∈ Finset.Icc 3 r, (2 : ℚ) ^ v * (hist q r v).f ℓ =
      ∑ v ∈ Finset.Icc 3 r, (2 : ℚ) ^ v * ff q v ℓ :=
    sum_congr rfl fun v hv => by
      rw [hist_eq_row (by simp only [mem_Icc] at hv; omega)]; rfl
  rw [hsum]
  split_ifs with h1
  · unfold Hsum HsumVal
    rw [if_pos ⟨h1.1, h1.2.1⟩]
    simp only [Nat.add_sub_cancel]
    rfl
  · rfl

lemma Hsum_three (q ℓ : ℕ) (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ 3) : Hsum q 3 ℓ = 8 := by
  unfold Hsum HsumVal
  rw [if_pos ⟨h1, h3⟩]
  simp

lemma Hsum_succ {q r ℓ : ℕ} (hr : 3 ≤ r) (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ 3) :
    Hsum q (r + 1) ℓ = Hsum q r ℓ + (2 : ℚ) ^ r * ff q r ℓ := by
  unfold Hsum HsumVal
  rw [if_pos ⟨h1, h3⟩, if_pos ⟨h1, h3⟩]
  simp only [Nat.add_sub_cancel]
  have hIcc : Finset.Icc 3 r = insert r (Finset.Icc 3 (r - 1)) := by
    ext v; simp only [mem_Icc, mem_insert]; omega
  rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
  change 8 + ((2 : ℚ) ^ r * ff q r ℓ + ∑ x ∈ Icc 3 (r - 1), (2 : ℚ) ^ x * ff q x ℓ) =
    8 + (∑ x ∈ Icc 3 (r - 1), (2 : ℚ) ^ x * ff q x ℓ) + (2 : ℚ) ^ r * ff q r ℓ
  ring

lemma ff_eq_zero_of_out {q r ℓ : ℕ} (h : ℓ = 0 ∨ 4 ≤ ℓ) : ff q r ℓ = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ff_succ, if_neg (by omega), ih]

lemma ff_eq_zero_of_le7 {q r ℓ : ℕ} (hr : r ≤ 7) : ff q r ℓ = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ff_succ, if_neg (by omega), ih (by omega)]

lemma ff_nonneg (q r ℓ : ℕ) : 0 ≤ ff q r ℓ := by
  induction r with
  | zero => simp [ff_zero]
  | succ r ih =>
    rw [ff_succ]
    split_ifs
    · exact le_max_of_le_left ih
    · exact ih

lemma ff_mono (q r ℓ : ℕ) : ff q r ℓ ≤ ff q (r + 1) ℓ := by
  rw [ff_succ]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma zz_nonneg (q r ℓ : ℕ) : 0 ≤ zz q r ℓ := by
  unfold zz zVal HsumVal
  split_ifs
  · have hsum : 0 ≤ ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ :=
      sum_nonneg fun v _ => mul_nonneg (by positivity) (ff_nonneg q v ℓ)
    have hinv : (0 : ℚ) ≤ ((2 : ℚ) ^ r)⁻¹ := by positivity
    exact mul_nonneg hinv (by linarith)
  · simp

lemma zz_eq_zero_of_out {q r ℓ : ℕ} (h : ℓ = 0 ∨ 4 ≤ ℓ) : zz q r ℓ = 0 := by
  unfold zz zVal HsumVal
  rw [if_neg (by omega), mul_zero]

lemma ww_diag_one (q r : ℕ) : ww q r r = 1 ∧ ww q r (r + 1) = 1 := by
  induction r with
  | zero => simp [ww_zero]
  | succ r ih =>
    constructor
    · rw [ww_succ_pos (by omega), if_neg (by omega)]
      simpa using ih.1
    · rw [ww_succ_pos (by omega), if_neg (by omega)]
      simpa using ih.2

lemma nonneg_aa_ww {q R : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ R, 0 ≤ bb q k) :
    ∀ k ≤ R, (0 ≤ aa q k) ∧ (∀ i, 0 ≤ ww q k i) := by
  suffices ∀ m, ∀ k ≤ m, k ≤ R → (0 ≤ aa q k) ∧ (∀ i, 0 ≤ ww q k i) by
    intro k hk; exact this k k le_rfl hk
  intro m
  induction m with
  | zero =>
    intro k hk _
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨by simp [aa_zero], fun i => ?_⟩
    rw [ww_zero]; split_ifs <;> norm_num
  | succ m ih =>
    intro k hkm hkR
    by_cases hle : k ≤ m
    · exact ih k hle hkR
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have ha : 0 ≤ aa q (m + 1) := by
        by_cases h3 : m + 1 < 3
        · have hm2 : m < 2 := by omega
          interval_cases m <;> simp [aa_one, aa_two]
        · by_cases heq3 : m + 1 = 3
          · have hm2 : m = 2 := by omega
            subst hm2
            rw [aa_three]
            have hw2 := (ih 2 le_rfl (by omega)).2
            have hs1 := hs 1 (by omega)
            have hs2 := hs 2 (by omega)
            have hs3 := hs 3 le_rfl
            have h1 : 0 ≤ ww q 2 1 / sVal q 2 := div_nonneg (hw2 1) hs2.le
            have h2 : 0 ≤ ww q 2 2 / sVal q 1 := div_nonneg (hw2 2) hs1.le
            exact mul_nonneg hs3.le (le_min zero_le_one (le_min h1 h2))
          · rw [aa_succ_of_ge3 (by omega)]
            exact le_max_left _ _
      refine ⟨ha, fun i => ?_⟩
      cases i with
      | zero => rw [ww_succ_zero]; exact hb (m + 1) hkR
      | succ i =>
        rw [ww_succ_pos (by omega)]
        have hwm := (ih m le_rfl (by omega)).2 i
        split_ifs with h1 h2
        · have ha' := (ih (m + 1 - (i + 1)) (by omega) (by omega)).1
          exact add_nonneg hwm (div_nonneg ha' (by positivity))
        · simpa using hwm
        · exact hwm

lemma ww_step_le {q R r i : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr : r + 1 ≤ R) (hi : 1 ≤ i) :
    ww q r (i - 1) ≤ ww q (r + 1) i := by
  rw [ww_succ_pos hi]
  split_ifs with h1 h2
  · have ha := (nonneg_aa_ww hs hb (r + 1 - i) (by omega)).1
    have hdiv : 0 ≤ aa q (r + 1 - i) / ((q + (r + 1 - i) : ℕ) : ℚ) := div_nonneg ha (by positivity)
    linarith
  · linarith
  · exact le_rfl

lemma CC_nonneg {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr : r ≤ R) : 0 ≤ CC q r := by
  unfold CC Cval
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
  have hw := (nonneg_aa_ww hs hb r hr).2
  have hU : 0 ≤ UU q r i := by unfold UU Uval; exact div_nonneg (mul_nonneg (by positivity) (hw (i - 1))) (by positivity)
  have hf : 0 ≤ ff q r (r + 2 - i) := ff_nonneg q r _
  have hm : 0 ≤ max ((i : ℚ) * VV q r i - ((i - 1 : ℕ) : ℚ) * UU q r i) 0 := le_max_right _ _
  exact add_nonneg (mul_nonneg (by positivity) hU) (mul_nonneg hf hm)

lemma aa_le_prev {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr3 : 3 ≤ r) (hrR : r ≤ R) :
    aa q (r + 1) ≤ aa q r := by
  rw [aa_succ_of_ge3 hr3]
  have ha := (nonneg_aa_ww hs hb r hrR).1
  exact max_le ha (min_le_left _ _)

lemma aa_add_TT_le {q r : ℕ} (hr3 : 3 ≤ r) (hpos : 0 < aa q (r + 1)) :
    aa q (r + 1) + TT q r ≤ bb q r := by
  rw [aa_succ_of_ge3 hr3] at hpos ⊢
  have hmax : max 0 (min (aa q r) (bb q r - TT q r)) = min (aa q r) (bb q r - TT q r) := by
    rcases le_total 0 (min (aa q r) (bb q r - TT q r)) with h | h
    · exact max_eq_right h
    · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl 0)
  rw [hmax]
  linarith [min_le_right (aa q r) (bb q r - TT q r)]

section CostsAndTrees

variable {α : Type*} [DecidableEq α]

def Pval (q r : ℕ) (U : Finset α) (B : Finset (Finset α)) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (r + 1), ww q r i * p U B i

def Rval (q r : ℕ) (U : Finset α) (B : Finset (Finset α)) (x : α) : ℚ :=
  bb q r * (if ({x} : Finset α) ∈ B then 1 else 0) + Pval q r (U.erase x) (sliceIn x B)

def Dval (q : ℕ) : ℕ → Finset α → Finset (Finset α) → α → ℚ
  | 0, _, _, _ => 0
  | r + 1, U, B, x =>
    Rval q r U B x + ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U.erase x) B i

lemma Pval_nonneg {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) : 0 ≤ Pval q r U B :=
  sum_nonneg fun i _ => mul_nonneg ((nonneg_aa_ww hs hb r hr).2 i) (p_nonneg _ _ _)

lemma Rval_nonneg {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) (x : α) : 0 ≤ Rval q r U B x := by
  unfold Rval
  have h1 : 0 ≤ bb q r * (if ({x} : Finset α) ∈ B then 1 else 0) := by
    split_ifs <;> [simpa using hb r hr; simp]
  exact add_nonneg h1 (Pval_nonneg hs hb hr _ _)

lemma Dval_nonneg {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) (x : α) : 0 ≤ Dval q r U B x := by
  cases r with
  | zero => simp [Dval]
  | succ r =>
    unfold Dval
    refine add_nonneg (Rval_nonneg hs hb (by omega) _ _ _) (sum_nonneg fun i hi => ?_)
    have ha := (nonneg_aa_ww hs hb (r + 1 - i) (by simp only [mem_Icc] at hi; omega)).1
    exact mul_nonneg ha (p_nonneg _ _ _)

lemma avg_Rval (q r : ℕ) (U : Finset α) (B : Finset (Finset α)) (hU : r + 1 < U.card) :
    (∑ x ∈ U, Rval q r U B x) / (U.card : ℚ) =
      ∑ i ∈ Finset.Icc 1 (r + 2), ww q r (i - 1) * p U B i := by
  have hrew : ∀ x ∈ U, Rval q r U B x =
      ∑ j ∈ Finset.range (r + 2), ww q r j * p (U.erase x) (sliceIn x B) j := by
    intro x _
    unfold Rval Pval
    rw [Finset.sum_range_succ']
    simp only [p_zero_sliceIn, ww_zero_eq_bb, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro i hi; simp only [mem_Icc] at hi
      have : i - 1 + 1 = i := by omega
      rw [this]
  rw [sum_congr rfl hrew, sum_comm, sum_div]
  have hterm : ∀ j ∈ Finset.range (r + 2),
      (∑ x ∈ U, ww q r j * p (U.erase x) (sliceIn x B) j) / (U.card : ℚ) =
        ww q r j * p U B (j + 1) := by
    intro j hj
    rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U B j (by simp only [mem_range] at hj; omega)]
  rw [sum_congr rfl hterm]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi; simp only [mem_Icc] at hi
    exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
  · intro j _; simp

lemma avg_Dval_step {q R r : ℕ} (hq : 1 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ R, 0 ≤ bb q k) (hrR : r + 1 ≤ R)
    {U : Finset α} {B : Finset (Finset α)} {x : α} (hxU : x ∈ U) (hU : U.card = q + r + 2) :
    (∑ y ∈ U.erase x,
      (aa q (r + 1) * (if ({y} : Finset α) ∈ B then 1 else 0) +
        Dval q (r + 1) (U.erase y) (sliceIn y B) x)) / ((U.erase x).card : ℚ) ≤
      Dval q (r + 2) U B x := by
  let U' := U.erase x
  have hU'card : U'.card = q + r + 1 := by rw [card_erase_of_mem hxU]; omega
  have hsplit : ∀ y ∈ U',
      aa q (r + 1) * (if ({y} : Finset α) ∈ B then 1 else 0) +
        Dval q (r + 1) (U.erase y) (sliceIn y B) x =
      Rval q r U' (sliceIn x B) y +
        (aa q (r + 1) * (if ({y} : Finset α) ∈ B then 1 else 0) +
          ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U'.erase y) (sliceIn y B) i) := by
    intro y hy
    have hxy : x ≠ y := (mem_erase.mp hy).1.symm
    have hsing : ({x} : Finset α) ∈ sliceIn y B ↔ ({y} : Finset α) ∈ sliceIn x B := by
      rw [mem_sliceIn (by simp [hxy.symm]), mem_sliceIn (by simp [hxy])]
      have : insert y ({x} : Finset α) = insert x ({y} : Finset α) := by ext z; simp; tauto
      rw [this]
    have hP : Pval q r ((U.erase y).erase x) (sliceIn x (sliceIn y B)) =
        Pval q r (U'.erase y) (sliceIn y (sliceIn x B)) := by
      unfold Pval
      refine sum_congr rfl fun i _ => ?_
      rw [p_sliceIn_comm hxy B i]
    have hD : Dval q (r + 1) (U.erase y) (sliceIn y B) x =
        Rval q r U' (sliceIn x B) y +
          ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U'.erase y) (sliceIn y B) i := by
      dsimp only [Dval]
      unfold Rval
      rw [hP]
      simp only [hsing]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [erase_right_comm]
    linarith
  rw [sum_congr rfl hsplit, sum_add_distrib, add_div]
  have h1 : (∑ y ∈ U', Rval q r U' (sliceIn x B) y) / (U'.card : ℚ) ≤ Rval q (r + 1) U B x := by
    rw [avg_Rval q r U' (sliceIn x B) (by omega)]
    unfold Rval Pval
    have hbb_nn : 0 ≤ bb q (r + 1) * (if ({x} : Finset α) ∈ B then 1 else 0) := by
      split_ifs <;> [simpa using hb (r + 1) hrR; simp]
    have hle : ∑ i ∈ Finset.Icc 1 (r + 2), ww q r (i - 1) * p U' (sliceIn x B) i ≤
        ∑ i ∈ Finset.Icc 1 (r + 2), ww q (r + 1) i * p U' (sliceIn x B) i :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right
          (ww_step_le hs hb hrR (mem_Icc.mp hi).1) (p_nonneg _ _ _)
    linarith
  have h2 : (∑ y ∈ U', (aa q (r + 1) * (if ({y} : Finset α) ∈ B then 1 else 0) +
        ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U'.erase y) (sliceIn y B) i)) / (U'.card : ℚ) =
      ∑ i ∈ Finset.Icc 1 (r + 1), aa q (r + 2 - i) * p U' B i := by
    have hrew : ∀ y ∈ U',
        aa q (r + 1) * (if ({y} : Finset α) ∈ B then 1 else 0) +
          ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U'.erase y) (sliceIn y B) i =
        ∑ j ∈ Finset.range (r + 1), aa q (r + 1 - j) * p (U'.erase y) (sliceIn y B) j := by
      intro y _
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, p_zero_sliceIn, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [mem_range] at hj
        exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [mem_Icc] at hi
        have : i - 1 + 1 = i := by omega
        rw [this]
    rw [sum_congr rfl hrew, sum_comm, sum_div]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (∑ y ∈ U', aa q (r + 1 - j) * p (U'.erase y) (sliceIn y B) j) / (U'.card : ℚ) =
          aa q (r + 1 - j) * p U' B (j + 1) := by
      intro j hj
      rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U' B j (by simp only [mem_range] at hj; omega)]
    rw [sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [mem_Icc] at hi
      exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
    · intro j _; congr 2; omega
  unfold Dval
  linarith

/-! ### Charge increase lemmas for lifting a subtree -/

lemma cnt_sliceIn_lifted_le {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {y x : α}
    (hxU : x ∈ U) (hxy : x ≠ y)
    (T : ValidTree r (U.erase y) (sliceIn y B)) {k : ℕ} (hk : 1 ≤ k) :
    cnt (U.erase x) (sliceIn x (liftedLabels r y T.f)) k ≤
      ∑ j ∈ Finset.Icc 1 r,
        ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card := by
  rw [cnt_sliceIn_eq hxU k]
  let S := (Finset.Icc 1 r).biUnion (fun j => (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k))
  have hsub : (liftedLabels r y T.f ∩ U.powersetCard (k + 1)).filter (x ∈ ·) ⊆
      S.image (fun l => insert y (T.f l)) := by
    intro A hA
    simp only [mem_filter, mem_inter, mem_powersetCard, liftedLabels, mem_image] at hA
    rcases hA with ⟨⟨⟨l, hl, rfl⟩, _, hcard⟩, hxA⟩
    have hlen := mem_allWords.mp hl
    have hy : y ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hlen h)).1 rfl
    rw [card_insert_of_notMem hy] at hcard
    have hfc : (T.f l).card = k := by omega
    have hxT : x ∈ T.f l := by
      rcases mem_insert.mp hxA with rfl | h
      · exact absurd rfl hxy
      · exact h
    have hpos : 1 ≤ l.length := by
      by_contra h0
      have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hl0
      rw [T.root_empty, card_empty] at hfc
      omega
    refine mem_image.mpr ⟨l, ?_, rfl⟩
    exact mem_biUnion.mpr ⟨l.length, mem_Icc.mpr ⟨hpos, hlen⟩,
      mem_filter.mpr ⟨mem_wordsOfLen.mpr rfl, hxT, hfc⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ)
      (fun j => (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro l h1 h2
    have e1 := mem_wordsOfLen.mp (mem_filter.mp h1).1
    have e2 := mem_wordsOfLen.mp (mem_filter.mp h2).1
    exact hne (e1.symm.trans e2)
  calc ((liftedLabels r y T.f ∩ U.powersetCard (k + 1)).filter (x ∈ ·)).card
      ≤ (S.image (fun l => insert y (T.f l))).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ = ∑ j ∈ Finset.Icc 1 r,
          ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card :=
        card_biUnion hdisj

lemma Rval_union_lifted_le {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ R, 0 ≤ bb q k) (hrR : r ≤ R)
    {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hxy : x ≠ y) (hU : U.card = q + r + 1)
    (T : ValidTree r (U.erase y) (sliceIn y B))
    (havoid_x : ∀ j, 1 ≤ j → j + 3 ≤ r → ∃ l ∈ wordsOfLen j, x ∉ T.f l)
    (hshift : ∀ j, 1 ≤ j → j ≤ r → (shiftedAt T.f j : ℚ) ≤ (2 : ℚ) ^ j * zz q r (r + 1 - j)) :
    Rval q r U (B ∪ liftedLabels r y T.f) x ≤ Rval q r U B x + TT q r := by
  let L := liftedLabels r y T.f
  have hxL : ({x} : Finset α) ∉ L := by
    intro h
    rcases mem_image.mp h with ⟨l, _, heq⟩
    have hyx : y ∈ ({x} : Finset α) := heq ▸ mem_insert_self y (T.f l)
    exact hxy (mem_singleton.mp hyx).symm
  have hsing : (if ({x} : Finset α) ∈ B ∪ L then (1 : ℚ) else 0) =
      if ({x} : Finset α) ∈ B then 1 else 0 := by
    simp [hxL]
  have hw := (nonneg_aa_ww hs hb r hrR).2
  have hstep1 : Rval q r U (B ∪ L) x ≤
      Rval q r U B x + ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase x) (sliceIn x L) k := by
    unfold Rval Pval
    rw [hsing, add_assoc]
    gcongr
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [sliceIn_union]
    have := mul_le_mul_of_nonneg_left (p_union_le (U.erase x) (sliceIn x B) (sliceIn x L) k) (hw k)
    linarith
  have hUx : (U.erase x).card = q + r := by rw [card_erase_of_mem hxU]; omega
  have hstep2 : ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase x) (sliceIn x L) k ≤ TT q r := by
    have hle1 : ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase x) (sliceIn x L) k ≤
        ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      refine sum_le_sum fun k hk => ?_
      unfold p
      rw [hUx, mul_div_assoc', mul_comm (ww q r k), ← mul_div_assoc', mul_comm _ (ww q r k / _)]
      have hcnt := cnt_sliceIn_lifted_le hxU hxy T (mem_Icc.mp hk).1
      have hcntQ : (cnt (U.erase x) (sliceIn x L) k : ℚ) ≤
          ∑ j ∈ Finset.Icc 1 r,
            (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
        exact_mod_cast hcnt
      exact mul_le_mul_of_nonneg_left hcntQ (div_nonneg (hw k) (by positivity))
    have hswap : ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
        ∑ j ∈ Finset.Icc 1 r,
          ∑ k ∈ Finset.Icc 1 (r + 1),
            (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      simp_rw [mul_sum]
      exact sum_comm
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) ≤
        (if 3 < r + 2 - (j + 1) then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q r (j + 1) +
          zz q r (r + 2 - (j + 1)) * max (VV q r (j + 1) - UU q r (j + 1)) 0 := by
      intro j hj
      simp only [mem_Icc] at hj
      have hzero : ∀ k ∈ Finset.Icc 1 (r + 1), k ≠ j → k ≠ j + 1 →
          ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card = 0 := by
        intro k _ h1 h2
        rw [card_eq_zero, filter_eq_empty_iff]
        intro l hl hcond
        have hlen := mem_wordsOfLen.mp hl
        rcases T.rank_bound l (by omega) with hc | hc <;> omega
      let S₀ := ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j)).card
      let S₁ := ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j + 1)).card
      have htwo : ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
          (ww q r j / (((q + r).choose j : ℕ) : ℚ)) * (S₀ : ℚ) +
          (ww q r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Icc 1 (r + 1) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
        rw [← sum_subset hsub]
        · rw [sum_pair (by omega : j ≠ j + 1)]
        · intro k hk hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          rw [hzero k hk hnot.1 hnot.2]; simp
      rw [htwo]
      have h2j_pos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      have hUeq : ww q r j / (((q + r).choose j : ℕ) : ℚ) = UU q r (j + 1) / (2 : ℚ) ^ j := by
        unfold UU Uval ww; simp only [Nat.add_sub_cancel]; field_simp
      have hVeq : ww q r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ) = VV q r (j + 1) / (2 : ℚ) ^ j := by
        unfold VV Vval ww; simp only [Nat.add_sub_cancel]; field_simp
      have hU_nn : 0 ≤ UU q r (j + 1) := by
        unfold UU Uval; exact div_nonneg (mul_nonneg (by positivity) (hw _)) (by positivity)
      rw [hUeq, hVeq]
      have hS₁_le : S₁ ≤ shiftedAt T.f j :=
        card_le_card fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.2⟩
      have hS_sum : S₀ + S₁ ≤ 2 ^ j := by
        have hdisj : Disjoint ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j))
            ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j + 1)) := by
          rw [disjoint_left]; intro l h1 h2
          have c1 := (mem_filter.mp h1).2.2
          have c2 := (mem_filter.mp h2).2.2
          omega
        rw [← card_union_of_disjoint hdisj, ← card_wordsOfLen j]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have hsub_eq : r + 2 - (j + 1) = r + 1 - j := by omega
      rw [hsub_eq]
      split_ifs with hgt
      · have hzz0 : zz q r (r + 1 - j) = 0 := zz_eq_zero_of_out (by omega)
        have hS₁0 : S₁ = 0 := by
          have h1 : (S₁ : ℚ) ≤ (shiftedAt T.f j : ℚ) := by exact_mod_cast hS₁_le
          have h2 := hshift j hj.1 hj.2
          rw [hzz0, mul_zero] at h2
          have h3 : (S₁ : ℚ) ≤ 0 := h1.trans h2
          have h4 : S₁ ≤ 0 := by exact_mod_cast h3
          omega
        obtain ⟨l₀, hl₀, hxl₀⟩ := havoid_x j hj.1 (by omega)
        have hS₀_le : S₀ ≤ 2 ^ j - 1 := by
          have hss : (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j) ⊆
              (wordsOfLen j).erase l₀ := by
            intro l hl
            rcases mem_filter.mp hl with ⟨hlw, hxl, _⟩
            exact mem_erase.mpr ⟨fun heq => hxl₀ (heq ▸ hxl), hlw⟩
          have := card_le_card hss
          rw [card_erase_of_mem hl₀, card_wordsOfLen j] at this
          exact this
        have hS₀Q : (S₀ : ℚ) ≤ (2 : ℚ) ^ j - 1 := by
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          have : (S₀ : ℚ) ≤ ((2 ^ j - 1 : ℕ) : ℚ) := by exact_mod_cast hS₀_le
          rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
        rw [hS₁0, Nat.cast_zero, mul_zero, add_zero, hzz0, zero_mul, add_zero]
        calc UU q r (j + 1) / (2 : ℚ) ^ j * (S₀ : ℚ)
            ≤ UU q r (j + 1) / (2 : ℚ) ^ j * ((2 : ℚ) ^ j - 1) :=
              mul_le_mul_of_nonneg_left hS₀Q (div_nonneg hU_nn h2j_pos.le)
          _ = (1 - ((2 : ℚ) ^ j)⁻¹) * UU q r (j + 1) := by field_simp
      · have hS₀Q : (S₀ : ℚ) ≤ (2 : ℚ) ^ j - (S₁ : ℚ) := by
          have : (S₀ : ℚ) + (S₁ : ℚ) ≤ (2 : ℚ) ^ j := by exact_mod_cast hS_sum
          linarith
        have hS₁Q : (S₁ : ℚ) / (2 : ℚ) ^ j ≤ zz q r (r + 1 - j) := by
          rw [div_le_iff₀ h2j_pos]
          calc (S₁ : ℚ) ≤ (shiftedAt T.f j : ℚ) := by exact_mod_cast hS₁_le
            _ ≤ (2 : ℚ) ^ j * zz q r (r + 1 - j) := hshift j hj.1 hj.2
            _ = zz q r (r + 1 - j) * (2 : ℚ) ^ j := mul_comm _ _
        have hS₁_div_nn : 0 ≤ (S₁ : ℚ) / (2 : ℚ) ^ j := by positivity
        calc UU q r (j + 1) / (2 : ℚ) ^ j * (S₀ : ℚ) + VV q r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ)
            ≤ UU q r (j + 1) / (2 : ℚ) ^ j * ((2 : ℚ) ^ j - (S₁ : ℚ)) +
                VV q r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ) := by
              gcongr
          _ = 1 * UU q r (j + 1) + ((S₁ : ℚ) / (2 : ℚ) ^ j) * (VV q r (j + 1) - UU q r (j + 1)) := by
              field_simp; ring
          _ ≤ 1 * UU q r (j + 1) + ((S₁ : ℚ) / (2 : ℚ) ^ j) * max (VV q r (j + 1) - UU q r (j + 1)) 0 := by
              gcongr; exact le_max_left _ _
          _ ≤ 1 * UU q r (j + 1) + zz q r (r + 1 - j) * max (VV q r (j + 1) - UU q r (j + 1)) 0 := by
              gcongr
    calc ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase x) (sliceIn x L) k
        ≤ ∑ j ∈ Finset.Icc 1 r,
            ((if 3 < r + 2 - (j + 1) then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q r (j + 1) +
              zz q r (r + 2 - (j + 1)) * max (VV q r (j + 1) - UU q r (j + 1)) 0) :=
          hle1.trans (hswap ▸ sum_le_sum hterm)
      _ = TT q r := by
          unfold TT Tval
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro i hi; simp only [mem_Icc] at hi
            exact ⟨i - 1, by simp only [mem_Icc]; omega, by omega⟩
          · intro j _; simp [UU, VV, zz]
  linarith

lemma sum_Rval_union_lifted_le {q R r : ℕ} (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ R, 0 ≤ bb q k) (hrR : r ≤ R)
    {U : Finset α} {B : Finset (Finset α)} {x : α}
    (hU : U.card = q + r + 1)
    (T : ValidTree r (U.erase x) (sliceIn x B))
    (hshift : ∀ j, 1 ≤ j → j ≤ r → (shiftedAt T.f j : ℚ) ≤ (2 : ℚ) ^ j * ff q r (r + 1 - j)) :
    ∑ y ∈ U.erase x, Rval q r U (B ∪ liftedLabels r x T.f) y ≤
      (∑ y ∈ U.erase x, Rval q r U B y) + (q + r + 1 : ℚ) * CC q r := by
  let L := liftedLabels r x T.f
  have hw := (nonneg_aa_ww hs hb r hrR).2
  have hstep1 : ∑ y ∈ U.erase x, Rval q r U (B ∪ L) y ≤
      (∑ y ∈ U.erase x, Rval q r U B y) +
        ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase y) (sliceIn y L) k := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    have hyx : y ≠ x := (mem_erase.mp hy).1
    have hyL : ({y} : Finset α) ∉ L := by
      intro h
      rcases mem_image.mp h with ⟨l, _, heq⟩
      have hxy : x ∈ ({y} : Finset α) := heq ▸ mem_insert_self x (T.f l)
      exact hyx (mem_singleton.mp hxy).symm
    have hsing : (if ({y} : Finset α) ∈ B ∪ L then (1 : ℚ) else 0) =
        if ({y} : Finset α) ∈ B then 1 else 0 := by
      simp [hyL]
    unfold Rval Pval
    rw [hsing, add_assoc]
    gcongr
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [sliceIn_union]
    have := mul_le_mul_of_nonneg_left (p_union_le (U.erase y) (sliceIn y B) (sliceIn y L) k) (hw k)
    linarith
  have hstep2 : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase y) (sliceIn y L) k ≤
      (q + r + 1 : ℚ) * CC q r := by
    have hle1 : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase y) (sliceIn y L) k ≤
        ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      refine sum_le_sum fun y hy => sum_le_sum fun k hk => ?_
      have hyU : y ∈ U := (mem_erase.mp hy).2
      have hyx : y ≠ x := (mem_erase.mp hy).1
      have hUy : (U.erase y).card = q + r := by rw [card_erase_of_mem hyU]; omega
      unfold p
      rw [hUy, mul_div_assoc', mul_comm (ww q r k), ← mul_div_assoc', mul_comm _ (ww q r k / _)]
      have hcnt := cnt_sliceIn_lifted_le hyU hyx T (mem_Icc.mp hk).1
      have hcntQ : (cnt (U.erase y) (sliceIn y L) k : ℚ) ≤
          ∑ j ∈ Finset.Icc 1 r,
            (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
        exact_mod_cast hcnt
      exact mul_le_mul_of_nonneg_left hcntQ (div_nonneg (hw k) (by positivity))
    have hcount_y : ∀ j ∈ Finset.Icc 1 r, ∀ k : ℕ,
        ∑ y ∈ U.erase x,
          (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
        (k : ℚ) * (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
      intro j hj k
      have hnat : ∑ y ∈ U.erase x,
          ((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card =
          k * ((wordsOfLen j).filter (fun l => (T.f l).card = k)).card := by
        have h1 : ∀ y ∈ U.erase x,
            ((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card =
            ∑ l ∈ (wordsOfLen j).filter (fun l => (T.f l).card = k),
              (if y ∈ T.f l then 1 else 0) := by
          intro y _
          rw [← card_filter, filter_filter]
          congr 1; ext l; simp only [mem_filter]; tauto
        rw [sum_congr rfl h1, sum_comm]
        have h2 : ∀ l ∈ (wordsOfLen j).filter (fun l => (T.f l).card = k),
            ∑ y ∈ U.erase x, (if y ∈ T.f l then 1 else 0) = k := by
          intro l hl
          rcases mem_filter.mp hl with ⟨hlw, hcard⟩
          have hsub : T.f l ⊆ U.erase x := T.subset_U l (by rw [mem_wordsOfLen.mp hlw]; exact (mem_Icc.mp hj).2)
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, hcard]
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hswap : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1),
          (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
        ∑ j ∈ Finset.Icc 1 r,
          ∑ k ∈ Finset.Icc 1 (r + 1),
            (k : ℚ) * (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
      rw [sum_comm]
      have h1 : ∀ k ∈ Finset.Icc 1 (r + 1),
          ∑ y ∈ U.erase x, (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
          ∑ j ∈ Finset.Icc 1 r,
            (k : ℚ) * (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
        intro k _
        rw [← mul_sum, sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_
        rw [hcount_y j hj k]; ring
      rw [sum_congr rfl h1, sum_comm]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.Icc 1 (r + 1),
          (k : ℚ) * (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) ≤
        (j : ℚ) * UU q r (j + 1) +
          ff q r (r + 2 - (j + 1)) * max (((j + 1 : ℕ) : ℚ) * VV q r (j + 1) - (j : ℚ) * UU q r (j + 1)) 0 := by
      intro j hj
      simp only [mem_Icc] at hj
      let S₀ := ((wordsOfLen j).filter (fun l => (T.f l).card = j)).card
      let S₁ := shiftedAt T.f j
      have hzero : ∀ k ∈ Finset.Icc 1 (r + 1), k ≠ j → k ≠ j + 1 →
          ((wordsOfLen j).filter (fun l => (T.f l).card = k)).card = 0 := by
        intro k _ h1 h2
        rw [card_eq_zero, filter_eq_empty_iff]
        intro l hl hc
        have hlen := mem_wordsOfLen.mp hl
        rcases T.rank_bound l (by omega) with h | h <;> omega
      have htwo : ∑ k ∈ Finset.Icc 1 (r + 1),
          (k : ℚ) * (ww q r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) =
          (j : ℚ) * (ww q r j / (((q + r).choose j : ℕ) : ℚ)) * (S₀ : ℚ) +
          ((j + 1 : ℕ) : ℚ) * (ww q r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
        have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Icc 1 (r + 1) := by
          intro k hk; simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
        rw [← sum_subset hsub]
        · rw [sum_pair (by omega : j ≠ j + 1)]; rfl
        · intro k hk hnot
          simp only [mem_insert, mem_singleton, not_or] at hnot
          rw [hzero k hk hnot.1 hnot.2]; simp
      rw [htwo]
      have h2j_pos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      have hUeq : ww q r j / (((q + r).choose j : ℕ) : ℚ) = UU q r (j + 1) / (2 : ℚ) ^ j := by
        unfold UU Uval ww; simp only [Nat.add_sub_cancel]; field_simp
      have hVeq : ww q r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ) = VV q r (j + 1) / (2 : ℚ) ^ j := by
        unfold VV Vval ww; simp only [Nat.add_sub_cancel]; field_simp
      rw [hUeq, hVeq]
      have hS_sum : S₀ + S₁ = 2 ^ j := by
        have hdisj : Disjoint ((wordsOfLen j).filter (fun l => (T.f l).card = j))
            ((wordsOfLen j).filter (fun l => (T.f l).card = j + 1)) := by
          rw [disjoint_left]; intro l h1 h2
          have c1 := (mem_filter.mp h1).2
          have c2 := (mem_filter.mp h2).2
          omega
        have hunion : (wordsOfLen j).filter (fun l => (T.f l).card = j) ∪
            (wordsOfLen j).filter (fun l => (T.f l).card = j + 1) = wordsOfLen j := by
          ext l; simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hl
            have hlen := mem_wordsOfLen.mp hl
            rcases T.rank_bound l (by omega) with h | h
            · left; exact ⟨hl, by omega⟩
            · right; exact ⟨hl, by omega⟩
        change ((wordsOfLen j).filter (fun l => (T.f l).card = j)).card +
          ((wordsOfLen j).filter (fun l => (T.f l).card = j + 1)).card = 2 ^ j
        rw [← card_union_of_disjoint hdisj, hunion, card_wordsOfLen]
      have hS₀Q : (S₀ : ℚ) = (2 : ℚ) ^ j - (S₁ : ℚ) := by
        have : (S₀ : ℚ) + (S₁ : ℚ) = (2 : ℚ) ^ j := by exact_mod_cast hS_sum
        linarith
      have hsub_eq : r + 2 - (j + 1) = r + 1 - j := by omega
      rw [hsub_eq]
      have hS₁Q : (S₁ : ℚ) / (2 : ℚ) ^ j ≤ ff q r (r + 1 - j) := by
        rw [div_le_iff₀ h2j_pos]
        calc (S₁ : ℚ) ≤ (2 : ℚ) ^ j * ff q r (r + 1 - j) := hshift j hj.1 hj.2
          _ = ff q r (r + 1 - j) * (2 : ℚ) ^ j := mul_comm _ _
      have hS₁_div_nn : 0 ≤ (S₁ : ℚ) / (2 : ℚ) ^ j := by positivity
      calc (j : ℚ) * (UU q r (j + 1) / (2 : ℚ) ^ j) * (S₀ : ℚ) +
            ((j + 1 : ℕ) : ℚ) * (VV q r (j + 1) / (2 : ℚ) ^ j) * (S₁ : ℚ)
          = (j : ℚ) * UU q r (j + 1) +
            ((S₁ : ℚ) / (2 : ℚ) ^ j) * (((j + 1 : ℕ) : ℚ) * VV q r (j + 1) - (j : ℚ) * UU q r (j + 1)) := by
            rw [hS₀Q]; field_simp; ring
        _ ≤ (j : ℚ) * UU q r (j + 1) +
            ((S₁ : ℚ) / (2 : ℚ) ^ j) * max (((j + 1 : ℕ) : ℚ) * VV q r (j + 1) - (j : ℚ) * UU q r (j + 1)) 0 := by
            gcongr; exact le_max_left _ _
        _ ≤ (j : ℚ) * UU q r (j + 1) +
            ff q r (r + 1 - j) * max (((j + 1 : ℕ) : ℚ) * VV q r (j + 1) - (j : ℚ) * UU q r (j + 1)) 0 := by
            gcongr
    have hpos_n : (q + r + 1 : ℚ) ≠ 0 := by positivity
    calc ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 1), ww q r k * p (U.erase y) (sliceIn y L) k
        ≤ ∑ j ∈ Finset.Icc 1 r,
            ((j : ℚ) * UU q r (j + 1) +
              ff q r (r + 2 - (j + 1)) * max (((j + 1 : ℕ) : ℚ) * VV q r (j + 1) - (j : ℚ) * UU q r (j + 1)) 0) :=
          hle1.trans (hswap ▸ sum_le_sum hterm)
      _ = (q + r + 1 : ℚ) * CC q r := by
          unfold CC Cval
          rw [← mul_assoc, mul_inv_cancel₀ hpos_n, one_mul]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro i hi; simp only [mem_Icc] at hi
            exact ⟨i - 1, by simp only [mem_Icc]; omega, by omega⟩
          · intro j _; simp [UU, VV, ff]
  linarith

/-! ### Main induction (Section 5) and Sufficiency Criterion -/

structure OrdTree (q r : ℕ) (U : Finset α) (B : Finset (Finset α)) extends ValidTree r U B where
  shift_le : ∀ j, 1 ≤ j → j ≤ r → (shiftedAt f j : ℚ) ≤ (2 : ℚ) ^ j * ff q r (r + 1 - j)

structure ResTree (q r : ℕ) (x : α) (U : Finset α) (B : Finset (Finset α)) extends ValidTree r U B where
  avoid_x : ∀ j, 1 ≤ j → j + 3 ≤ r → ∃ l ∈ wordsOfLen j, x ∉ f l
  shift_le : ∀ j, 1 ≤ j → j ≤ r → (shiftedAt f j : ℚ) ≤ (2 : ℚ) ^ j * zz q r (r + 1 - j)

lemma recursion_calls {q d : ℕ} (hq : 1 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ d, 0 < bb q k) :
    ∀ r ≤ d,
      (3 ≤ r → ∀ (U : Finset α) (B : Finset (Finset α)) (x : α),
        U.card = q + r → x ∈ U → Dval q r U B x < aa q r → Nonempty (ResTree q r x U B)) ∧
      (∀ (U : Finset α) (B : Finset (Finset α)),
        U.card = q + r → Pval q r U B < bb q r → Nonempty (OrdTree q r U B)) := by
  have hb0 : ∀ k ≤ d, 0 ≤ bb q k := fun k hk => (hb k hk).le
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun h3 => absurd h3 (by omega), fun U B _ _ => ?_⟩
    exact ⟨{
      f := fun _ => ∅
      root_empty := rfl
      subset_U := fun _ _ => empty_subset U
      inj := fun l₁ l₂ h₁ h₂ _ => by
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁),
            List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₂)]
      mono := fun _ _ hl => absurd hl (Nat.not_lt_zero _)
      avoid := fun l hl hne => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)) hne
      rank_bound := fun l hl => by left; simp [Nat.le_zero.mp hl]
      shift_le := fun j h1 h2 => by omega
    }⟩
  | succ r ih =>
    intro hr
    obtain ⟨ihRes, ihOrd⟩ := ih (by omega)
    -- Step 1: Reserved call at r + 1 (when 3 ≤ r + 1)
    have stepRes : 3 ≤ r + 1 → ∀ (U : Finset α) (B : Finset (Finset α)) (x : α),
        U.card = q + (r + 1) → x ∈ U → Dval q (r + 1) U B x < aa q (r + 1) →
        Nonempty (ResTree q (r + 1) x U B) := by
      intro hr3 U B x hU hxU hD
      have hD_nn : 0 ≤ Dval q (r + 1) U B x := Dval_nonneg hs hb0 hr U B x
      have ha_pos : 0 < aa q (r + 1) := hD_nn.trans_lt hD
      by_cases hreq2 : r = 2
      · -- Base case r + 1 = 3: use auxTree_exists at t = 3
        subst hreq2
        have hs3 := hs 3 le_rfl
        have hs2 := hs 2 (by omega)
        have hs1 := hs 1 (by omega)
        have hs0 := hs 0 (by omega)
        have ha3_eq := aa_three q
        have hratio_pos : 0 < aa q 3 / sVal q 3 := div_pos ha_pos hs3
        have hmul_le : ∀ i ∈ Finset.Icc 1 3, (aa q 3 / sVal q 3) * sVal q (3 - i) ≤ ww q 2 i := by
          intro i hi
          have hi1 := (mem_Icc.mp hi).1
          have hi3 := (mem_Icc.mp hi).2
          have hmin : aa q 3 / sVal q 3 = min 1 (min (ww q 2 1 / sVal q 2) (ww q 2 2 / sVal q 1)) := by
            rw [ha3_eq, mul_div_cancel_left₀ _ hs3.ne']
          interval_cases i
          · have h1 : aa q 3 / sVal q 3 ≤ ww q 2 1 / sVal q 2 :=
              hmin ▸ (min_le_right _ _).trans (min_le_left _ _)
            exact (le_div_iff₀ hs2).mp h1
          · have h2 : aa q 3 / sVal q 3 ≤ ww q 2 2 / sVal q 1 :=
              hmin ▸ (min_le_right _ _).trans (min_le_right _ _)
            exact (le_div_iff₀ hs1).mp h2
          · have h3 : aa q 3 / sVal q 3 ≤ 1 := hmin ▸ min_le_left _ _
            have hw23 : ww q 2 3 = 1 := (ww_diag_one q 2).2
            rw [hw23, show 3 - 3 = 0 by omega, sVal_zero, mul_one]
            exact h3
        have hP_lt : Pval q 2 (U.erase x) (sliceIn x B) < aa q 3 := by
          unfold Dval Rval at hD
          have h1 : 0 ≤ bb q 2 * (if ({x} : Finset α) ∈ B then 1 else 0) := by
            split_ifs <;> [simpa using hb0 2 (by omega); simp]
          have h2 : 0 ≤ ∑ i ∈ Finset.Icc 1 2, aa q (3 - i) * p (U.erase x) B i :=
            sum_nonneg fun i hi => mul_nonneg (nonneg_aa_ww hs hb0 _ (by simp only [mem_Icc] at hi; omega)).1 (p_nonneg _ _ _)
          linarith
        have haux_lt : (∑ i ∈ Finset.Icc 1 3, sVal q (3 - i) * p (U.erase x) (sliceIn x B) i) < sVal q 3 := by
          have hscaled : (aa q 3 / sVal q 3) *
              (∑ i ∈ Finset.Icc 1 3, sVal q (3 - i) * p (U.erase x) (sliceIn x B) i) < aa q 3 := by
            calc (aa q 3 / sVal q 3) * ∑ i ∈ Finset.Icc 1 3, sVal q (3 - i) * p (U.erase x) (sliceIn x B) i
                = ∑ i ∈ Finset.Icc 1 3, ((aa q 3 / sVal q 3) * sVal q (3 - i)) * p (U.erase x) (sliceIn x B) i := by
                  rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
              _ ≤ ∑ i ∈ Finset.Icc 1 3, ww q 2 i * p (U.erase x) (sliceIn x B) i :=
                  sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmul_le i hi) (p_nonneg _ _ _)
              _ < aa q 3 := hP_lt
          have hlt2 : (aa q 3 / sVal q 3) *
              (∑ i ∈ Finset.Icc 1 3, sVal q (3 - i) * p (U.erase x) (sliceIn x B) i) <
              (aa q 3 / sVal q 3) * sVal q 3 := by
            rwa [div_mul_cancel₀ _ hs3.ne']
          exact lt_of_mul_lt_mul_left hlt2 hratio_pos.le
        obtain ⟨T', hT'_card⟩ := auxTree_exists q hq 3 hs
          (by rw [card_erase_of_mem hxU]; omega) haux_lt
        refine ⟨{
          toValidTree := adjoinNonroot hxU T' hT'_card
          avoid_x := fun j h1 h2 => by omega
          shift_le := fun j h1 h2 => by
            have hle : shiftedAt (adjoinNonroot hxU T' hT'_card).f j ≤ 2 ^ j := by
              unfold shiftedAt
              exact (card_filter_le _ _).trans (le_of_eq (card_wordsOfLen j))
            have hzz : zz q 3 (4 - j) = 1 := by
              unfold zz zVal
              change ((2 : ℚ) ^ 3)⁻¹ * Hsum q 3 (4 - j) = 1
              rw [Hsum_three q (4 - j) (by omega) (by omega)]
              norm_num
            rw [hzz, mul_one]
            exact_mod_cast hle
        }⟩
      · -- Inductive case r + 1 ≥ 4 (so r ≥ 3)
        have hr3' : 3 ≤ r := by omega
        have ha_le : aa q (r + 1) ≤ aa q r := aa_le_prev hs hb0 hr3' (by omega)
        have ha_r_pos : 0 < aa q r := ha_pos.trans_le ha_le
        have havg_le : (∑ y ∈ U.erase x,
            (aa q r * (if ({y} : Finset α) ∈ B then 1 else 0) +
              Dval q r (U.erase y) (sliceIn y B) x)) / ((U.erase x).card : ℚ) ≤
            Dval q (r + 1) U B x := by
          cases r with
          | zero => omega
          | succ m => exact avg_Dval_step hq hs hb0 (by omega) hxU (by omega)
        have hUx_pos : (0 : ℚ) < ((U.erase x).card : ℚ) := by
          have : (U.erase x).card = q + r := by rw [card_erase_of_mem hxU]; omega
          exact_mod_cast (by omega : 0 < (U.erase x).card)
        have hsum_lt : ∑ y ∈ U.erase x,
            (aa q r * (if ({y} : Finset α) ∈ B then 1 else 0) +
              Dval q r (U.erase y) (sliceIn y B) x) < ((U.erase x).card : ℚ) * aa q r := by
          have hlt := (havg_le.trans_lt hD).trans_le ha_le
          rwa [div_lt_iff₀ hUx_pos, mul_comm] at hlt
        have hex_y : ∃ y ∈ U.erase x,
            aa q r * (if ({y} : Finset α) ∈ B then 1 else 0) +
              Dval q r (U.erase y) (sliceIn y B) x < aa q r := by
          by_contra! hall
          have hge : ((U.erase x).card : ℚ) * aa q r ≤ ∑ y ∈ U.erase x,
              (aa q r * (if ({y} : Finset α) ∈ B then 1 else 0) +
                Dval q r (U.erase y) (sliceIn y B) x) := by
            calc ((U.erase x).card : ℚ) * aa q r = ∑ _y ∈ U.erase x, aa q r := by simp
              _ ≤ _ := sum_le_sum hall
          linarith
        obtain ⟨y, hyUx, hy_lt⟩ := hex_y
        have hyx : y ≠ x := (mem_erase.mp hyUx).1
        have hyU : y ∈ U := (mem_erase.mp hyUx).2
        have hDy_nn : 0 ≤ Dval q r (U.erase y) (sliceIn y B) x :=
          Dval_nonneg hs hb0 (by omega) _ _ _
        have hyB : ({y} : Finset α) ∉ B := by
          intro hmem
          rw [if_pos hmem, mul_one] at hy_lt
          linarith
        have hDy_lt : Dval q r (U.erase y) (sliceIn y B) x < aa q r := by
          rw [if_neg hyB, mul_zero, zero_add] at hy_lt
          exact hy_lt
        obtain ⟨T_y⟩ := ihRes hr3' (U.erase y) (sliceIn y B) x
          (by rw [card_erase_of_mem hyU]; omega) (mem_erase.mpr ⟨hyx.symm, hxU⟩) hDy_lt
        -- Now attach ordinary branch x avoiding B' := B ∪ liftedLabels r y T_y.f
        let B' := B ∪ liftedLabels r y T_y.f
        have hR_le : Rval q r U B' x ≤ Rval q r U B x + TT q r :=
          Rval_union_lifted_le hs hb0 (by omega) hxU hyx.symm (by omega)
            T_y.toValidTree T_y.avoid_x T_y.shift_le
        have hR_lt_D : Rval q r U B x ≤ Dval q (r + 1) U B x := by
          unfold Dval
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U.erase x) B i :=
            sum_nonneg fun i hi => mul_nonneg (nonneg_aa_ww hs hb0 _ (by simp only [mem_Icc] at hi; omega)).1 (p_nonneg _ _ _)
          linarith
        have hR_lt_b : Rval q r U B' x < bb q r := by
          have haT := aa_add_TT_le hr3' ha_pos
          linarith
        have hP_nn : 0 ≤ Pval q r (U.erase x) (sliceIn x B') :=
          Pval_nonneg hs hb0 (by omega) _ _
        have hxB' : ({x} : Finset α) ∉ B' := by
          intro hmem
          unfold Rval at hR_lt_b
          rw [if_pos hmem, mul_one] at hR_lt_b
          linarith
        have hP_lt_b : Pval q r (U.erase x) (sliceIn x B') < bb q r := by
          unfold Rval at hR_lt_b
          rw [if_neg hxB', mul_zero, zero_add] at hR_lt_b
          exact hR_lt_b
        obtain ⟨T_x⟩ := ihOrd (U.erase x) (sliceIn x B') (by rw [card_erase_of_mem hxU]; omega) hP_lt_b
        let T := combineTrees hyU hxU hyB T_y.toValidTree hxB' T_x.toValidTree
        refine ⟨{
          toValidTree := T
          avoid_x := fun j hj1 hj3 => by
            cases j with
            | zero => omega
            | succ j =>
              cases j with
              | zero =>
                refine ⟨[false], mem_wordsOfLen.mpr rfl, ?_⟩
                simp [T, combineTrees, T_y.root_empty, hyx.symm]
              | succ j =>
                obtain ⟨l, hl, hxl⟩ := T_y.avoid_x (j + 1) (by omega) (by omega)
                refine ⟨false :: l, mem_wordsOfLen.mpr (by simp [mem_wordsOfLen.mp hl]), ?_⟩
                simp [T, combineTrees, hyx.symm, hxl]
          shift_le := fun j hj1 hjr => by
            cases j with
            | zero => omega
            | succ j =>
              cases j with
              | zero =>
                rw [shiftedAt_combine_one hyU hxU hyB T_y.toValidTree hxB' T_x.toValidTree]
                simp only [Nat.cast_zero]
                exact mul_nonneg (by positivity) (zz_nonneg q (r + 1) _)
              | succ j =>
                rw [shiftedAt_combine_succ hyU hxU hyB T_y.toValidTree hxB' T_x.toValidTree (by omega)]
                push_cast
                have h1 := T_y.shift_le (j + 1) (by omega) (by omega)
                have h2 := T_x.shift_le (j + 1) (by omega) (by omega)
                have hsub : r + 1 - (j + 1) = r - j := by omega
                rw [hsub] at h1 h2
                by_cases hℓ : r - j ≤ 3
                · have hℓ1 : 1 ≤ r - j := by omega
                  have hH := Hsum_succ (q := q) hr3' hℓ1 hℓ
                  have hzz_eq : (2 : ℚ) ^ (j + 1) * zz q r (r - j) +
                      (2 : ℚ) ^ (j + 1) * ff q r (r - j) =
                      (2 : ℚ) ^ (j + 1 + 1) * zz q (r + 1) (r - j) := by
                    unfold zz zVal
                    change (2 : ℚ) ^ (j + 1) * (((2 : ℚ) ^ r)⁻¹ * Hsum q r (r - j)) +
                      (2 : ℚ) ^ (j + 1) * ff q r (r - j) =
                      (2 : ℚ) ^ (j + 1 + 1) * (((2 : ℚ) ^ (r + 1))⁻¹ * Hsum q (r + 1) (r - j))
                    rw [hH]
                    have hpow : (2 : ℚ) ^ (r + 1) = 2 * (2 : ℚ) ^ r := by ring
                    have hpow2 : (2 : ℚ) ^ (j + 1 + 1) = 2 * (2 : ℚ) ^ (j + 1) := by ring
                    rw [hpow, hpow2]
                    field_simp
                  linarith
                · have hzz1 : zz q r (r - j) = 0 := zz_eq_zero_of_out (by omega)
                  have hzz2 : zz q (r + 1) (r - j) = 0 := zz_eq_zero_of_out (by omega)
                  have hff0 : ff q r (r - j) = 0 := ff_eq_zero_of_out (by omega)
                  rw [hzz1, mul_zero] at h1
                  rw [hff0, mul_zero] at h2
                  rw [hzz2, mul_zero]
                  linarith
        }⟩
    -- Step 2: Ordinary call at r + 1
    refine ⟨stepRes, fun U B hU hP => ?_⟩
    by_cases huse : 8 ≤ r + 1 ∧ 0 < aa q (r + 1) ∧ ∃ x ∈ U, Dval q (r + 1) U B x < aa q (r + 1)
    · -- Reserved branch activates and succeeds
      rcases huse with ⟨h8, ha_pos, x, hxU, hDx⟩
      obtain ⟨T⟩ := stepRes (by omega) U B x hU hxU hDx
      refine ⟨{
        toValidTree := T.toValidTree
        shift_le := fun j hj1 hjr => by
          have h1 := T.shift_le j hj1 hjr
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          by_cases hℓ : r + 1 + 1 - j ≤ 3
          · have hℓ1 : 1 ≤ r + 1 + 1 - j := by omega
            rw [ff_succ, if_pos ⟨hℓ1, hℓ, h8, ha_pos⟩]
            exact le_max_right _ _
          · rw [zz_eq_zero_of_out (by omega)]
            exact ff_nonneg q (r + 1) _
      }⟩
    · -- Otherwise, for EVERY x ∈ U, ∑_{y ∈ U \ {x}} Rval q r U B y < (q + r) * bb q r - (q + r + 1) * CC q r
      let act : ℚ := if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1) else 0
      have hUpos : (0 : ℚ) < (q + r + 1 : ℚ) := by positivity
      have hsumR_lt : ∀ x ∈ U,
          ∑ y ∈ U.erase x, Rval q r U B y <
            (q + r : ℚ) * bb q r - (q + r + 1 : ℚ) * CC q r := by
        intro x hxU
        have havgR : ∑ y ∈ U, Rval q r U B y =
            (q + r + 1 : ℚ) * ∑ i ∈ Finset.Icc 1 (r + 2), ww q r (i - 1) * p U B i := by
          have := avg_Rval q r U B (by omega)
          rw [hU] at this
          have hcast : ((q + (r + 1) : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
          rw [hcast, div_eq_iff hUpos.ne'] at this
          linarith
        have hsub_le : ∑ y ∈ U.erase x, Rval q r U B y ≤
            (q + r + 1 : ℚ) * Pval q (r + 1) U B - act := by
          have hsplitU : ∑ y ∈ U.erase x, Rval q r U B y =
              (∑ y ∈ U, Rval q r U B y) - Rval q r U B x := by
            rw [← sum_erase_add _ _ hxU]; ring
          rw [hsplitU]
          by_cases hact : 8 ≤ r + 1 ∧ 0 < aa q (r + 1)
          · have hact_eq : act = aa q (r + 1) := if_pos hact
            have hDge : aa q (r + 1) ≤ Dval q (r + 1) U B x := by
              by_contra hlt
              push Not at hlt
              exact huse ⟨hact.1, hact.2, x, hxU, hlt⟩
            unfold Dval at hDge
            have hRge : aa q (r + 1) - ∑ i ∈ Finset.Icc 1 r,
                ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aa q (r + 1 - i) * p U B i ≤
                Rval q r U B x := by
              have htail : ∑ i ∈ Finset.Icc 1 r, aa q (r + 1 - i) * p (U.erase x) B i ≤
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aa q (r + 1 - i) * p U B i := by
                refine sum_le_sum fun i hi => ?_
                have ha_nn := (nonneg_aa_ww hs hb0 (r + 1 - i) (by simp only [mem_Icc] at hi; omega)).1
                have hp_le := p_erase_le (B := B) hxU (i := i) (by simp only [mem_Icc] at hi; omega)
                rw [hU] at hp_le
                have hcast1 : ((q + (r + 1) : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
                have hcast2 : q + (r + 1) - i = q + (r + 1 - i) := by simp only [mem_Icc] at hi; omega
                rw [hcast1, hcast2] at hp_le
                calc aa q (r + 1 - i) * p (U.erase x) B i
                    ≤ aa q (r + 1 - i) * (((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * p U B i) :=
                      mul_le_mul_of_nonneg_left hp_le ha_nn
                  _ = ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aa q (r + 1 - i) * p U B i := by ring
              linarith
            have hPeq : (q + r + 1 : ℚ) * Pval q (r + 1) U B =
                (∑ y ∈ U, Rval q r U B y) +
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aa q (r + 1 - i) * p U B i := by
              rw [havgR]
              unfold Pval
              rw [mul_sum, mul_sum]
              have hsplitIcc : Finset.Icc 1 (r + 2) = Finset.Icc 1 r ∪ {r + 1, r + 2} := by
                ext i; simp only [mem_Icc, mem_union, mem_insert, mem_singleton]; omega
              have hdisj : Disjoint (Finset.Icc 1 r) {r + 1, r + 2} := by
                rw [disjoint_left]; intro i h1 h2
                simp only [mem_Icc, mem_insert, mem_singleton] at h1 h2; omega
              rw [hsplitIcc, sum_union hdisj, sum_union hdisj]
              have htail_eq : ∑ i ∈ ({r + 1, r + 2} : Finset ℕ), (q + r + 1 : ℚ) * (ww q (r + 1) i * p U B i) =
                  ∑ i ∈ ({r + 1, r + 2} : Finset ℕ), (q + r + 1 : ℚ) * (ww q r (i - 1) * p U B i) := by
                refine sum_congr rfl fun i hi => ?_
                simp only [mem_insert, mem_singleton] at hi
                rw [ww_succ_pos (by omega), if_neg (by omega)]
              have hhead_eq : ∑ i ∈ Finset.Icc 1 r, (q + r + 1 : ℚ) * (ww q (r + 1) i * p U B i) =
                  (∑ i ∈ Finset.Icc 1 r, (q + r + 1 : ℚ) * (ww q r (i - 1) * p U B i)) +
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aa q (r + 1 - i) * p U B i := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun i hi => ?_
                simp only [mem_Icc] at hi
                rw [ww_succ_pos hi.1, if_pos (by omega), if_pos hact]
                ring
              rw [htail_eq, hhead_eq]; ring
            rw [hact_eq]
            linarith
          · have hact_eq : act = 0 := if_neg hact
            have hPeq : Pval q (r + 1) U B =
                ∑ i ∈ Finset.Icc 1 (r + 2), ww q r (i - 1) * p U B i := by
              unfold Pval
              refine sum_congr rfl fun i hi => ?_
              rw [ww_succ_pos (mem_Icc.mp hi).1, if_neg hact]
              split_ifs <;> simp
            have hRx_nn := Rval_nonneg (r := r) hs hb0 (by omega) U B x
            rw [hact_eq, hPeq, havgR]
            linarith
        have hP_scaled : (q + r + 1 : ℚ) * Pval q (r + 1) U B < (q + r + 1 : ℚ) * bb q (r + 1) :=
          mul_lt_mul_of_pos_left hP hUpos
        have hbb_eq : (q + r + 1 : ℚ) * bb q (r + 1) =
            (q + r : ℚ) * bb q r + act - (q + r + 1 : ℚ) * CC q r := by
          rw [bb_succ]
          dsimp only [act]
          field_simp [hUpos.ne']
        linarith
      -- Pick first child x ∈ U with Rval q r U B x < bb q r
      have hU_nonempty : U.Nonempty := card_pos.mp (by omega)
      obtain ⟨x₀, hx₀U⟩ := hU_nonempty
      have hC_nn : 0 ≤ CC q r := CC_nonneg hs hb0 (by omega)
      have hsum_x₀ : ∑ y ∈ U.erase x₀, Rval q r U B y < (q + r : ℚ) * bb q r := by
        have := hsumR_lt x₀ hx₀U
        have : 0 ≤ (q + r + 1 : ℚ) * CC q r := mul_nonneg hUpos.le hC_nn
        linarith
      have hex_x : ∃ x ∈ U.erase x₀, Rval q r U B x < bb q r := by
        by_contra! hall
        have hge : (q + r : ℚ) * bb q r ≤ ∑ y ∈ U.erase x₀, Rval q r U B y := by
          have hcard : ((U.erase x₀).card : ℚ) = (q + r : ℚ) := by
            rw [card_erase_of_mem hx₀U, hU]; simp
          calc (q + r : ℚ) * bb q r = ∑ _y ∈ U.erase x₀, bb q r := by rw [sum_const, nsmul_eq_mul, hcard]
            _ ≤ _ := sum_le_sum hall
        linarith
      obtain ⟨x, hx', hx_lt⟩ := hex_x
      have hxU : x ∈ U := (mem_erase.mp hx').2
      have hxB : ({x} : Finset α) ∉ B := by
        intro hmem
        unfold Rval at hx_lt
        rw [if_pos hmem, mul_one] at hx_lt
        have := Pval_nonneg (r := r) hs hb0 (by omega) (U.erase x) (sliceIn x B)
        linarith
      have hPx_lt : Pval q r (U.erase x) (sliceIn x B) < bb q r := by
        unfold Rval at hx_lt
        rw [if_neg hxB, mul_zero, zero_add] at hx_lt
        exact hx_lt
      obtain ⟨T_x⟩ := ihOrd (U.erase x) (sliceIn x B) (by rw [card_erase_of_mem hxU]; omega) hPx_lt
      -- Add lifted labels of T_x to B and pick second child y ∈ U.erase x
      let B' := B ∪ liftedLabels r x T_x.f
      have hsum_B' : ∑ y ∈ U.erase x, Rval q r U B' y < (q + r : ℚ) * bb q r := by
        have hinc := sum_Rval_union_lifted_le hs hb0 (by omega) (by omega)
          T_x.toValidTree T_x.shift_le
        have hinit := hsumR_lt x hxU
        linarith
      have hex_y : ∃ y ∈ U.erase x, Rval q r U B' y < bb q r := by
        by_contra! hall
        have hge : (q + r : ℚ) * bb q r ≤ ∑ y ∈ U.erase x, Rval q r U B' y := by
          have hcard : ((U.erase x).card : ℚ) = (q + r : ℚ) := by
            rw [card_erase_of_mem hxU, hU]; simp
          calc (q + r : ℚ) * bb q r = ∑ _y ∈ U.erase x, bb q r := by rw [sum_const, nsmul_eq_mul, hcard]
            _ ≤ _ := sum_le_sum hall
        linarith
      obtain ⟨y, hyUx, hy_lt⟩ := hex_y
      have hyU : y ∈ U := (mem_erase.mp hyUx).2
      have hyB' : ({y} : Finset α) ∉ B' := by
        intro hmem
        unfold Rval at hy_lt
        rw [if_pos hmem, mul_one] at hy_lt
        have := Pval_nonneg (r := r) hs hb0 (by omega) (U.erase y) (sliceIn y B')
        linarith
      have hPy_lt : Pval q r (U.erase y) (sliceIn y B') < bb q r := by
        unfold Rval at hy_lt
        rw [if_neg hyB', mul_zero, zero_add] at hy_lt
        exact hy_lt
      obtain ⟨T_y⟩ := ihOrd (U.erase y) (sliceIn y B') (by rw [card_erase_of_mem hyU]; omega) hPy_lt
      let T := combineTrees hxU hyU hxB T_x.toValidTree hyB' T_y.toValidTree
      refine ⟨{
        toValidTree := T
        shift_le := fun j hj1 hjr => by
          cases j with
          | zero => omega
          | succ j =>
            cases j with
            | zero =>
              rw [shiftedAt_combine_one hxU hyU hxB T_x.toValidTree hyB' T_y.toValidTree]
              simp only [Nat.cast_zero]
              exact mul_nonneg (by positivity) (ff_nonneg q (r + 1) _)
            | succ j =>
              rw [shiftedAt_combine_succ hxU hyU hxB T_x.toValidTree hyB' T_y.toValidTree (by omega)]
              push_cast
              have h1 := T_x.shift_le (j + 1) (by omega) (by omega)
              have h2 := T_y.shift_le (j + 1) (by omega) (by omega)
              have hsub : r + 1 - (j + 1) = r - j := by omega
              rw [hsub] at h1 h2
              have hmono := ff_mono q r (r - j)
              have hpow : (2 : ℚ) ^ (j + 1 + 1) = (2 : ℚ) ^ (j + 1) + (2 : ℚ) ^ (j + 1) := by ring
              rw [hpow, add_mul]
              have hm1 := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (j + 1))
              linarith
      }⟩

theorem sufficiency_criterion {q d : ℕ} (hq : 1 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t)
    (hb : ∀ k ≤ d, 0 < bb q k) : AdmitsMonotoneEmbedding d (d + q) := by
  have hP0 : Pval q d (Finset.univ : Finset (Fin (d + q))) ∅ < bb q d := by
    have hzero : Pval q d (Finset.univ : Finset (Fin (d + q))) ∅ = 0 := by
      unfold Pval p cnt; simp
    rw [hzero]
    exact hb d le_rfl
  have hcard : (Finset.univ : Finset (Fin (d + q))).card = q + d := by simp [add_comm]
  obtain ⟨T⟩ := (recursion_calls hq hs hb d le_rfl).2 Finset.univ ∅ hcard hP0
  refine ⟨⟨fun v => T.f v.val, fun u v h => Subtype.ext (T.inj u.val v.val u.2 v.2 h)⟩,
    fun v b hv => T.mono v.val b hv⟩

end CostsAndTrees

/-! ### Block 3: Section 6 Binomial, Endpoint, and sVal Bounds -/

def xval (q r i : ℕ) : ℚ :=
  (2 : ℚ) ^ i / (((q + r).choose i : ℕ) : ℚ)

def delta (q i : ℕ) : ℚ := xval q i i

def Dterm (q r : ℕ) : ℚ := if 3 * q < r then delta q r else 0

lemma xval_nonneg (q r i : ℕ) : 0 ≤ xval q r i := by
  unfold xval; positivity

lemma delta_nonneg (q i : ℕ) : 0 ≤ delta q i := xval_nonneg q i i

lemma Dterm_nonneg (q r : ℕ) : 0 ≤ Dterm q r := by
  unfold Dterm; split_ifs; exact delta_nonneg q r; exact le_rfl

lemma choose_succ_mul (n i : ℕ) : (i + 1) * n.choose (i + 1) = (n - i) * n.choose i := by
  by_cases hi : i < n
  · have h1 := choose_mul_sub_eq hi
    have h2 : n * (n - 1).choose i = (i + 1) * n.choose (i + 1) := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have := Nat.add_one_mul_choose_eq m i
        linarith
    omega
  · have h1 : n - i = 0 := by omega
    have h2 : n.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]; simp

lemma xval_le_delta {q r i : ℕ} (hir : i ≤ r) : xval q r i ≤ delta q i := by
  unfold delta xval
  have hpos : (0 : ℚ) < (((q + i).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q + i)
  have hle : (((q + i).choose i : ℕ) : ℚ) ≤ (((q + r).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_le_choose i (by omega : q + i ≤ q + r)
  exact div_le_div_of_nonneg_left (by positivity) hpos hle

lemma xval_succ_eq {q r i : ℕ} (hi : i < q + r) :
    xval q r (i + 1) = (2 * ((i + 1 : ℕ) : ℚ) / ((q + r - i : ℕ) : ℚ)) * xval q r i := by
  unfold xval
  have hpos1 : (0 : ℚ) < (((q + r).choose (i + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i + 1 ≤ q + r)
  have hpos2 : (0 : ℚ) < (((q + r).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q + r)
  have hpos3 : (0 : ℚ) < ((q + r - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q + r - i)
  have hid : ((i + 1 : ℕ) : ℚ) * (((q + r).choose (i + 1) : ℕ) : ℚ) =
      ((q + r - i : ℕ) : ℚ) * (((q + r).choose i : ℕ) : ℚ) := by
    exact_mod_cast choose_succ_mul (q + r) i
  rw [div_mul_div_comm, div_eq_div_iff hpos1.ne' (by positivity)]
  have hpow : (2 : ℚ) ^ (i + 1) = 2 * (2 : ℚ) ^ i := by ring
  rw [hpow]
  linear_combination (2 * (2 : ℚ) ^ i) * hid.symm

lemma delta_le_three_eighths {q d : ℕ} (hq : 1 ≤ q) (hd : 3 * q ≤ d)
    (hleaf : SatisfiesLeafCount d (d + q - 1)) : delta q d ≤ 3 / 8 := by
  let n₀ := d + q - 1
  have hn₀ : n₀ = d + (q - 1) := by omega
  let ρ : ℚ := ((q - 1 : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ)
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_lt : ρ < 1 := by
    rw [div_lt_one (by positivity : (0 : ℚ) < ((d + 1 : ℕ) : ℚ))]
    exact_mod_cast (by omega : q - 1 < d + 1)
  have hterm : ∀ k : ℕ, k < q →
      ((n₀.choose (d + k) : ℕ) : ℚ) ≤ ((n₀.choose d : ℕ) : ℚ) * ρ ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hid : ((d + k + 1 : ℕ) : ℚ) * ((n₀.choose (d + k + 1) : ℕ) : ℚ) =
          ((n₀ - (d + k) : ℕ) : ℚ) * ((n₀.choose (d + k) : ℕ) : ℚ) := by
        exact_mod_cast choose_succ_mul n₀ (d + k)
      have hrat : ((n₀ - (d + k) : ℕ) : ℚ) / ((d + k + 1 : ℕ) : ℚ) ≤ ρ := by
        unfold ρ
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnat : (n₀ - (d + k)) * (d + 1) ≤ (q - 1) * (d + k + 1) := by
          have h1 : n₀ - (d + k) ≤ q - 1 := by omega
          have h2 : d + 1 ≤ d + k + 1 := by omega
          exact Nat.mul_le_mul h1 h2
        exact_mod_cast hnat
      have heq : ((n₀.choose (d + (k + 1)) : ℕ) : ℚ) =
          (((n₀ - (d + k) : ℕ) : ℚ) / ((d + k + 1 : ℕ) : ℚ)) * ((n₀.choose (d + k) : ℕ) : ℚ) := by
        rw [show d + (k + 1) = d + k + 1 by omega, div_mul_eq_mul_div,
            eq_div_iff (by positivity : ((d + k + 1 : ℕ) : ℚ) ≠ 0), mul_comm]
        exact hid
      rw [heq, pow_succ']
      calc (((n₀ - (d + k) : ℕ) : ℚ) / ((d + k + 1 : ℕ) : ℚ)) * ((n₀.choose (d + k) : ℕ) : ℚ)
          ≤ ρ * ((n₀.choose (d + k) : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right hrat (by positivity)
        _ ≤ ρ * (((n₀.choose d : ℕ) : ℚ) * ρ ^ k) :=
            mul_le_mul_of_nonneg_left hih hρ_nn
        _ = ((n₀.choose d : ℕ) : ℚ) * (ρ * ρ ^ k) := by ring
  have hsum_eq : ∑ i ∈ Finset.Icc d n₀, ((n₀.choose i : ℕ) : ℚ) =
      ∑ k ∈ Finset.range q, ((n₀.choose (d + k) : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun i _ => i - d) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
    · intro k hk; simp only [mem_range] at hk
      exact ⟨d + k, by simp only [mem_Icc]; omega, by omega⟩
    · intro i hi; simp only [mem_Icc] at hi
      have : d + (i - d) = i := by omega
      rw [this]
  have hgeom : ∑ k ∈ Finset.range q, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 - ρ)]
    have := geom_sum_mul ρ q
    have hpow_nn : 0 ≤ ρ ^ q := pow_nonneg hρ_nn q
    nlinarith
  have h2d_le : (2 : ℚ) ^ d ≤ ((n₀.choose d : ℕ) : ℚ) * (1 / (1 - ρ)) := by
    have hleafQ : (2 : ℚ) ^ d ≤ ∑ i ∈ Finset.Icc d n₀, ((n₀.choose i : ℕ) : ℚ) := by
      exact_mod_cast hleaf
    calc (2 : ℚ) ^ d ≤ ∑ k ∈ Finset.range q, ((n₀.choose (d + k) : ℕ) : ℚ) := by rwa [← hsum_eq]
      _ ≤ ∑ k ∈ Finset.range q, ((n₀.choose d : ℕ) : ℚ) * ρ ^ k :=
          sum_le_sum fun k hk => hterm k (mem_range.mp hk)
      _ = ((n₀.choose d : ℕ) : ℚ) * ∑ k ∈ Finset.range q, ρ ^ k := by rw [← mul_sum]
      _ ≤ ((n₀.choose d : ℕ) : ℚ) * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hch_rel : ((q + d : ℕ) : ℚ) * ((n₀.choose d : ℕ) : ℚ) =
      (q : ℚ) * (((q + d).choose d : ℕ) : ℚ) := by
    have hsub := choose_mul_sub_eq (n := q + d) (i := d) (by omega)
    have h1 : q + d - d = q := by omega
    have h2 : q + d - 1 = n₀ := by omega
    rw [h1, h2] at hsub
    exact_mod_cast hsub.symm
  have hch_pos : (0 : ℚ) < (((q + d).choose d : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ q + d)
  have hqd_pos : (0 : ℚ) < ((q + d : ℕ) : ℚ) := by positivity
  have hdelta_le : delta q d ≤ ((q : ℚ) / ((q + d : ℕ) : ℚ)) * (1 / (1 - ρ)) := by
    unfold delta xval
    rw [div_le_iff₀ hch_pos]
    have hnd : ((n₀.choose d : ℕ) : ℚ) = ((q : ℚ) / ((q + d : ℕ) : ℚ)) * (((q + d).choose d : ℕ) : ℚ) := by
      rw [div_mul_eq_mul_div, eq_div_iff hqd_pos.ne', mul_comm]
      exact hch_rel
    calc (2 : ℚ) ^ d ≤ ((n₀.choose d : ℕ) : ℚ) * (1 / (1 - ρ)) := h2d_le
      _ = ((q : ℚ) / ((q + d : ℕ) : ℚ)) * (1 / (1 - ρ)) * (((q + d).choose d : ℕ) : ℚ) := by
          rw [hnd]; ring
  have h1mρ : 1 - ρ = ((d + 2 - q : ℕ) : ℚ) / ((d + 1 : ℕ) : ℚ) := by
    unfold ρ
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hd1]
    have hnat : (d + 1 : ℕ) = (d + 2 - q) + (q - 1) := by omega
    have hQ : ((d + 1 : ℕ) : ℚ) = ((d + 2 - q : ℕ) : ℚ) + ((q - 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith
  have hfinal : ((q : ℚ) / ((q + d : ℕ) : ℚ)) * (1 / (1 - ρ)) ≤ 3 / 8 := by
    rw [h1mρ, one_div_div, div_mul_div_comm]
    have hden_pos : (0 : ℚ) < ((q + d : ℕ) : ℚ) * ((d + 2 - q : ℕ) : ℚ) :=
      mul_pos hqd_pos (by exact_mod_cast (by omega : 0 < d + 2 - q))
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have hnat : q * (d + 1) * 8 ≤ 3 * ((q + d) * (d + 2 - q)) := by
      have hsub : d + 2 - q + q = d + 2 := by omega
      nlinarith
    exact_mod_cast hnat
  exact hdelta_le.trans hfinal

lemma two_mul_d_lt_seven_mul_q {q d : ℕ} (hq : 1 ≤ q)
    (hleaf : SatisfiesLeafCount d (d + q - 1)) : 2 * d < 7 * q := by
  by_contra! hge
  have hd3q : 3 * q ≤ d := by omega
  have hdel := delta_le_three_eighths hq hd3q hleaf
  have h2d_le_ch : 2 ^ d ≤ (q + d).choose d := by
    unfold delta xval at hdel
    have hch_pos : (0 : ℚ) < (((q + d).choose d : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : d ≤ q + d)
    have h1 : (2 : ℚ) ^ d ≤ (((q + d).choose d : ℕ) : ℚ) := by
      have := (div_le_iff₀ hch_pos).mp hdel
      linarith
    exact_mod_cast h1
  have hbinom : (q + d).choose d * 7 ^ d * 2 ^ q ≤ 9 ^ (q + d) := by
    have hadd : (7 + 2 : ℕ) ^ (q + d) =
        ∑ k ∈ Finset.range (q + d + 1), 7 ^ k * 2 ^ (q + d - k) * (q + d).choose k :=
      add_pow 7 2 (q + d)
    have hmem : d ∈ Finset.range (q + d + 1) := mem_range.mpr (by omega)
    have hterm := single_le_sum (f := fun k => 7 ^ k * 2 ^ (q + d - k) * (q + d).choose k)
      (fun _ _ => Nat.zero_le _) hmem
    rw [show q + d - d = q by omega] at hterm
    have h9 : 7 + 2 = 9 := by norm_num
    rw [h9] at hadd
    linarith [hadd]
  have h14 : 14 ^ d * 2 ^ q ≤ 9 ^ (q + d) := by
    calc 14 ^ d * 2 ^ q = 2 ^ d * 7 ^ d * 2 ^ q := by rw [← mul_pow]; norm_num
      _ ≤ (q + d).choose d * 7 ^ d * 2 ^ q := by gcongr
      _ ≤ 9 ^ (q + d) := hbinom
  have hsq : 14 ^ (2 * d) * 2 ^ (2 * q) ≤ 9 ^ (2 * q) * 9 ^ (2 * d) := by
    have h := Nat.mul_le_mul h14 h14
    calc 14 ^ (2 * d) * 2 ^ (2 * q)
        = (14 ^ d * 2 ^ q) * (14 ^ d * 2 ^ q) := by
          rw [show 2 * d = d + d by omega, show 2 * q = q + q by omega, pow_add, pow_add]; ring
      _ ≤ 9 ^ (q + d) * 9 ^ (q + d) := h
      _ = 9 ^ (2 * q) * 9 ^ (2 * d) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
  let m := 2 * d - 7 * q
  have h2d : 2 * d = 7 * q + m := by omega
  have hpow_le : (2 ^ 9 * 7 ^ 7) ^ q * 9 ^ m ≤ (9 ^ 9) ^ q * 9 ^ m := by
    calc (2 ^ 9 * 7 ^ 7) ^ q * 9 ^ m
        ≤ (2 ^ 9 * 7 ^ 7) ^ q * 14 ^ m := by gcongr; norm_num
      _ = 14 ^ (7 * q + m) * 2 ^ (2 * q) := by
          rw [pow_add, mul_pow, ← pow_mul, ← pow_mul,
              show 14 ^ (7 * q) = (2 * 7) ^ (7 * q) by norm_num, mul_pow,
              show 9 * q = 7 * q + 2 * q by omega, pow_add]; ring
      _ = 14 ^ (2 * d) * 2 ^ (2 * q) := by rw [h2d]
      _ ≤ 9 ^ (2 * q) * 9 ^ (2 * d) := hsq
      _ = (9 ^ 9) ^ q * 9 ^ m := by
          rw [h2d, ← pow_add, ← pow_mul, ← pow_add]; congr 1; ring
  have hcancel : (2 ^ 9 * 7 ^ 7) ^ q ≤ (9 ^ 9) ^ q :=
    Nat.le_of_mul_le_mul_right hpow_le (by positivity)
  have hstrict : (9 ^ 9) ^ q < (2 ^ 9 * 7 ^ 7) ^ q :=
    Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

lemma delta_prev_le_two_thirds {q r : ℕ} (hr : 3 * q < r) :
    delta q (r - 1) ≤ (2 / 3) * delta q r := by
  unfold delta xval
  have hid : (r : ℚ) * (((q + r).choose r : ℕ) : ℚ) =
      ((q + r : ℕ) : ℚ) * (((q + (r - 1)).choose (r - 1) : ℕ) : ℚ) := by
    cases r with
    | zero => omega
    | succ m =>
      have h := Nat.add_one_mul_choose_eq (q + m) m
      rw [show q + (m + 1) = (q + m) + 1 by omega]
      have hnat : (m + 1) * (q + m + 1).choose (m + 1) = (q + m + 1) * (q + m).choose m := by
        linarith
      exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (((q + (r - 1)).choose (r - 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ q + (r - 1))
  have hpos2 : (0 : ℚ) < (((q + r).choose r : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : r ≤ q + r)
  have hpow : (2 : ℚ) ^ r = 2 * (2 : ℚ) ^ (r - 1) := by
    have hr1 : r = (r - 1) + 1 := by omega
    calc (2 : ℚ) ^ r = (2 : ℚ) ^ ((r - 1) + 1) := by rw [← hr1]
      _ = 2 * (2 : ℚ) ^ (r - 1) := by rw [pow_succ']
  have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have heq : (2 : ℚ) ^ (r - 1) / (((q + (r - 1)).choose (r - 1) : ℕ) : ℚ) =
      (((q + r : ℕ) : ℚ) / (2 * (r : ℚ))) * ((2 : ℚ) ^ r / (((q + r).choose r : ℕ) : ℚ)) := by
    rw [div_mul_div_comm, div_eq_div_iff hpos1.ne' (by positivity), hpow]
    linear_combination (2 * (2 : ℚ) ^ (r - 1)) * hid
  rw [heq]
  have hrat : ((q + r : ℕ) : ℚ) / (2 * (r : ℚ)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : (q + r) * 3 ≤ 2 * (2 * r) := by omega
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hrat (by positivity)

lemma Dterm_mono {q r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) : Dterm q r₁ ≤ Dterm q r₂ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine ih.trans ?_
    unfold Dterm
    by_cases h1 : 3 * q < m
    · rw [if_pos h1, if_pos (by omega)]
      have h2 := delta_prev_le_two_thirds (q := q) (r := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h2
      linarith [delta_nonneg q (m + 1)]
    · rw [if_neg h1]
      split_ifs
      · exact delta_nonneg q (m + 1)
      · exact le_rfl

lemma sum_Dterm_le_three_mul (q m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, Dterm q r ≤ 3 * Dterm q m := by
  induction m with
  | zero => simp [Dterm]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    by_cases hm : 3 * q < m
    · have hprev := delta_prev_le_two_thirds (q := q) (r := m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hprev
      have hDm : Dterm q m = delta q m := if_pos hm
      have hDm1 : Dterm q (m + 1) = delta q (m + 1) := if_pos (by omega)
      rw [hDm] at ih
      rw [hDm1]
      linarith
    · have hDm0 : Dterm q m = 0 := if_neg hm
      rw [hDm0, mul_zero] at ih
      linarith [Dterm_nonneg q (m + 1)]

lemma sum_Dterm_le_nine_eighths {q d : ℕ} (hq : 1 ≤ q)
    (hleaf : SatisfiesLeafCount d (d + q - 1)) :
    ∑ r ∈ Finset.Icc 1 d, Dterm q r ≤ 9 / 8 := by
  have h1 := sum_Dterm_le_three_mul q d
  have hDd : Dterm q d ≤ 3 / 8 := by
    unfold Dterm
    split_ifs with h
    · exact delta_le_three_eighths hq (by omega) hleaf
    · norm_num
  linarith

lemma delta_step_le_of_lt {q j : ℕ} (hj : j < q) : delta q (j + 1) ≤ delta q j := by
  unfold delta xval
  have hid : ((j + 1 : ℕ) : ℚ) * (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) =
      ((q + j + 1 : ℕ) : ℚ) * (((q + j).choose j : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (q + j) j
    rw [show q + (j + 1) = q + j + 1 by omega]
    have hnat : (j + 1) * (q + j + 1).choose (j + 1) = (q + j + 1) * (q + j).choose j := by linarith
    exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ q + (j + 1))
  have hpos2 : (0 : ℚ) < (((q + j).choose j : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ q + j)
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hpow : (2 : ℚ) ^ (j + 1) = 2 * (2 : ℚ) ^ j := by ring
  rw [hpow]
  have h2j : 2 * ((j + 1 : ℕ) : ℚ) ≤ ((q + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * (j + 1) ≤ q + j + 1)
  have hmul : 2 * ((j + 1 : ℕ) : ℚ) * (((q + j).choose j : ℕ) : ℚ) ≤
      ((j + 1 : ℕ) : ℚ) * (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right h2j hpos2.le
  have hposj : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
  have hcancel : 2 * (((q + j).choose j : ℕ) : ℚ) ≤ (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) := by
    nlinarith
  nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ j by positivity]

lemma delta_step_ge_of_ge {q j : ℕ} (hj : q ≤ j) : delta q j ≤ delta q (j + 1) := by
  unfold delta xval
  have hid : ((j + 1 : ℕ) : ℚ) * (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) =
      ((q + j + 1 : ℕ) : ℚ) * (((q + j).choose j : ℕ) : ℚ) := by
    have h := Nat.add_one_mul_choose_eq (q + j) j
    rw [show q + (j + 1) = q + j + 1 by omega]
    have hnat : (j + 1) * (q + j + 1).choose (j + 1) = (q + j + 1) * (q + j).choose j := by linarith
    exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : j + 1 ≤ q + (j + 1))
  have hpos2 : (0 : ℚ) < (((q + j).choose j : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : j ≤ q + j)
  rw [div_le_div_iff₀ hpos2 hpos1]
  have hpow : (2 : ℚ) ^ (j + 1) = 2 * (2 : ℚ) ^ j := by ring
  rw [hpow]
  have h2j : ((q + j + 1 : ℕ) : ℚ) ≤ 2 * ((j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : q + j + 1 ≤ 2 * (j + 1))
  have hmul : ((j + 1 : ℕ) : ℚ) * (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) ≤
      2 * ((j + 1 : ℕ) : ℚ) * (((q + j).choose j : ℕ) : ℚ) := by
    rw [hid]
    exact mul_le_mul_of_nonneg_right h2j hpos2.le
  have hposj : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by positivity
  have hcancel : (((q + (j + 1)).choose (j + 1) : ℕ) : ℚ) ≤ 2 * (((q + j).choose j : ℕ) : ℚ) := by
    nlinarith
  nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ j by positivity]

lemma delta_le_max_endpoints {q a b i : ℕ} (ha : a ≤ i) (hb : i ≤ b) (hqb : q ≤ b) :
    delta q i ≤ max (delta q a) (delta q b) := by
  by_cases hiq : i ≤ q
  · refine le_max_of_le_left ?_
    induction i, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ k hka ih => exact (delta_step_le_of_lt (by omega)).trans (ih (by omega) (by omega))
  · refine le_max_of_le_right ?_
    have hqi : q ≤ i := by omega
    clear hiq
    induction b, hb using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (ih (by omega)).trans (delta_step_ge_of_ge (by omega))

lemma nine_pow_le_choose {q k : ℕ} (h : 8 * k ≤ q) : 9 ^ k ≤ (q + k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hid : (k + 1) * (q + (k + 1)).choose (k + 1) = (q + k + 1) * (q + k).choose k := by
      rw [show q + (k + 1) = q + k + 1 by omega]
      linarith [Nat.add_one_mul_choose_eq (q + k) k]
    have hge : 9 * (k + 1) ≤ q + k + 1 := by omega
    have hmul : (k + 1) * (9 ^ (k + 1)) ≤ (k + 1) * (q + (k + 1)).choose (k + 1) := by
      rw [hid, pow_succ']
      calc (k + 1) * (9 * 9 ^ k) = 9 * (k + 1) * 9 ^ k := by ring
        _ ≤ (q + k + 1) * (q + k).choose k := Nat.mul_le_mul hge hih
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma end1_nat : ∀ k, 37 ≤ k → (8 * k + 7) ^ 6 * 2 ^ k ≤ 9 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 4 * (8 * (k + 1) + 7) ≤ 5 * (8 * k + 7) := by omega
    have hpow6 : 4 ^ 6 * (8 * (k + 1) + 7) ^ 6 ≤ 5 ^ 6 * (8 * k + 7) ^ 6 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hlin 6
    have hconst : 2 * 5 ^ 6 ≤ 9 * 4 ^ 6 := by norm_num
    have hmul : 4 ^ 6 * ((8 * (k + 1) + 7) ^ 6 * 2 ^ (k + 1)) ≤ 4 ^ 6 * 9 ^ (k + 1) := by
      calc 4 ^ 6 * ((8 * (k + 1) + 7) ^ 6 * 2 ^ (k + 1))
          = (4 ^ 6 * (8 * (k + 1) + 7) ^ 6) * (2 * 2 ^ k) := by rw [pow_succ' 2 k]; ring
        _ ≤ (5 ^ 6 * (8 * k + 7) ^ 6) * (2 * 2 ^ k) := Nat.mul_le_mul_right _ hpow6
        _ = (2 * 5 ^ 6) * ((8 * k + 7) ^ 6 * 2 ^ k) := by ring
        _ ≤ (9 * 4 ^ 6) * 9 ^ k := Nat.mul_le_mul hconst ih
        _ = 4 ^ 6 * 9 ^ (k + 1) := by rw [pow_succ' 9 k]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

lemma delta_left_endpoint {q : ℕ} (hq : 300 ≤ q) :
    delta q (q / 8) ≤ 1 / (q : ℚ) ^ 6 := by
  let k := q / 8
  have hk37 : 37 ≤ k := by omega
  have h8k : 8 * k ≤ q := by omega
  have hqle : q ≤ 8 * k + 7 := by omega
  have hnat : q ^ 6 * 2 ^ k ≤ (q + k).choose k := by
    calc q ^ 6 * 2 ^ k ≤ (8 * k + 7) ^ 6 * 2 ^ k := by gcongr
      _ ≤ 9 ^ k := end1_nat k hk37
      _ ≤ (q + k).choose k := nine_pow_le_choose h8k
  unfold delta xval
  have hpos1 : (0 : ℚ) < (((q + k).choose k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ q + k)
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hQ : (q : ℚ) ^ 6 * (2 : ℚ) ^ k ≤ (((q + k).choose k : ℕ) : ℚ) := by exact_mod_cast hnat
  linarith

lemma modal_term_le (q : ℕ) : ∀ j ≤ 4 * q,
    (4 * q).choose j * 3 ^ j ≤ (4 * q).choose (3 * q) * 3 ^ (3 * q) := by
  intro j hj
  by_cases h3 : j ≤ 3 * q
  · have hdec : ∀ m, m ≤ 3 * q →
        (4 * q).choose (3 * q - m) * 3 ^ (3 * q - m) ≤ (4 * q).choose (3 * q) * 3 ^ (3 * q) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        refine le_trans ?_ (ih (by omega))
        let k := 3 * q - (m + 1)
        have hk1 : 3 * q - m = k + 1 := by omega
        rw [hk1]
        have hid := choose_succ_mul (4 * q) k
        have hge : k + 1 ≤ 3 * (4 * q - k) := by omega
        have hmul : (k + 1) * ((4 * q).choose k * 3 ^ k) ≤
            (k + 1) * ((4 * q).choose (k + 1) * 3 ^ (k + 1)) := by
          rw [pow_succ' 3 k]
          calc (k + 1) * ((4 * q).choose k * 3 ^ k)
              ≤ 3 * (4 * q - k) * ((4 * q).choose k * 3 ^ k) := Nat.mul_le_mul_right _ hge
            _ = 3 * ((4 * q - k) * (4 * q).choose k) * 3 ^ k := by ring
            _ = 3 * ((k + 1) * (4 * q).choose (k + 1)) * 3 ^ k := by rw [hid]
            _ = (k + 1) * ((4 * q).choose (k + 1) * (3 * 3 ^ k)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hsub : 3 * q - (3 * q - j) = j := by omega
    simpa [hsub] using hdec (3 * q - j) (by omega)
  · have h3j : 3 * q ≤ j := by omega
    clear h3
    induction j, h3j using Nat.le_induction with
    | base => exact le_rfl
    | succ k h3k ih =>
      refine le_trans ?_ (ih (by omega))
      have hid := choose_succ_mul (4 * q) k
      have hle : 3 * (4 * q - k) ≤ k + 1 := by omega
      have hmul : (k + 1) * ((4 * q).choose (k + 1) * 3 ^ (k + 1)) ≤
          (k + 1) * ((4 * q).choose k * 3 ^ k) := by
        rw [pow_succ' 3 k]
        calc (k + 1) * ((4 * q).choose (k + 1) * (3 * 3 ^ k))
            = 3 * ((k + 1) * (4 * q).choose (k + 1)) * 3 ^ k := by ring
          _ = 3 * ((4 * q - k) * (4 * q).choose k) * 3 ^ k := by rw [hid]
          _ = (3 * (4 * q - k)) * ((4 * q).choose k * 3 ^ k) := by ring
          _ ≤ (k + 1) * ((4 * q).choose k * 3 ^ k) := Nat.mul_le_mul_right _ hle
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma end2_nat : ∀ q, 300 ≤ q → q ^ 6 * (4 * q + 1) * 27 ^ q ≤ 32 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 : 300 ^ 6 * (4 * 300 + 1) ≤ 2 ^ 60 := by norm_num
    have h2 : 2 * 27 ^ 5 ≤ 32 ^ 5 := by norm_num
    have h3 : (2 * 27 ^ 5) ^ 60 ≤ (32 ^ 5) ^ 60 := Nat.pow_le_pow_left h2 60
    calc 300 ^ 6 * (4 * 300 + 1) * 27 ^ 300
        ≤ 2 ^ 60 * 27 ^ 300 := Nat.mul_le_mul_right _ h1
      _ = (2 * 27 ^ 5) ^ 60 := by rw [mul_pow, ← pow_mul]
      _ ≤ (32 ^ 5) ^ 60 := h3
      _ = 32 ^ 300 := by rw [← pow_mul]
  | succ q hq ih =>
    have h1 : 50 * (q + 1) ≤ 51 * q := by omega
    have h2 : 50 * (4 * (q + 1) + 1) ≤ 51 * (4 * q + 1) := by omega
    have hpow6 : 50 ^ 6 * (q + 1) ^ 6 ≤ 51 ^ 6 * q ^ 6 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h1 6
    have hpow7 : 50 ^ 7 * ((q + 1) ^ 6 * (4 * (q + 1) + 1)) ≤ 51 ^ 7 * (q ^ 6 * (4 * q + 1)) := by
      calc 50 ^ 7 * ((q + 1) ^ 6 * (4 * (q + 1) + 1))
          = (50 ^ 6 * (q + 1) ^ 6) * (50 * (4 * (q + 1) + 1)) := by ring
        _ ≤ (51 ^ 6 * q ^ 6) * (51 * (4 * q + 1)) := Nat.mul_le_mul hpow6 h2
        _ = 51 ^ 7 * (q ^ 6 * (4 * q + 1)) := by ring
    have hconst : 27 * 51 ^ 7 ≤ 32 * 50 ^ 7 := by norm_num
    have hmul : 50 ^ 7 * ((q + 1) ^ 6 * (4 * (q + 1) + 1) * 27 ^ (q + 1)) ≤ 50 ^ 7 * 32 ^ (q + 1) := by
      calc 50 ^ 7 * ((q + 1) ^ 6 * (4 * (q + 1) + 1) * 27 ^ (q + 1))
          = (50 ^ 7 * ((q + 1) ^ 6 * (4 * (q + 1) + 1))) * (27 * 27 ^ q) := by rw [pow_succ' 27 q]; ring
        _ ≤ (51 ^ 7 * (q ^ 6 * (4 * q + 1))) * (27 * 27 ^ q) := Nat.mul_le_mul_right _ hpow7
        _ = (27 * 51 ^ 7) * (q ^ 6 * (4 * q + 1) * 27 ^ q) := by ring
        _ ≤ (32 * 50 ^ 7) * 32 ^ q := Nat.mul_le_mul hconst ih
        _ = 50 ^ 7 * 32 ^ (q + 1) := by rw [pow_succ' 32 q]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

lemma delta_right_endpoint {q : ℕ} (hq : 300 ≤ q) :
    delta q (3 * q) ≤ 1 / (q : ℚ) ^ 6 := by
  have hbinom : 4 ^ (4 * q) ≤ (4 * q + 1) * ((4 * q).choose (3 * q) * 3 ^ (3 * q)) := by
    have hadd : (3 + 1 : ℕ) ^ (4 * q) =
        ∑ j ∈ Finset.range (4 * q + 1), 3 ^ j * 1 ^ (4 * q - j) * (4 * q).choose j :=
      add_pow 3 1 (4 * q)
    have hsum : ∑ j ∈ Finset.range (4 * q + 1), 3 ^ j * 1 ^ (4 * q - j) * (4 * q).choose j ≤
        ∑ _j ∈ Finset.range (4 * q + 1), (4 * q).choose (3 * q) * 3 ^ (3 * q) := by
      refine sum_le_sum fun j hj => ?_
      rw [one_pow, mul_one, mul_comm (3 ^ j)]
      exact modal_term_le q j (by simp only [mem_range] at hj; omega)
    rw [sum_const, card_range, smul_eq_mul] at hsum
    simpa [show 3 + 1 = 4 by norm_num, hadd] using hsum
  have h232 : 2 ^ (3 * q) * 32 ^ q ≤ (4 * q + 1) * (4 * q).choose (3 * q) * 27 ^ q := by
    have hl : 2 ^ (3 * q) * 32 ^ q = 4 ^ (4 * q) := by
      rw [show 32 = 2 ^ 5 by norm_num, show 4 = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    have hr : 3 ^ (3 * q) = 27 ^ q := by
      rw [show 27 = 3 ^ 3 by norm_num, ← pow_mul]
    rw [hl, ← hr]
    linarith
  have hnat : q ^ 6 * 2 ^ (3 * q) ≤ (4 * q).choose (3 * q) := by
    have hmul : q ^ 6 * 2 ^ (3 * q) * 32 ^ q ≤ (4 * q).choose (3 * q) * 32 ^ q := by
      calc q ^ 6 * 2 ^ (3 * q) * 32 ^ q
          = q ^ 6 * (2 ^ (3 * q) * 32 ^ q) := by ring
        _ ≤ q ^ 6 * ((4 * q + 1) * (4 * q).choose (3 * q) * 27 ^ q) := Nat.mul_le_mul_left _ h232
        _ = (4 * q).choose (3 * q) * (q ^ 6 * (4 * q + 1) * 27 ^ q) := by ring
        _ ≤ (4 * q).choose (3 * q) * 32 ^ q := Nat.mul_le_mul_left _ (end2_nat q hq)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  unfold delta xval
  rw [show q + 3 * q = 4 * q by omega]
  have hpos1 : (0 : ℚ) < (((4 * q).choose (3 * q) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 * q ≤ 4 * q)
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hQ : (q : ℚ) ^ 6 * (2 : ℚ) ^ (3 * q) ≤ (((4 * q).choose (3 * q) : ℕ) : ℚ) := by exact_mod_cast hnat
  linarith

lemma delta_le_inv_q6 {q i : ℕ} (hq : 300 ≤ q) (hlo : q / 8 < i) (hhi : i ≤ 3 * q) :
    delta q i ≤ 1 / (q : ℚ) ^ 6 := by
  have h := delta_le_max_endpoints (q := q) (a := q / 8) (b := 3 * q) (i := i)
    (by omega) hhi (by omega)
  exact h.trans (max_le (delta_left_endpoint hq) (delta_right_endpoint hq))

/-! ### Explicit bounds on sVal q t (t ≤ 3) and aa q 3 -/

lemma choose_three_eq (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h1 := choose_succ_mul n 2
  have h2 := choose_succ_mul n 1
  have h3 : n.choose 1 = n := Nat.choose_one_right n
  have h4 : 2 * n.choose 2 = n * (n - 1) := by
    rw [h3] at h2; linarith
  nlinarith

lemma sVal_one (q : ℕ) : sVal q 1 = 1 - 1 / (q : ℚ) := by
  rw [sVal_succ, sVal_zero]
  have hIcc : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc, sum_singleton]
  simp [sVal_zero]

lemma sVal_two (q : ℕ) :
    sVal q 2 = sVal q 1 - sVal q 1 / ((q + 1 : ℕ) : ℚ) - 4 / (((q + 1 : ℕ) : ℚ) * (q : ℚ)) := by
  rw [sVal_succ]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, sum_pair (by decide)]
  simp only [Nat.sub_self, sVal_zero, Nat.choose_one_right]
  have hch2 : (((q + 1).choose 2 : ℕ) : ℚ) = ((q + 1 : ℕ) : ℚ) * (q : ℚ) / 2 := by
    have h := choose_succ_mul (q + 1) 1
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
    have hQ : 2 * (((q + 1).choose 2 : ℕ) : ℚ) = (q : ℚ) * ((q + 1 : ℕ) : ℚ) := by exact_mod_cast h
    linarith
  rw [hch2]
  ring

lemma sVal_three (q : ℕ) (hq : 1 ≤ q) :
    sVal q 3 = sVal q 2 - sVal q 2 / ((q + 2 : ℕ) : ℚ) -
      4 * sVal q 1 / (((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ)) -
      24 / (((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ) * (q : ℚ)) := by
  rw [sVal_succ]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, sum_insert (by decide), sum_pair (by decide)]
  simp only [Nat.sub_self, sVal_zero, Nat.choose_one_right]
  have hch2 : (((q + 2).choose 2 : ℕ) : ℚ) = ((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ) / 2 := by
    have h := choose_succ_mul (q + 2) 1
    simp only [Nat.choose_one_right, show q + 2 - 1 = q + 1 by omega] at h
    have hQ : 2 * (((q + 2).choose 2 : ℕ) : ℚ) = ((q + 1 : ℕ) : ℚ) * ((q + 2 : ℕ) : ℚ) := by exact_mod_cast h
    linarith
  have hch3 : (((q + 2).choose 3 : ℕ) : ℚ) =
      ((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ) * (q : ℚ) / 6 := by
    have h := choose_three_eq (q + 2)
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega] at h
    have hQ : 6 * (((q + 2).choose 3 : ℕ) : ℚ) =
        ((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ) * (q : ℚ) := by exact_mod_cast h
    linarith
  rw [hch2, hch3]
  ring

lemma sVal_bounds {q : ℕ} (hq : 300 ≤ q) :
    (∀ t ≤ 3, 0 < sVal q t) ∧ sVal q 3 ≤ sVal q 2 ∧ sVal q 2 ≤ sVal q 1 ∧
      sVal q 1 ≤ 1 ∧ 1 - sVal q 3 ≤ 4 / (q : ℚ) := by
  have hqQ : (300 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hs0 : sVal q 0 = 1 := sVal_zero q
  have hs1 : sVal q 1 = 1 - 1 / (q : ℚ) := sVal_one q
  have hs1_le1 : sVal q 1 ≤ 1 := by
    rw [hs1]
    have hpos1 : (0 : ℚ) < 1 / (q : ℚ) := by positivity
    linarith
  have hs1_pos : 0 < sVal q 1 := by
    rw [hs1, sub_pos, div_lt_one hqpos]; linarith
  have hs2 := sVal_two q
  have hq1 : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
  have hq2 : ((q + 2 : ℕ) : ℚ) = (q : ℚ) + 2 := by push_cast; ring
  have hs2_le : sVal q 2 ≤ sVal q 1 := by
    rw [hs2]
    have h1 : 0 ≤ sVal q 1 / ((q + 1 : ℕ) : ℚ) := div_nonneg hs1_pos.le (by positivity)
    have h2 : 0 ≤ 4 / (((q + 1 : ℕ) : ℚ) * (q : ℚ)) := by positivity
    linarith
  have hs1m2 : sVal q 1 - sVal q 2 ≤ 1 / (q : ℚ) + 4 / (q : ℚ) ^ 2 := by
    rw [hs2, hq1]
    have h1 : sVal q 1 / ((q : ℚ) + 1) ≤ 1 / (q : ℚ) := by
      rw [div_le_div_iff₀ (by linarith) hqpos]; nlinarith
    have h2 : 4 / (((q : ℚ) + 1) * (q : ℚ)) ≤ 4 / (q : ℚ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hs2_pos : 0 < sVal q 2 := by
    have h2q : (2 : ℚ) / (q : ℚ) = 1 / (q : ℚ) + 1 / (q : ℚ) := by ring
    have : 1 - sVal q 2 ≤ 2 / (q : ℚ) + 4 / (q : ℚ) ^ 2 := by linarith [hs1, h2q]
    have hsmall : 2 / (q : ℚ) + 4 / (q : ℚ) ^ 2 < 1 := by
      have h1 : 2 / (q : ℚ) ≤ 2 / 300 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqQ
      have h2 : 4 / (q : ℚ) ^ 2 ≤ 4 / 300 ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
      linarith
    linarith
  have hs3 := sVal_three q (by omega)
  have hs3_le : sVal q 3 ≤ sVal q 2 := by
    rw [hs3]
    have h1 : 0 ≤ sVal q 2 / ((q + 2 : ℕ) : ℚ) := div_nonneg hs2_pos.le (by positivity)
    have h2 : 0 ≤ 4 * sVal q 1 / (((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ)) :=
      div_nonneg (mul_nonneg (by norm_num) hs1_pos.le) (by positivity)
    have h3 : 0 ≤ 24 / (((q + 2 : ℕ) : ℚ) * ((q + 1 : ℕ) : ℚ) * (q : ℚ)) := by positivity
    linarith
  have hs2m3 : sVal q 2 - sVal q 3 ≤ 1 / (q : ℚ) + 4 / (q : ℚ) ^ 2 + 24 / (q : ℚ) ^ 3 := by
    rw [hs3, hq1, hq2]
    have hs2_le1 : sVal q 2 ≤ 1 := hs2_le.trans hs1_le1
    have h1 : sVal q 2 / ((q : ℚ) + 2) ≤ 1 / (q : ℚ) := by
      rw [div_le_div_iff₀ (by linarith) hqpos]; nlinarith
    have h2 : 4 * sVal q 1 / (((q : ℚ) + 2) * ((q : ℚ) + 1)) ≤ 4 / (q : ℚ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 24 / (((q : ℚ) + 2) * ((q : ℚ) + 1) * (q : ℚ)) ≤ 24 / (q : ℚ) ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have h1m3 : 1 - sVal q 3 ≤ 4 / (q : ℚ) := by
    have htail : 8 / (q : ℚ) ^ 2 + 24 / (q : ℚ) ^ 3 ≤ 1 / (q : ℚ) := by
      have h1 : 8 / (q : ℚ) ^ 2 ≤ 8 / (300 * (q : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 24 / (q : ℚ) ^ 3 ≤ 24 / (300 ^ 2 * (q : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h3 : 8 / (300 * (q : ℚ)) + 24 / (300 ^ 2 * (q : ℚ)) ≤ 1 / (q : ℚ) := by
        rw [show 8 / (300 * (q : ℚ)) = (8 / 300) / (q : ℚ) by ring,
            show 24 / (300 ^ 2 * (q : ℚ)) = (24 / 300 ^ 2) / (q : ℚ) by ring, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) hqpos.le
      linarith
    have h4q : (4 : ℚ) / (q : ℚ) = 1 / (q : ℚ) + 1 / (q : ℚ) + 1 / (q : ℚ) + 1 / (q : ℚ) := by ring
    have h8q : (8 : ℚ) / (q : ℚ) ^ 2 = 4 / (q : ℚ) ^ 2 + 4 / (q : ℚ) ^ 2 := by ring
    linarith [hs1, h4q, h8q]
  have hs3_pos : 0 < sVal q 3 := by
    have h4q : 4 / (q : ℚ) < 1 := by rw [div_lt_one hqpos]; linarith
    linarith
  refine ⟨fun t ht => ?_, hs3_le, hs2_le, hs1_le1, h1m3⟩
  interval_cases t
  · rw [hs0]; norm_num
  · exact hs1_pos
  · exact hs2_pos
  · exact hs3_pos

lemma aa_three_eq_sVal {q : ℕ} (hq : 300 ≤ q) : aa q 3 = sVal q 3 := by
  have hsb := sVal_bounds hq
  have hs1 := hsb.1 1 (by omega)
  have hs2 := hsb.1 2 (by omega)
  have hb1 : bb q 1 = (q : ℚ) / ((q : ℚ) + 1) := by
    rw [bb_succ, bb_zero, if_neg (by omega)]
    have hC0 : CC q 0 = 0 := by
      unfold CC Cval
      simp
    rw [hC0]; ring
  have hw21 : ww q 2 1 = (q : ℚ) / ((q : ℚ) + 1) := by
    rw [ww_succ_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
    simpa [ww_zero_eq_bb] using hb1
  have hw22 : ww q 2 2 = 1 := (ww_diag_one q 2).1
  have h1 : 1 ≤ ww q 2 1 / sVal q 2 := by
    rw [le_div_iff₀ hs2, one_mul, hw21]
    have hs1_eq := sVal_one q
    have hqQ : (300 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hlt : 1 - 1 / (q : ℚ) ≤ (q : ℚ) / ((q : ℚ) + 1) := by
      have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
      have hq1pos : (0 : ℚ) < (q : ℚ) + 1 := by linarith
      rw [sub_le_iff_le_add, div_add_div _ _ hq1pos.ne' hqpos.ne', le_div_iff₀ (mul_pos hq1pos hqpos)]
      nlinarith
    linarith [hsb.2.2.1]
  have h2 : 1 ≤ ww q 2 2 / sVal q 1 := by
    rw [le_div_iff₀ hs1, one_mul, hw22]
    exact hsb.2.2.2.1
  rw [aa_three, min_eq_left (le_min h1 h2), mul_one]

/-! ### Block 4: Section 6 Cost Bounds, Positivity Induction, and Final Theorem -/

lemma sum_pow_two_Icc {a b : ℕ} (hab : a ≤ b) :
    ∑ v ∈ Finset.Icc a b, (2 : ℚ) ^ v = (2 : ℚ) ^ (b + 1) - (2 : ℚ) ^ a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    ring
  | succ b hab ih =>
    have hIcc : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext v; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
    ring

lemma ff_le_inv_32 (q : ℕ) : ∀ k ℓ, ff q k ℓ ≤ 1 / 32 := by
  suffices ∀ m, ∀ k ≤ m, ∀ ℓ, ff q k ℓ ≤ 1 / 32 by
    intro k ℓ; exact this k k le_rfl ℓ
  intro m
  induction m with
  | zero =>
    intro k hk ℓ
    have hk0 : k = 0 := by omega
    subst hk0; rw [ff_zero]; norm_num
  | succ m ih =>
    intro k hkm ℓ
    by_cases hle : k ≤ m
    · exact ih k hle ℓ
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      by_cases h7 : m + 1 ≤ 7
      · rw [ff_eq_zero_of_le7 h7]; norm_num
      · rw [ff_succ]
        split_ifs with hcond
        · refine max_le (ih m le_rfl ℓ) ?_
          unfold Hsum HsumVal
          rw [if_pos ⟨hcond.1, hcond.2.1⟩]
          simp only [Nat.add_sub_cancel]
          have hsum_le : ∑ v ∈ Finset.Icc 3 m, (2 : ℚ) ^ v * (row q v).f ℓ ≤
              ((2 : ℚ) ^ (m + 1) - 256) / 32 := by
            by_cases hm7 : m ≤ 7
            · have hzero : ∑ v ∈ Finset.Icc 3 m, (2 : ℚ) ^ v * (row q v).f ℓ = 0 := by
                refine sum_eq_zero fun v hv => ?_
                have : ff q v ℓ = 0 := ff_eq_zero_of_le7 (by simp only [mem_Icc] at hv; omega)
                change (2 : ℚ) ^ v * ff q v ℓ = 0
                rw [this, mul_zero]
              rw [hzero]
              have hm8 : m = 7 := by omega
              subst hm8; norm_num
            · have hsplit : Finset.Icc 3 m = Finset.Icc 3 7 ∪ Finset.Icc 8 m := by
                ext v; simp only [mem_Icc, mem_union]; omega
              have hdisj : Disjoint (Finset.Icc 3 7) (Finset.Icc 8 m) := by
                rw [disjoint_left]; intro v h1 h2; simp only [mem_Icc] at h1 h2; omega
              rw [hsplit, sum_union hdisj]
              have h1 : ∑ v ∈ Finset.Icc 3 7, (2 : ℚ) ^ v * (row q v).f ℓ = 0 :=
                sum_eq_zero fun v hv => by
                  change (2 : ℚ) ^ v * ff q v ℓ = 0
                  rw [ff_eq_zero_of_le7 (mem_Icc.mp hv).2, mul_zero]
              rw [h1, zero_add]
              calc ∑ v ∈ Finset.Icc 8 m, (2 : ℚ) ^ v * (row q v).f ℓ
                  ≤ ∑ v ∈ Finset.Icc 8 m, (2 : ℚ) ^ v * (1 / 32) :=
                    sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
                      (ih v (mem_Icc.mp hv).2 ℓ) (by positivity)
                _ = (∑ v ∈ Finset.Icc 8 m, (2 : ℚ) ^ v) * (1 / 32) := by rw [← sum_mul]
                _ = ((2 : ℚ) ^ (m + 1) - (2 : ℚ) ^ 8) * (1 / 32) := by
                    rw [sum_pow_two_Icc (by omega)]
                _ = ((2 : ℚ) ^ (m + 1) - 256) / 32 := by norm_num; ring
          have hpos : (0 : ℚ) < (2 : ℚ) ^ (m + 1) := by positivity
          calc ((2 : ℚ) ^ (m + 1))⁻¹ * (8 + ∑ v ∈ Finset.Icc 3 m, (2 : ℚ) ^ v * (row q v).f ℓ)
              ≤ ((2 : ℚ) ^ (m + 1))⁻¹ * (8 + ((2 : ℚ) ^ (m + 1) - 256) / 32) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 / 32 := by field_simp; ring
        · exact ih m le_rfl ℓ

lemma zz_le_inv_32 {q r : ℕ} (hr : 8 ≤ r) (ℓ : ℕ) : zz q r ℓ ≤ 1 / 32 := by
  unfold zz zVal HsumVal
  split_ifs
  · have hsum_le : ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ ≤
        ((2 : ℚ) ^ r - 256) / 32 := by
      by_cases hr8 : r = 8
      · subst hr8
        have hzero : ∑ v ∈ Finset.Icc 3 7, (2 : ℚ) ^ v * (row q v).f ℓ = 0 :=
          sum_eq_zero fun v hv => by
            change (2 : ℚ) ^ v * ff q v ℓ = 0
            rw [ff_eq_zero_of_le7 (mem_Icc.mp hv).2, mul_zero]
        rw [show 8 - 1 = 7 by omega, hzero]; norm_num
      · have hsplit : Finset.Icc 3 (r - 1) = Finset.Icc 3 7 ∪ Finset.Icc 8 (r - 1) := by
          ext v; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 3 7) (Finset.Icc 8 (r - 1)) := by
          rw [disjoint_left]; intro v h1 h2; simp only [mem_Icc] at h1 h2; omega
        rw [hsplit, sum_union hdisj]
        have h1 : ∑ v ∈ Finset.Icc 3 7, (2 : ℚ) ^ v * (row q v).f ℓ = 0 :=
          sum_eq_zero fun v hv => by
            change (2 : ℚ) ^ v * ff q v ℓ = 0
            rw [ff_eq_zero_of_le7 (mem_Icc.mp hv).2, mul_zero]
        rw [h1, zero_add]
        calc ∑ v ∈ Finset.Icc 8 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ
            ≤ ∑ v ∈ Finset.Icc 8 (r - 1), (2 : ℚ) ^ v * (1 / 32) :=
              sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (ff_le_inv_32 q v ℓ) (by positivity)
          _ = (∑ v ∈ Finset.Icc 8 (r - 1), (2 : ℚ) ^ v) * (1 / 32) := by rw [← sum_mul]
          _ = ((2 : ℚ) ^ r - (2 : ℚ) ^ 8) * (1 / 32) := by
              rw [sum_pow_two_Icc (by omega), show r - 1 + 1 = r by omega]
          _ = ((2 : ℚ) ^ r - 256) / 32 := by norm_num; ring
    have hpos : (0 : ℚ) < (2 : ℚ) ^ r := by positivity
    calc ((2 : ℚ) ^ r)⁻¹ * (8 + ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ)
        ≤ ((2 : ℚ) ^ r)⁻¹ * (8 + ((2 : ℚ) ^ r - 256) / 32) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 32 := by field_simp; ring
  · norm_num

lemma zz_le_one {q r : ℕ} (hr : 3 ≤ r) (ℓ : ℕ) : zz q r ℓ ≤ 1 := by
  by_cases h8 : 8 ≤ r
  · exact (zz_le_inv_32 h8 ℓ).trans (by norm_num)
  · unfold zz zVal HsumVal
    split_ifs
    · have hzero : ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ = 0 :=
        sum_eq_zero fun v hv => by
          change (2 : ℚ) ^ v * ff q v ℓ = 0
          rw [ff_eq_zero_of_le7 (by simp only [mem_Icc] at hv; omega), mul_zero]
      rw [hzero, add_zero]
      have h8le : (8 : ℚ) ≤ (2 : ℚ) ^ r := by
        have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
        exact_mod_cast this
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact h8le
    · norm_num

def fz (q r ℓ : ℕ) : ℚ := if 3 ≤ r then max (ff q r ℓ) (zz q r ℓ) else ff q r ℓ

lemma fz_nonneg (q r ℓ : ℕ) : 0 ≤ fz q r ℓ := by
  unfold fz; split_ifs; exact le_max_of_le_left (ff_nonneg q r ℓ); exact ff_nonneg q r ℓ

lemma ff_le_fz (q r ℓ : ℕ) : ff q r ℓ ≤ fz q r ℓ := by
  unfold fz; split_ifs; exact le_max_left _ _; exact le_rfl

lemma zz_le_fz {q r : ℕ} (hr : 3 ≤ r) (ℓ : ℕ) : zz q r ℓ ≤ fz q r ℓ := by
  unfold fz; rw [if_pos hr]; exact le_max_right _ _

lemma fz_le_one (q r ℓ : ℕ) : fz q r ℓ ≤ 1 := by
  unfold fz
  split_ifs with hr
  · exact max_le ((ff_le_inv_32 q r ℓ).trans (by norm_num)) (zz_le_one hr ℓ)
  · exact (ff_le_inv_32 q r ℓ).trans (by norm_num)

lemma fz_le_inv_32 {q r : ℕ} (hr : 8 ≤ r) (ℓ : ℕ) : fz q r ℓ ≤ 1 / 32 := by
  unfold fz; rw [if_pos (by omega)]
  exact max_le (ff_le_inv_32 q r ℓ) (zz_le_inv_32 hr ℓ)

lemma fz_eq_zero_of_out {q r ℓ : ℕ} (h : ℓ = 0 ∨ 4 ≤ ℓ) : fz q r ℓ = 0 := by
  unfold fz
  rw [ff_eq_zero_of_out h, zz_eq_zero_of_out h]
  split_ifs <;> simp

lemma aa_le_one {q R : ℕ} (hq : 300 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k) :
    ∀ k ≤ R, aa q k ≤ 1 := by
  have hsb := sVal_bounds hq
  intro k
  induction k with
  | zero => intro _; rw [aa_zero]; norm_num
  | succ k ih =>
    intro hk
    by_cases h3 : k + 1 < 3
    · have hk2 : k < 2 := by omega
      interval_cases k <;> simp [aa_one, aa_two]
    · by_cases heq3 : k + 1 = 3
      · have hk2 : k = 2 := by omega
        subst hk2
        rw [aa_three_eq_sVal hq]
        exact hsb.2.1.trans (hsb.2.2.1.trans hsb.2.2.2.1)
      · exact (aa_le_prev hsb.1 hb (by omega) (by omega)).trans (ih (by omega))

lemma ww_bounds {q R : ℕ} (hq : 300 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
    ∀ k ≤ R, (∀ i, ww q k i ≤ 1 + (i : ℚ) / (q : ℚ)) ∧ (∀ i, k ≤ i + 2 → ww q k i ≤ 1) := by
  have hb0 : ∀ k ≤ R, 0 ≤ bb q k := fun k hk => (hb k hk).1
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i => ?_, fun i _ => ?_⟩
    · rw [ww_zero]; split_ifs
      · have : (0 : ℚ) ≤ (i : ℚ) / (q : ℚ) := by positivity
        linarith
      · positivity
    · rw [ww_zero]; split_ifs <;> norm_num
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    constructor
    · intro i
      cases i with
      | zero => rw [ww_succ_zero]; simp [(hb (k + 1) hk).2]
      | succ i =>
        rw [ww_succ_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        have hprev := ih1 i
        split_ifs with h1 h2
        · have ha1 : aa q (k + 1 - (i + 1)) ≤ 1 := aa_le_one hq hb0 _ (by omega)
          have hdiv : aa q (k + 1 - (i + 1)) / ((q + (k + 1 - (i + 1)) : ℕ) : ℚ) ≤ 1 / (q : ℚ) := by
            have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
            have hqle : (q : ℚ) ≤ ((q + (k + 1 - (i + 1)) : ℕ) : ℚ) := by exact_mod_cast (by omega : q ≤ q + (k + 1 - (i + 1)))
            calc aa q (k + 1 - (i + 1)) / ((q + (k + 1 - (i + 1)) : ℕ) : ℚ)
                ≤ 1 / ((q + (k + 1 - (i + 1)) : ℕ) : ℚ) := div_le_div_of_nonneg_right ha1 (by positivity)
              _ ≤ 1 / (q : ℚ) := div_le_div_of_nonneg_left zero_le_one hqpos hqle
          have hcast : ((i + 1 : ℕ) : ℚ) / (q : ℚ) = (i : ℚ) / (q : ℚ) + 1 / (q : ℚ) := by push_cast; ring
          linarith
        · have hcast : (i : ℚ) / (q : ℚ) ≤ ((i + 1 : ℕ) : ℚ) / (q : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i ≤ i + 1)) (by positivity)
          linarith
        · have hcast : (i : ℚ) / (q : ℚ) ≤ ((i + 1 : ℕ) : ℚ) / (q : ℚ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : i ≤ i + 1)) (by positivity)
          linarith
    · intro i hki
      cases i with
      | zero => rw [ww_succ_zero]; exact (hb (k + 1) hk).2
      | succ i =>
        rw [ww_succ_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        have hprev := ih2 i (by omega)
        split_ifs with h1 h2
        · have hle2 : k + 1 - (i + 1) ≤ 2 := by omega
          have ha0 : aa q (k + 1 - (i + 1)) = 0 := by
            have hm : k + 1 - (i + 1) < 3 := by omega
            interval_cases (k + 1 - (i + 1)) <;> simp [aa_zero, aa_one, aa_two]
          rw [ha0, zero_div, add_zero]
          exact hprev
        · linarith
        · exact hprev

lemma ww_le_nine_halves {q R : ℕ} (hq : 300 ≤ q) (hR : 2 * R < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) {k : ℕ} (hk : k ≤ R) (i : ℕ) :
    ww q k i ≤ 9 / 2 := by
  have hwb := ww_bounds hq hb k hk
  by_cases hnear : k ≤ i + 2
  · exact (hwb.2 i hnear).trans (by norm_num)
  · have hiq : (i : ℚ) / (q : ℚ) ≤ 7 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hnat : i * 2 ≤ 7 * q := by omega
      exact_mod_cast hnat
    linarith [hwb.1 i]

def Wval (q r i : ℕ) : ℚ :=
  ww q r (i - 1) +
    fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i

lemma UU_eq_xval {q r i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hir : i ≤ r + 1) :
    UU q r i = (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * ww q r (i - 1) * xval q (r + 1) i := by
  unfold UU Uval ww xval
  have hid : (i : ℚ) * (((q + (r + 1)).choose i : ℕ) : ℚ) =
      ((q + r + 1 : ℕ) : ℚ) * (((q + r).choose (i - 1) : ℕ) : ℚ) := by
    cases i with
    | zero => omega
    | succ j =>
      rw [show q + (r + 1) = (q + r) + 1 by omega, Nat.add_sub_cancel]
      have h := Nat.add_one_mul_choose_eq (q + r) j
      have hnat : (j + 1) * (q + r + 1).choose (j + 1) = (q + r + 1) * (q + r).choose j := by linarith
      exact_mod_cast hnat
  have hpos1 : (0 : ℚ) < (((q + r).choose (i - 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i - 1 ≤ q + r)
  have hpos2 : (0 : ℚ) < (((q + (r + 1)).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q + (r + 1))
  have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
  have hpow : (2 : ℚ) ^ i = 2 * (2 : ℚ) ^ (i - 1) := by
    have hi' : i = (i - 1) + 1 := by omega
    calc (2 : ℚ) ^ i = (2 : ℚ) ^ ((i - 1) + 1) := by rw [← hi']
      _ = 2 * (2 : ℚ) ^ (i - 1) := by rw [pow_succ']
  field_simp [hpos1.ne', hpos2.ne', hipos.ne']
  rw [hpow]
  linear_combination ((2 : ℚ) ^ (i - 1) * (row q r).w (i - 1) * 2) * hid

lemma VV_eq_xval {q r i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hir : i ≤ r + 1) :
    VV q r i =
      (((q + r + 1 : ℕ) : ℚ) / (2 * ((q + r + 1 - i : ℕ) : ℚ))) * ww q r i * xval q (r + 1) i := by
  unfold VV Vval ww xval
  have hid : ((q + r + 1 - i : ℕ) : ℚ) * (((q + (r + 1)).choose i : ℕ) : ℚ) =
      ((q + r + 1 : ℕ) : ℚ) * (((q + r).choose i : ℕ) : ℚ) := by
    have h := choose_mul_sub_eq (n := q + (r + 1)) (i := i) (by omega)
    rw [show q + (r + 1) - 1 = q + r by omega, show q + (r + 1) - i = q + r + 1 - i by omega] at h
    have h2 : q + (r + 1) = q + r + 1 := by omega
    rw [← h2]; exact_mod_cast h
  have hpos1 : (0 : ℚ) < (((q + r).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q + r)
  have hpos2 : (0 : ℚ) < (((q + (r + 1)).choose i : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ q + (r + 1))
  have hpos3 : (0 : ℚ) < ((q + r + 1 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q + r + 1 - i)
  have hpow : (2 : ℚ) ^ i = 2 * (2 : ℚ) ^ (i - 1) := by
    have hi' : i = (i - 1) + 1 := by omega
    calc (2 : ℚ) ^ i = (2 : ℚ) ^ ((i - 1) + 1) := by rw [← hi']
      _ = 2 * (2 : ℚ) ^ (i - 1) := by rw [pow_succ']
  field_simp [hpos1.ne', hpos2.ne', hpos3.ne']
  rw [hpow]
  linear_combination ((2 : ℚ) ^ (i - 1) * (row q r).w i * 2) * hid

lemma CC_le_sum_Wval {q R r : ℕ} (hq : 300 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k) (hrR : r ≤ R) :
    CC q r ≤ ∑ i ∈ Finset.Icc 2 (r + 1), (1 / 2) * Wval q r i * xval q (r + 1) i := by
  have hsb := sVal_bounds hq
  have hw := (nonneg_aa_ww hsb.1 hb r hrR).2
  unfold CC Cval
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  simp only [mem_Icc] at hi
  have hU_eq := UU_eq_xval (q := q) (r := r) (i := i) (by omega) (by omega) hi.2
  have hV_eq := VV_eq_xval (q := q) (r := r) (i := i) (by omega) (by omega) hi.2
  have hU_nn : 0 ≤ UU q r i := by
    rw [hU_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hw _)) (xval_nonneg _ _ _)
  have hV_nn : 0 ≤ VV q r i := by
    rw [hV_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hw _)) (xval_nonneg _ _ _)
  have hmax_le : max ((i : ℚ) * VV q r i - ((i - 1 : ℕ) : ℚ) * UU q r i) 0 ≤ (i : ℚ) * VV q r i := by
    refine max_le ?_ (mul_nonneg (by positivity) hV_nn)
    have : 0 ≤ ((i - 1 : ℕ) : ℚ) * UU q r i := mul_nonneg (by positivity) hU_nn
    linarith
  have hff_le : ff q r (r + 2 - i) ≤ fz q r (r + 2 - i) := ff_le_fz q r _
  have hstep1 : ((q + r + 1 : ℚ)⁻¹) * (((i - 1 : ℕ) : ℚ) * UU q r i +
      (row q r).f (r + 2 - i) * max ((i : ℚ) * VV q r i - ((i - 1 : ℕ) : ℚ) * UU q r i) 0) ≤
      ((q + r + 1 : ℚ)⁻¹) * (((i - 1 : ℕ) : ℚ) * UU q r i + fz q r (r + 2 - i) * ((i : ℚ) * VV q r i)) := by
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    calc ff q r (r + 2 - i) * max ((i : ℚ) * VV q r i - ((i - 1 : ℕ) : ℚ) * UU q r i) 0
        ≤ ff q r (r + 2 - i) * ((i : ℚ) * VV q r i) :=
          mul_le_mul_of_nonneg_left hmax_le (ff_nonneg q r _)
      _ ≤ fz q r (r + 2 - i) * ((i : ℚ) * VV q r i) :=
          mul_le_mul_of_nonneg_right hff_le (mul_nonneg (by positivity) hV_nn)
  refine hstep1.trans ?_
  have hcast : ((q + r + 1 : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
  have hnpos : (0 : ℚ) < (q + r + 1 : ℚ) := by positivity
  have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
  have hsubpos : (0 : ℚ) < ((q + r + 1 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q + r + 1 - i)
  have him1 : ((i - 1 : ℕ) : ℚ) ≤ (i : ℚ) := by exact_mod_cast (by omega : i - 1 ≤ i)
  have hterm1 : ((q + r + 1 : ℚ)⁻¹) * (((i - 1 : ℕ) : ℚ) * UU q r i) ≤
      (1 / 2) * ww q r (i - 1) * xval q (r + 1) i := by
    rw [hU_eq, hcast]
    have hsimp : (q + r + 1 : ℚ)⁻¹ * (((i - 1 : ℕ) : ℚ) * ((q + r + 1 : ℚ) / (2 * (i : ℚ)) * ww q r (i - 1) * xval q (r + 1) i)) =
        (((i - 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * (ww q r (i - 1) * xval q (r + 1) i) := by
      field_simp [hnpos.ne', hipos.ne']
    rw [hsimp]
    have hfrac : ((i - 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hnn : 0 ≤ ww q r (i - 1) * xval q (r + 1) i := mul_nonneg (hw _) (xval_nonneg _ _ _)
    calc (((i - 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * (ww q r (i - 1) * xval q (r + 1) i)
        ≤ (1 / 2) * (ww q r (i - 1) * xval q (r + 1) i) := mul_le_mul_of_nonneg_right hfrac hnn
      _ = (1 / 2) * ww q r (i - 1) * xval q (r + 1) i := by ring
  have hterm2 : ((q + r + 1 : ℚ)⁻¹) * (fz q r (r + 2 - i) * ((i : ℚ) * VV q r i)) =
      (1 / 2) * (fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i) * xval q (r + 1) i := by
    rw [hV_eq, hcast]
    field_simp [hnpos.ne', hsubpos.ne']
  rw [mul_add]
  unfold Wval
  linarith

lemma TT_le_sum_Wval {q R r : ℕ} (hq : 300 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k)
    (hr3 : 3 ≤ r) (hrR : r ≤ R) :
    TT q r ≤ ∑ i ∈ Finset.Icc 2 (r + 1),
      (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i := by
  have hsb := sVal_bounds hq
  have hw := (nonneg_aa_ww hsb.1 hb r hrR).2
  unfold TT Tval
  refine sum_le_sum fun i hi => ?_
  simp only [mem_Icc] at hi
  have hU_eq := UU_eq_xval (q := q) (r := r) (i := i) (by omega) (by omega) hi.2
  have hV_eq := VV_eq_xval (q := q) (r := r) (i := i) (by omega) (by omega) hi.2
  have hU_nn : 0 ≤ UU q r i := by
    rw [hU_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hw _)) (xval_nonneg _ _ _)
  have hV_nn : 0 ≤ VV q r i := by
    rw [hV_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hw _)) (xval_nonneg _ _ _)
  have hcoef_le : (if 3 < r + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) ≤ 1 := by
    split_ifs
    · have : (0 : ℚ) ≤ ((2 : ℚ) ^ (i - 1))⁻¹ := by positivity
      linarith
    · exact le_rfl
  have hmax_le : max (VV q r i - UU q r i) 0 ≤ VV q r i := max_le (by linarith) hV_nn
  have hzz_le : zz q r (r + 2 - i) ≤ fz q r (r + 2 - i) := zz_le_fz hr3 _
  have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
  have hsubpos : (0 : ℚ) < ((q + r + 1 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q + r + 1 - i)
  calc (if 3 < r + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) * Uval (row q) q r i +
        zVal (row q) r (r + 2 - i) * max (Vval (row q) q r i - Uval (row q) q r i) 0
      ≤ 1 * UU q r i + fz q r (r + 2 - i) * VV q r i := by
        refine add_le_add (mul_le_mul_of_nonneg_right hcoef_le hU_nn) ?_
        calc zz q r (r + 2 - i) * max (VV q r i - UU q r i) 0
            ≤ zz q r (r + 2 - i) * VV q r i := mul_le_mul_of_nonneg_left hmax_le (zz_nonneg q r _)
          _ ≤ fz q r (r + 2 - i) * VV q r i := mul_le_mul_of_nonneg_right hzz_le hV_nn
    _ = (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i := by
        rw [hU_eq, hV_eq]
        unfold Wval
        field_simp [hipos.ne', hsubpos.ne']

lemma Wval_bounds {q R r i : ℕ} (hq : 300 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) (hi2 : 2 ≤ i) (hir : i ≤ r + 1) :
    (i ≤ q / 8 → Wval q r i ≤ 13 / 10) ∧
    (Wval q r i ≤ 9 / 2) ∧
    (3 * q < i → r ≤ i + 1 → Wval q r i ≤ 112 / 100) := by
  have hwb := ww_bounds hq hb r hrR
  have hw9 : ∀ j, ww q r j ≤ 9 / 2 := ww_le_nine_halves hq (by omega) hb hrR
  have hsb := sVal_bounds hq
  have hw_nn := (nonneg_aa_ww hsb.1 (fun k hk => (hb k hk).1) r hrR).2
  have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
  have hqle : (q : ℚ) ≤ ((q + r + 1 - i : ℕ) : ℚ) := by exact_mod_cast (by omega : q ≤ q + r + 1 - i)
  refine ⟨?_, ?_, ?_⟩
  · intro hilo
    unfold Wval
    have hw1 : ww q r (i - 1) ≤ 9 / 8 := by
      have h1 := hwb.1 (i - 1)
      have h2 : ((i - 1 : ℕ) : ℚ) / (q : ℚ) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hqpos (by norm_num)]
        have : (i - 1) * 8 ≤ 1 * q := by omega
        exact_mod_cast this
      linarith
    have hw2 : ww q r i ≤ 9 / 8 := by
      have h1 := hwb.1 i
      have h2 : (i : ℚ) / (q : ℚ) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hqpos (by norm_num)]
        have : i * 8 ≤ 1 * q := by omega
        exact_mod_cast this
      linarith
    have hrat : (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ) ≤ 1 / 8 := by
      calc (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)
          ≤ (i : ℚ) / (q : ℚ) := div_le_div_of_nonneg_left (by positivity) hqpos hqle
        _ ≤ 1 / 8 := by
            rw [div_le_div_iff₀ hqpos (by norm_num)]
            have : i * 8 ≤ 1 * q := by omega
            exact_mod_cast this
    have hfz : fz q r (r + 2 - i) ≤ 1 := fz_le_one q r _
    have hmul : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i ≤ 1 * (1 / 8) * (9 / 8) := by
      have h1 : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) ≤ 1 * (1 / 8) :=
        mul_le_mul hfz hrat (by positivity) zero_le_one
      exact mul_le_mul h1 hw2 (hw_nn i) (by norm_num)
    linarith
  · unfold Wval
    by_cases hnear : r ≤ i + 1
    · by_cases hi_lo : i ≤ q / 8
      · have hw1 : ww q r (i - 1) ≤ 1 := hwb.2 (i - 1) (by omega)
        have hw2 : ww q r i ≤ 1 := hwb.2 i (by omega)
        have hrat : (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ) ≤ 1 / 8 := by
          calc (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)
              ≤ (i : ℚ) / (q : ℚ) := div_le_div_of_nonneg_left (by positivity) hqpos hqle
            _ ≤ 1 / 8 := by
                rw [div_le_div_iff₀ hqpos (by norm_num)]
                have : i * 8 ≤ 1 * q := by omega
                exact_mod_cast this
        have hmul : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i ≤ 1 * (1 / 8) * 1 := by
          exact mul_le_mul (mul_le_mul (fz_le_one q r _) hrat (by positivity) zero_le_one) hw2 (hw_nn i) (by norm_num)
        linarith
      · have hr8 : 8 ≤ r := by omega
        have hw1 : ww q r (i - 1) ≤ 1 := hwb.2 (i - 1) (by omega)
        have hw2 : ww q r i ≤ 1 := hwb.2 i (by omega)
        have hrat : (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ) ≤ 7 / 2 := by
          calc (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)
              ≤ (i : ℚ) / (q : ℚ) := div_le_div_of_nonneg_left (by positivity) hqpos hqle
            _ ≤ 7 / 2 := by
                rw [div_le_div_iff₀ hqpos (by norm_num)]
                have : i * 2 ≤ 7 * q := by omega
                exact_mod_cast this
        have hmul : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i ≤ (1 / 32) * (7 / 2) * 1 := by
          exact mul_le_mul (mul_le_mul (fz_le_inv_32 hr8 _) hrat (by positivity) (by norm_num)) hw2 (hw_nn i) (by norm_num)
        linarith
    · rw [fz_eq_zero_of_out (by omega), zero_mul, zero_mul, add_zero]
      exact hw9 (i - 1)
  · intro hhi hnear
    unfold Wval
    have hr8 : 8 ≤ r := by omega
    have hw1 : ww q r (i - 1) ≤ 1 := hwb.2 (i - 1) (by omega)
    have hw2 : ww q r i ≤ 1 := hwb.2 i (by omega)
    have hrat : (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ) ≤ 7 / 2 := by
      calc (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)
          ≤ (i : ℚ) / (q : ℚ) := div_le_div_of_nonneg_left (by positivity) hqpos hqle
        _ ≤ 7 / 2 := by
            rw [div_le_div_iff₀ hqpos (by norm_num)]
            have : i * 2 ≤ 7 * q := by omega
            exact_mod_cast this
    have hmul : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i ≤ (1 / 32) * (7 / 2) * 1 :=
      mul_le_mul (mul_le_mul (fz_le_inv_32 hr8 _) hrat (by positivity) (by norm_num)) hw2 (hw_nn i) (by norm_num)
    linarith

lemma sum_geom_quarter (n : ℕ) : ∑ k ∈ Finset.range n, (1 / 4 : ℚ) ^ k ≤ 4 / 3 := by
  have := geom_sum_mul (1 / 4 : ℚ) n
  have hpow : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ n := by positivity
  linarith

lemma low_sum_xval {q r : ℕ} (hq : 300 ≤ q) :
    ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), xval q (r + 1) i ≤
      (32 / 3) / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [show Finset.Icc 2 (0 + 1) = ∅ by decide]; simp; positivity
  · have hx2 : xval q (r + 1) 2 = 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
      unfold xval
      have hch : (((q + (r + 1)).choose 2 : ℕ) : ℚ) =
          ((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ) / 2 := by
        have h := choose_succ_mul (q + r + 1) 1
        simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
        rw [show q + (r + 1) = q + r + 1 by omega]
        have hQ : 2 * (((q + r + 1).choose 2 : ℕ) : ℚ) =
            ((q + r : ℕ) : ℚ) * ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast h
        linarith
      rw [hch]
      have hpos1 : ((q + r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hpos2 : ((q + r : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hpos1, hpos2]; ring
    have hstep : ∀ i, 2 ≤ i → i ≤ r + 1 → i ≤ q / 8 →
        xval q (r + 1) i ≤ (1 / 4 : ℚ) ^ (i - 2) * xval q (r + 1) 2 := by
      intro i hi2 hir hilo
      induction i, hi2 using Nat.le_induction with
      | base => simp
      | succ k hk2 ih =>
        have hih := ih (by omega) (by omega)
        have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := k) (by omega)
        have hrat : 2 * ((k + 1 : ℕ) : ℚ) / ((q + (r + 1) - k : ℕ) : ℚ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < q + (r + 1) - k)) (by norm_num)]
          have hnat : 2 * (k + 1) * 4 ≤ 1 * (q + (r + 1) - k) := by omega
          exact_mod_cast hnat
        rw [hsucc, show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ']
        calc 2 * ((k + 1 : ℕ) : ℚ) / ((q + (r + 1) - k : ℕ) : ℚ) * xval q (r + 1) k
            ≤ (1 / 4) * xval q (r + 1) k := mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
          _ ≤ (1 / 4) * ((1 / 4 : ℚ) ^ (k - 2) * xval q (r + 1) 2) :=
              mul_le_mul_of_nonneg_left hih (by norm_num)
          _ = 1 / 4 * (1 / 4 : ℚ) ^ (k - 2) * xval q (r + 1) 2 := by ring
    calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), xval q (r + 1) i
        ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 4 : ℚ) ^ (i - 2) * xval q (r + 1) 2 :=
          sum_le_sum fun i hi => by
            simp only [mem_filter, mem_Icc] at hi
            exact hstep i hi.1.1 hi.1.2 hi.2
      _ = (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 4 : ℚ) ^ (i - 2)) * xval q (r + 1) 2 := by
          rw [← sum_mul]
      _ ≤ (∑ k ∈ Finset.range (q / 8 + 1), (1 / 4 : ℚ) ^ k) * xval q (r + 1) 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (xval_nonneg _ _ _)
          have hinj : (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 4 : ℚ) ^ (i - 2)) =
              ∑ k ∈ ((Finset.Icc 2 (r + 1)).filter (· ≤ q / 8)).image (· - 2), (1 / 4 : ℚ) ^ k := by
            rw [sum_image]
            intro a ha b hb hab
            dsimp only at hab
            simp only [mem_coe, mem_filter, mem_Icc] at ha hb
            omega
          rw [hinj]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro k hk
          rcases mem_image.mp hk with ⟨i, hi, rfl⟩
          simp only [mem_filter, mem_Icc, mem_range] at hi ⊢
          omega
      _ ≤ (4 / 3) * xval q (r + 1) 2 :=
          mul_le_mul_of_nonneg_right (sum_geom_quarter _) (xval_nonneg _ _ _)
      _ = (32 / 3) / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by rw [hx2]; ring

lemma high_sum_Wval_xval {q R r : ℕ} (hq : 300 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
    ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i), Wval q r i * xval q (r + 1) i ≤
      (3 / 2) * Dterm q (r + 1) := by
  by_cases hhi : 3 * q < r + 1
  · have hD : Dterm q (r + 1) = xval q (r + 1) (r + 1) := by
      unfold Dterm delta; rw [if_pos hhi]
    have hD_nn : 0 ≤ Dterm q (r + 1) := Dterm_nonneg q (r + 1)
    have hback_gen : ∀ i, 3 * q < i → i ≤ r + 1 →
        xval q (r + 1) (i - 1) ≤ (1 / 4) * xval q (r + 1) i := by
      intro i hi1 hi2
      have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hsucc
      have hrat : ((q + (r + 1) - (i - 1) : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * i)) (by norm_num)]
        have hnat : (q + (r + 1) - (i - 1)) * 4 ≤ 1 * (2 * i) := by omega
        exact_mod_cast hnat
      have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
      have hpos_den : (0 : ℚ) < ((q + (r + 1) - (i - 1) : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < q + (r + 1) - (i - 1))
      have hinv : xval q (r + 1) (i - 1) =
          (((q + (r + 1) - (i - 1) : ℕ) : ℚ) / (2 * (i : ℚ))) * xval q (r + 1) i := by
        rw [hsucc]; field_simp [hipos.ne', hpos_den.ne']
      rw [hinv]
      exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
    have hback1 : xval q (r + 1) r ≤ (168 / 1000) * Dterm q (r + 1) := by
      rw [hD]
      have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := r) (by omega)
      have hsub : q + (r + 1) - r = q + 1 := by omega
      rw [hsub] at hsucc
      have hpos_num : (0 : ℚ) < 2 * ((r + 1 : ℕ) : ℚ) := by positivity
      have hpos_den : (0 : ℚ) < ((q + 1 : ℕ) : ℚ) := by positivity
      have hinv : xval q (r + 1) r =
          (((q + 1 : ℕ) : ℚ) / (2 * ((r + 1 : ℕ) : ℚ))) * xval q (r + 1) (r + 1) := by
        rw [hsucc]; field_simp [hpos_num.ne', hpos_den.ne']
      rw [hinv]
      have hrat : ((q + 1 : ℕ) : ℚ) / (2 * ((r + 1 : ℕ) : ℚ)) ≤ 168 / 1000 := by
        rw [div_le_div_iff₀ hpos_num (by norm_num)]
        have hnat : (q + 1) * 1000 ≤ 168 * (2 * (r + 1)) := by omega
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
    let Shi := (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i)
    let Stail := Shi.filter (· ≤ r - 1)
    have hW_top : Wval q r (r + 1) ≤ 112 / 100 :=
      (Wval_bounds hq hrR hR hb (by omega) le_rfl).2.2 hhi (by omega)
    have htail_le : ∑ i ∈ Stail, Wval q r i * xval q (r + 1) i ≤
        (9 / 2) * ((4 / 3) * (168 / 1000) ^ 2 * Dterm q (r + 1)) := by
      by_cases hrm1 : 3 * q < r - 1
      · have hback2 : xval q (r + 1) (r - 1) ≤ (168 / 1000) * xval q (r + 1) r := by
          have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega, show q + (r + 1) - (r - 1) = q + 2 by omega] at hsucc
          have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
          have hpos_num : (0 : ℚ) < 2 * (r : ℚ) := by positivity
          have hpos_den : (0 : ℚ) < ((q + 2 : ℕ) : ℚ) := by positivity
          have hinv : xval q (r + 1) (r - 1) =
              (((q + 2 : ℕ) : ℚ) / (2 * (r : ℚ))) * xval q (r + 1) r := by
            rw [hsucc]; field_simp [hrpos.ne', hpos_den.ne']
          rw [hinv]
          have hrat : ((q + 2 : ℕ) : ℚ) / (2 * (r : ℚ)) ≤ 168 / 1000 := by
            rw [div_le_div_iff₀ hpos_num (by norm_num)]
            have hnat : (q + 2) * 1000 ≤ 168 * (2 * r) := by omega
            exact_mod_cast hnat
          exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
        have hrm1_le : xval q (r + 1) (r - 1) ≤ (168 / 1000) ^ 2 * Dterm q (r + 1) := by
          calc xval q (r + 1) (r - 1) ≤ (168 / 1000) * xval q (r + 1) r := hback2
            _ ≤ (168 / 1000) * ((168 / 1000) * Dterm q (r + 1)) :=
                mul_le_mul_of_nonneg_left hback1 (by norm_num)
            _ = (168 / 1000) ^ 2 * Dterm q (r + 1) := by ring
        have hgeom_i : ∀ i ∈ Stail,
            xval q (r + 1) i ≤ (1 / 4 : ℚ) ^ (r - 1 - i) * xval q (r + 1) (r - 1) := by
          intro i hi
          simp only [Stail, Shi, mem_filter, mem_Icc] at hi
          have hdec : ∀ k, k ≤ r - 1 - (3 * q + 1) →
              xval q (r + 1) (r - 1 - k) ≤ (1 / 4 : ℚ) ^ k * xval q (r + 1) (r - 1) := by
            intro k
            induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hih := ih (by omega)
              have hb1 := hback_gen (r - 1 - k) (by omega) (by omega)
              rw [show r - 1 - k - 1 = r - 1 - (k + 1) by omega] at hb1
              rw [pow_succ']
              calc xval q (r + 1) (r - 1 - (k + 1))
                  ≤ (1 / 4) * xval q (r + 1) (r - 1 - k) := hb1
                _ ≤ (1 / 4) * ((1 / 4 : ℚ) ^ k * xval q (r + 1) (r - 1)) :=
                    mul_le_mul_of_nonneg_left hih (by norm_num)
                _ = 1 / 4 * (1 / 4 : ℚ) ^ k * xval q (r + 1) (r - 1) := by ring
          have hsub : r - 1 - (r - 1 - i) = i := by omega
          simpa [hsub] using hdec (r - 1 - i) (by omega)
        calc ∑ i ∈ Stail, Wval q r i * xval q (r + 1) i
            ≤ ∑ i ∈ Stail, (9 / 2) * ((1 / 4 : ℚ) ^ (r - 1 - i) * xval q (r + 1) (r - 1)) := by
              refine sum_le_sum fun i hi => ?_
              have hi' := hi
              simp only [Stail, Shi, mem_filter, mem_Icc] at hi'
              have hW := (Wval_bounds hq hrR hR hb hi'.1.1.1 hi'.1.1.2).2.1
              exact mul_le_mul hW (hgeom_i i hi) (xval_nonneg _ _ _) (by norm_num)
          _ = (9 / 2) * ((∑ i ∈ Stail, (1 / 4 : ℚ) ^ (r - 1 - i)) * xval q (r + 1) (r - 1)) := by
              rw [← mul_sum, ← sum_mul]
          _ ≤ (9 / 2) * ((4 / 3) * ((168 / 1000) ^ 2 * Dterm q (r + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsum_le : ∑ i ∈ Stail, (1 / 4 : ℚ) ^ (r - 1 - i) ≤ 4 / 3 := by
                have hinj : ∑ i ∈ Stail, (1 / 4 : ℚ) ^ (r - 1 - i) =
                    ∑ k ∈ Stail.image (fun i => r - 1 - i), (1 / 4 : ℚ) ^ k := by
                  rw [sum_image]
                  intro a ha b hb hab
                  dsimp only at hab
                  simp only [mem_coe, Stail, Shi, mem_filter, mem_Icc] at ha hb
                  omega
                rw [hinj]
                refine (sum_le_sum_of_subset_of_nonneg (t := Finset.range (r + 1)) ?_
                  (fun _ _ _ => by positivity)).trans (sum_geom_quarter _)
                intro k hk
                rcases mem_image.mp hk with ⟨i, hi, rfl⟩
                simp only [Stail, Shi, mem_filter, mem_Icc, mem_range] at hi ⊢
                omega
              exact mul_le_mul hsum_le hrm1_le (xval_nonneg _ _ _) (by norm_num)
          _ = (9 / 2) * ((4 / 3) * (168 / 1000) ^ 2 * Dterm q (r + 1)) := by ring
      · have hemp : Stail = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro i hi
          simp only [Stail, Shi, mem_filter, mem_Icc] at hi
          omega
        rw [hemp, sum_empty]
        positivity
    by_cases hr3q : 3 * q < r
    · have hW_r : Wval q r r ≤ 112 / 100 :=
        (Wval_bounds hq hrR hR hb (by omega) (by omega)).2.2 hr3q (by omega)
      have hsplit : Shi = insert (r + 1) (insert r Stail) := by
        ext i; simp only [Stail, Shi, mem_insert, mem_filter, mem_Icc]; omega
      change ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (3 / 2) * Dterm q (r + 1)
      rw [hsplit, sum_insert (by simp [Stail, Shi]), sum_insert (by simp [Stail]; omega)]
      have ht1 : Wval q r (r + 1) * xval q (r + 1) (r + 1) ≤ (112 / 100) * Dterm q (r + 1) := by
        rw [← hD]; exact mul_le_mul_of_nonneg_right hW_top hD_nn
      have ht2 : Wval q r r * xval q (r + 1) r ≤ (112 / 100) * ((168 / 1000) * Dterm q (r + 1)) :=
        mul_le_mul hW_r hback1 (xval_nonneg _ _ _) (by norm_num)
      linarith
    · have hsplit : Shi = insert (r + 1) Stail := by
        ext i; simp only [Stail, Shi, mem_insert, mem_filter, mem_Icc]; omega
      change ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (3 / 2) * Dterm q (r + 1)
      rw [hsplit, sum_insert (by simp [Stail])]
      have ht1 : Wval q r (r + 1) * xval q (r + 1) (r + 1) ≤ (112 / 100) * Dterm q (r + 1) := by
        rw [← hD]; exact mul_le_mul_of_nonneg_right hW_top hD_nn
      linarith
  · have hemp : (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi; simp only [mem_filter, mem_Icc] at hi; omega
    rw [hemp, sum_empty]
    have := Dterm_nonneg q (r + 1); linarith

lemma cost_bounds {q R r : ℕ} (hq : 300 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
    CC q r ≤ 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) + (3 / 4) * Dterm q (r + 1) ∧
    (3 ≤ r → TT q r ≤ 4 / ((q + r : ℕ) : ℚ) + (6 / 5) * Dterm q (r + 1)) := by
  have hb0 : ∀ k ≤ R, 0 ≤ bb q k := fun k hk => (hb k hk).1
  have hsplit_sum : ∀ g : ℕ → ℚ,
      ∑ i ∈ Finset.Icc 2 (r + 1), g i =
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), g i) +
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q), g i) +
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i), g i) := by
    intro g
    let A := (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8)
    let B := (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q)
    let C := (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i)
    have hAB : Disjoint A B := by rw [disjoint_left]; intro i h1 h2; simp only [A, B, mem_filter] at h1 h2; omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [disjoint_left]; intro i h1 h2; simp only [A, B, C, mem_union, mem_filter] at h1 h2; omega
    have hunion : Finset.Icc 2 (r + 1) = (A ∪ B) ∪ C := by
      ext i; simp only [A, B, C, mem_union, mem_filter, mem_Icc]; omega
    calc ∑ i ∈ Finset.Icc 2 (r + 1), g i = ∑ i ∈ (A ∪ B) ∪ C, g i := by rw [hunion]
      _ = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + (∑ i ∈ C, g i) := by rw [sum_union hABC, sum_union hAB]
  have hqQ : (300 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hmid_card : (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q)).card : ℚ) ≤ 3 * (q : ℚ) := by
    have hsub : (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q) ⊆ Finset.Icc 1 (3 * q) := by
      intro i hi; simp only [mem_filter, mem_Icc] at hi ⊢; omega
    have hle := card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hnat : ((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q)).card ≤ 3 * q := by omega
    exact_mod_cast hnat
  have hn_lt : ((q + r + 1 : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
    have hnat : 2 * (q + r + 1) ≤ 9 * q := by omega
    have hQ : (2 : ℚ) * ((q + r + 1 : ℕ) : ℚ) ≤ 9 * (q : ℚ) := by exact_mod_cast hnat
    linarith
  have hlow := low_sum_xval (q := q) (r := r) hq
  have hhi := high_sum_Wval_xval hq hrR hR hb
  constructor
  · refine (CC_le_sum_Wval hq hb0 hrR).trans ?_
    rw [hsplit_sum]
    have hc_low : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 2) * Wval q r i * xval q (r + 1) i ≤
        7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 2) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (13 / 20) * xval q (r + 1) i := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds hq hrR hR hb hi.1.1 hi.1.2).1 hi.2
            have hx := xval_nonneg q (r + 1) i
            nlinarith
        _ = (13 / 20) * ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), xval q (r + 1) i := by rw [← mul_sum]
        _ ≤ (13 / 20) * ((32 / 3) / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ))) :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
        _ ≤ 7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hc_mid : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
        (1 / 2) * Wval q r i * xval q (r + 1) i ≤
        1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
            (1 / 2) * Wval q r i * xval q (r + 1) i
          ≤ ∑ _i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
            (9 / 4) * (1 / (q : ℚ) ^ 6) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds hq hrR hR hb hi.1.1 hi.1.2).2.1
            have hx := (xval_le_delta hi.1.2).trans (delta_le_inv_q6 hq hi.2.1 hi.2.2)
            have hxnn := xval_nonneg q (r + 1) i
            have : (1 / 2) * Wval q r i ≤ 9 / 4 := by linarith
            exact mul_le_mul this hx hxnn (by norm_num)
        _ = (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q)).card : ℚ) *
            ((9 / 4) * (1 / (q : ℚ) ^ 6)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (q : ℚ)) * ((9 / 4) * (1 / (q : ℚ) ^ 6)) :=
            mul_le_mul_of_nonneg_right hmid_card (by positivity)
        _ = (27 / 4) / (q : ℚ) ^ 5 := by field_simp; ring
        _ ≤ 1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hqr_le : ((q + r : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
              have : ((q + r : ℕ) : ℚ) ≤ ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : q + r ≤ q + r + 1)
              linarith
            have hprod : ((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ) ≤ (81 / 4) * (q : ℚ) ^ 2 := by
              nlinarith
            have hq3 : (300 : ℚ) ^ 3 ≤ (q : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) hqQ 3
            nlinarith [show (0 : ℚ) ≤ (q : ℚ) ^ 2 by positivity]
    have hc_hi : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
        (1 / 2) * Wval q r i * xval q (r + 1) i ≤ (3 / 4) * Dterm q (r + 1) := by
      have hrew : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
          (1 / 2) * Wval q r i * xval q (r + 1) i =
          (1 / 2) * ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i), Wval q r i * xval q (r + 1) i := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [hrew]; linarith
    have hadd : 7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) +
        1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) =
        8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by ring
    linarith
  · intro hr3
    refine (TT_le_sum_Wval hq hb0 hr3 hrR).trans ?_
    rw [hsplit_sum]
    have ht_low : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (7 / 2) / ((q + r : ℕ) : ℚ) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
            ((((q + r + 1 : ℕ) : ℚ) / 4) * (13 / 10)) * xval q (r + 1) i := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds hq hrR hR hb hi.1.1 hi.1.2).1 hi.2
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ ((q + r + 1 : ℕ) : ℚ) / 4 := by
              refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
              have : (4 : ℚ) ≤ 2 * (i : ℚ) := by exact_mod_cast (by omega : 4 ≤ 2 * i)
              exact this
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds hq
              have hw := (nonneg_aa_ww hsb.1 hb0 r hrR).2
              exact add_nonneg (hw _) (mul_nonneg (mul_nonneg (fz_nonneg _ _ _) (by positivity)) (hw _))
            exact mul_le_mul_of_nonneg_right (mul_le_mul hrat hW hW_nn (by positivity)) (xval_nonneg _ _ _)
        _ = ((((q + r + 1 : ℕ) : ℚ) / 4) * (13 / 10)) *
            ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), xval q (r + 1) i := by rw [← mul_sum]
        _ ≤ ((((q + r + 1 : ℕ) : ℚ) / 4) * (13 / 10)) *
            ((32 / 3) / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ))) :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
        _ = (52 / 15) / ((q + r : ℕ) : ℚ) := by
            have hpos1 : ((q + r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hpos2 : ((q + r : ℕ) : ℚ) ≠ 0 := by positivity
            field_simp [hpos1, hpos2]; ring
        _ ≤ (7 / 2) / ((q + r : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have ht_mid : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (1 / 2) / ((q + r : ℕ) : ℚ) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ _i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q),
            (18 * (9 / 2)) * (1 / (q : ℚ) ^ 6) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds hq hrR hR hb hi.1.1 hi.1.2).2.1
            have hx := (xval_le_delta hi.1.2).trans (delta_le_inv_q6 hq hi.2.1 hi.2.2)
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 18 := by
              rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * i))]
              have hnat : q + r + 1 ≤ 36 * i := by omega
              have hQ : ((q + r + 1 : ℕ) : ℚ) ≤ 36 * (i : ℚ) := by exact_mod_cast hnat
              linarith
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds hq
              have hw := (nonneg_aa_ww hsb.1 hb0 r hrR).2
              exact add_nonneg (hw _) (mul_nonneg (mul_nonneg (fz_nonneg _ _ _) (by positivity)) (hw _))
            exact mul_le_mul (mul_le_mul hrat hW hW_nn (by norm_num)) hx (xval_nonneg _ _ _) (by norm_num)
        _ = (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 3 * q)).card : ℚ) *
            ((18 * (9 / 2)) * (1 / (q : ℚ) ^ 6)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (q : ℚ)) * ((18 * (9 / 2)) * (1 / (q : ℚ) ^ 6)) :=
            mul_le_mul_of_nonneg_right hmid_card (by positivity)
        _ = 243 / (q : ℚ) ^ 5 := by field_simp; ring
        _ ≤ (1 / 2) / ((q + r : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hqr_le : ((q + r : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
              have : ((q + r : ℕ) : ℚ) ≤ ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : q + r ≤ q + r + 1)
              linarith
            have hq4 : (300 : ℚ) ^ 4 ≤ (q : ℚ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqQ 4
            nlinarith
    have ht_hi : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (6 / 5) * Dterm q (r + 1) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
            (3 / 4) * (Wval q r i * xval q (r + 1) i) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 3 / 4 := by
              rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * i)) (by norm_num)]
              have hnat : (q + r + 1) * 4 ≤ 3 * (2 * i) := by omega
              exact_mod_cast hnat
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds hq
              have hw := (nonneg_aa_ww hsb.1 hb0 r hrR).2
              exact add_nonneg (hw _) (mul_nonneg (mul_nonneg (fz_nonneg _ _ _) (by positivity)) (hw _))
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hrat (mul_nonneg hW_nn (xval_nonneg _ _ _))
        _ = (3 / 4) * ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 3 * q < i),
            Wval q r i * xval q (r + 1) i := by rw [← mul_sum]
        _ ≤ (3 / 4) * ((3 / 2) * Dterm q (r + 1)) := mul_le_mul_of_nonneg_left hhi (by norm_num)
        _ ≤ (6 / 5) * Dterm q (r + 1) := by linarith [Dterm_nonneg q (r + 1)]
    have hadd : (7 / 2) / ((q + r : ℕ) : ℚ) + (1 / 2) / ((q + r : ℕ) : ℚ) = 4 / ((q + r : ℕ) : ℚ) := by ring
    linarith

lemma positivity_up_to {q d : ℕ} (hq : 300 ≤ q) (hleaf : SatisfiesLeafCount d (d + q - 1)) :
    ∀ R ≤ d, (∀ k ≤ R, 0 < bb q k ∧ bb q k ≤ 1) ∧ (∀ k < R, bb q (k + 1) ≤ bb q k) := by
  have hd_lt : 2 * d < 7 * q := two_mul_d_lt_seven_mul_q (by omega) hleaf
  have hD_sum : ∑ r ∈ Finset.Icc 1 d, Dterm q r ≤ 9 / 8 := sum_Dterm_le_nine_eighths (by omega) hleaf
  have hsb := sVal_bounds hq
  intro R
  induction R with
  | zero =>
    intro _
    refine ⟨fun k hk => ?_, fun k hk => by omega⟩
    have hk0 : k = 0 := by omega
    subst hk0; rw [bb_zero]; norm_num
  | succ R ih =>
    intro hRd
    obtain ⟨ihb, ihmono⟩ := ih (by omega)
    have hb01 : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1 := fun k hk => ⟨(ihb k hk).1.le, (ihb k hk).2⟩
    have hb0 : ∀ k ≤ R, 0 ≤ bb q k := fun k hk => (ihb k hk).1.le
    have hcosts : ∀ r ≤ R,
        CC q r ≤ 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) + (3 / 4) * Dterm q (r + 1) ∧
        (3 ≤ r → TT q r ≤ 4 / ((q + r : ℕ) : ℚ) + (6 / 5) * Dterm q (r + 1)) :=
      fun r hr => cost_bounds hq hr (by omega) hb01
    have hba_diff : ∀ k, 3 ≤ k → k ≤ R + 1 →
        bb q (k - 1) - aa q k ≤ 4 / (q : ℚ) + (6 / 5) * Dterm q k := by
      intro k hk3 hkR
      induction k, hk3 using Nat.le_induction with
      | base =>
        rw [show 3 - 1 = 2 by omega, aa_three_eq_sVal hq]
        have hb2 : bb q 2 ≤ 1 := (ihb 2 (by omega)).2
        have hD3 : 0 ≤ Dterm q 3 := Dterm_nonneg q 3
        linarith [hsb.2.2.2.2]
      | succ k hk3 ihk =>
        simp only [Nat.add_sub_cancel]
        have hprev := ihk (by omega)
        rw [aa_succ_of_ge3 hk3]
        have hmin_le : min (aa q k) (bb q k - TT q k) ≤ max 0 (min (aa q k) (bb q k - TT q k)) :=
          le_max_right _ _
        rcases le_total (aa q k) (bb q k - TT q k) with hle | hle
        · rw [min_eq_left hle] at hmin_le ⊢
          have hbk_le : bb q k ≤ bb q (k - 1) := by
            have := ihmono (k - 1) (by omega)
            rwa [show k - 1 + 1 = k by omega] at this
          have hDm := Dterm_mono (q := q) (Nat.le_succ k)
          linarith
        · rw [min_eq_right hle] at hmin_le ⊢
          have hT := (hcosts k (by omega)).2 hk3
          have hqle : (q : ℚ) ≤ ((q + k : ℕ) : ℚ) := by exact_mod_cast (by omega : q ≤ q + k)
          have h4 : 4 / ((q + k : ℕ) : ℚ) ≤ 4 / (q : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hqle
          linarith
    have hb_step_le : bb q (R + 1) ≤ bb q R := by
      rw [bb_succ]
      have hC_nn := CC_nonneg hsb.1 hb0 (r := R) le_rfl
      have hact_le : (if 8 ≤ R + 1 ∧ 0 < aa q (R + 1) then aa q (R + 1) else 0) ≤ bb q R := by
        split_ifs with hcond
        · have hT_nn : 0 ≤ TT q R := by
            unfold TT Tval
            refine sum_nonneg fun i hi => ?_
            have hw := (nonneg_aa_ww hsb.1 hb0 R le_rfl).2
            have hU_nn : 0 ≤ Uval (row q) q R i := by
              unfold Uval; exact div_nonneg (mul_nonneg (by positivity) (hw _)) (by positivity)
            have hc_nn : 0 ≤ (if 3 < R + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) := by
              split_ifs
              · have : (1 : ℚ) ≤ (2 : ℚ) ^ (i - 1) := one_le_pow₀ (by norm_num)
                have : ((2 : ℚ) ^ (i - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
                linarith
              · norm_num
            exact add_nonneg (mul_nonneg hc_nn hU_nn) (mul_nonneg (zz_nonneg q R _) (le_max_right _ _))
          have := aa_add_TT_le (q := q) (r := R) (by omega) hcond.2
          linarith
        · exact (ihb R le_rfl).1.le
      have hpos_n : (0 : ℚ) < (q + R + 1 : ℚ) := by positivity
      have hdiv_le : ((q + R : ℚ) * bb q R + (if 8 ≤ R + 1 ∧ 0 < aa q (R + 1) then aa q (R + 1) else 0)) /
          (q + R + 1 : ℚ) ≤ bb q R := by
        rw [div_le_iff₀ hpos_n]; linarith
      linarith
    have htele : 1 - bb q (R + 1) = ∑ r ∈ Finset.range (R + 1), (bb q r - bb q (r + 1)) := by
      have h := Finset.sum_range_sub' (fun r => bb q r) (R + 1)
      rw [bb_zero] at h
      exact h.symm
    have hstep_loss : ∀ r ∈ Finset.range (R + 1),
        bb q r - bb q (r + 1) ≤
          8 * (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) +
          (3 / 4) * Dterm q (r + 1) +
          (if r < 7 then 1 / (q : ℚ)
           else 4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1)) := by
      intro r hr
      have hrR : r ≤ R := by simp only [mem_range] at hr; omega
      have hpos_n : (0 : ℚ) < (q + r + 1 : ℚ) := by positivity
      have hdiff_eq : bb q r - bb q (r + 1) =
          (bb q r - (if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1) else 0)) / (q + r + 1 : ℚ) + CC q r := by
        rw [bb_succ]; field_simp [hpos_n.ne']; ring
      have hC := (hcosts r hrR).1
      have hfrac_id : 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) =
          8 * (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) := by
        have hp1 : ((q + r : ℕ) : ℚ) ≠ 0 := by positivity
        have hp2 : ((q + r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hinc : ((q + r + 1 : ℕ) : ℚ) = ((q + r : ℕ) : ℚ) + 1 := by push_cast; ring
        field_simp [hp1, hp2]; rw [hinc]; ring
      have hfirst : (bb q r - (if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1) else 0)) / (q + r + 1 : ℚ) ≤
          if r < 7 then 1 / (q : ℚ)
          else 4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1) := by
        by_cases h7 : r < 7
        · rw [if_pos h7, if_neg (by omega), sub_zero]
          have hbr1 : bb q r ≤ 1 := (ihb r hrR).2
          have hqle : (q : ℚ) ≤ (q + r + 1 : ℚ) := by linarith [show (0 : ℚ) ≤ (r : ℚ) by positivity]
          calc bb q r / (q + r + 1 : ℚ) ≤ 1 / (q + r + 1 : ℚ) := div_le_div_of_nonneg_right hbr1 hpos_n.le
            _ ≤ 1 / (q : ℚ) := div_le_div_of_nonneg_left zero_le_one (by positivity) hqle
        · rw [if_neg h7]
          have hact_eq : (if 8 ≤ r + 1 ∧ 0 < aa q (r + 1) then aa q (r + 1) else 0) = aa q (r + 1) := by
            have ha_nn : 0 ≤ aa q (r + 1) := by
              rw [aa_succ_of_ge3 (by omega)]; exact le_max_left _ _
            by_cases hap : 0 < aa q (r + 1)
            · rw [if_pos ⟨by omega, hap⟩]
            · rw [if_neg (fun h => hap h.2)]; linarith
          rw [hact_eq]
          have hdiff := hba_diff (r + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hdiff
          calc (bb q r - aa q (r + 1)) / (q + r + 1 : ℚ)
              ≤ (4 / (q : ℚ) + (6 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ) :=
                div_le_div_of_nonneg_right hdiff hpos_n.le
            _ = (4 / (q : ℚ)) / (q + r + 1 : ℚ) + ((6 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ) :=
                add_div _ _ _
            _ ≤ 4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1) := by
                refine add_le_add ?_ ?_
                · rw [div_div]
                  have hq2 : (q : ℚ) ^ 2 ≤ (q : ℚ) * (q + r + 1 : ℚ) := by nlinarith
                  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hq2
                · by_cases hD : 3 * q < r + 1
                  · have h4q : 4 * (q : ℚ) ≤ (q + r + 1 : ℚ) := by
                      have hnat : 4 * q ≤ q + r + 1 := by omega
                      have hQ : 4 * (q : ℚ) ≤ ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
                      push_cast at hQ; linarith
                    calc ((6 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ)
                        ≤ ((6 / 5) * Dterm q (r + 1)) / (4 * (q : ℚ)) :=
                          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Dterm_nonneg q _)) (by positivity) h4q
                      _ = (3 / (10 * (q : ℚ))) * Dterm q (r + 1) := by ring
                  · have hD0 : Dterm q (r + 1) = 0 := if_neg hD
                    rw [hD0]; simp
      linarith
    have hloss_lt_one : 1 - bb q (R + 1) < 1 := by
      have hsum_D : ∑ r ∈ Finset.range (R + 1), Dterm q (r + 1) ≤ 9 / 8 := by
        have heq : ∑ r ∈ Finset.range (R + 1), Dterm q (r + 1) = ∑ m ∈ Finset.Icc 1 (R + 1), Dterm q m := by
          refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [mem_range, mem_Icc] at hr ⊢; omega
          · intro r₁ _ r₂ _ h; omega
          · intro m hm; simp only [mem_Icc] at hm
            exact ⟨m - 1, by simp only [mem_range]; omega, by omega⟩
          · intro _ _; rfl
        rw [heq]
        refine (sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 d) ?_
          (fun _ _ _ => Dterm_nonneg q _)).trans hD_sum
        intro m hm; simp only [mem_Icc] at hm ⊢; omega
      have hsum_tele : ∑ r ∈ Finset.range (R + 1),
          8 * (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) ≤ 8 / (q : ℚ) := by
        rw [← mul_sum]
        have ht := Finset.sum_range_sub' (fun r => (1 : ℚ) / ((q + r : ℕ) : ℚ)) (R + 1)
        simp only [Nat.add_zero] at ht
        have heq : ∑ r ∈ Finset.range (R + 1), (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) =
            1 / (q : ℚ) - 1 / ((q + (R + 1) : ℕ) : ℚ) := by
          convert ht using 2; simp [add_assoc]
        rw [heq]
        have hpos : (0 : ℚ) ≤ 1 / ((q + (R + 1) : ℕ) : ℚ) := by positivity
        have h8q : 8 * (1 / (q : ℚ)) = 8 / (q : ℚ) := by ring
        linarith
      have hsum_if : ∑ r ∈ Finset.range (R + 1),
          (if r < 7 then 1 / (q : ℚ)
           else 4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1)) ≤
          7 / (q : ℚ) + 14 / (q : ℚ) + (3 / (10 * (q : ℚ))) * (9 / 8) := by
        have hle_each : ∀ r ∈ Finset.range (R + 1),
            (if r < 7 then 1 / (q : ℚ)
             else 4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1)) ≤
            (if r < 7 then 1 / (q : ℚ) else 0) +
            4 / (q : ℚ) ^ 2 + (3 / (10 * (q : ℚ))) * Dterm q (r + 1) := by
          intro r _
          split_ifs
          · have h1 : (0 : ℚ) ≤ 4 / (q : ℚ) ^ 2 := by positivity
            have h2 : (0 : ℚ) ≤ (3 / (10 * (q : ℚ))) * Dterm q (r + 1) :=
              mul_nonneg (by positivity) (Dterm_nonneg q _)
            linarith
          · linarith
        refine (sum_le_sum hle_each).trans ?_
        rw [sum_add_distrib, sum_add_distrib]
        have hpart1 : ∑ r ∈ Finset.range (R + 1), (if r < 7 then 1 / (q : ℚ) else 0) ≤ 7 / (q : ℚ) := by
          rw [← sum_filter]
          have hcard : (((Finset.range (R + 1)).filter (· < 7)).card : ℚ) ≤ 7 := by
            have hsub : (Finset.range (R + 1)).filter (· < 7) ⊆ Finset.range 7 := by
              intro r hr; simp only [mem_filter, mem_range] at hr ⊢; exact hr.2
            have := card_le_card hsub
            rw [card_range] at this
            exact_mod_cast this
          rw [sum_const, nsmul_eq_mul]
          calc (((Finset.range (R + 1)).filter (· < 7)).card : ℚ) * (1 / (q : ℚ))
              ≤ 7 * (1 / (q : ℚ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = 7 / (q : ℚ) := by ring
        have hpart2 : ∑ _r ∈ Finset.range (R + 1), (4 / (q : ℚ) ^ 2) ≤ 14 / (q : ℚ) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          have hR1 : ((R + 1 : ℕ) : ℚ) ≤ (7 / 2) * (q : ℚ) := by
            have hnat : 2 * (R + 1) ≤ 7 * q := by omega
            have hQ : (2 : ℚ) * ((R + 1 : ℕ) : ℚ) ≤ 7 * (q : ℚ) := by exact_mod_cast hnat
            linarith
          calc ((R + 1 : ℕ) : ℚ) * (4 / (q : ℚ) ^ 2)
              ≤ ((7 / 2) * (q : ℚ)) * (4 / (q : ℚ) ^ 2) := mul_le_mul_of_nonneg_right hR1 (by positivity)
            _ = 14 / (q : ℚ) := by field_simp; ring
        have hpart3 : ∑ r ∈ Finset.range (R + 1), (3 / (10 * (q : ℚ))) * Dterm q (r + 1) ≤
            (3 / (10 * (q : ℚ))) * (9 / 8) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_D (by positivity)
        linarith
      have htotal : 1 - bb q (R + 1) ≤
          8 / (q : ℚ) + (3 / 4) * (9 / 8) + 7 / (q : ℚ) + 14 / (q : ℚ) + (3 / (10 * (q : ℚ))) * (9 / 8) := by
        rw [htele]
        refine (sum_le_sum hstep_loss).trans ?_
        rw [sum_add_distrib, sum_add_distrib]
        have hDpart : ∑ r ∈ Finset.range (R + 1), (3 / 4) * Dterm q (r + 1) ≤ (3 / 4) * (9 / 8) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_D (by norm_num)
        linarith
      have hqQ : (300 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hqinv : (1 : ℚ) / (q : ℚ) ≤ 1 / 300 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hqQ
      have hnum : 8 / (q : ℚ) + (3 / 4) * (9 / 8) + 7 / (q : ℚ) + 14 / (q : ℚ) +
          (3 / (10 * (q : ℚ))) * (9 / 8) = (29 + 27 / 80) * (1 / (q : ℚ)) + 27 / 32 := by ring
      linarith
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · by_cases hle : k ≤ R
      · exact ihb k hle
      · have hkeq : k = R + 1 := by omega
        subst hkeq
        exact ⟨by linarith, hb_step_le.trans (ihb R le_rfl).2⟩
    · by_cases hlt : k < R
      · exact ihmono k hlt
      · have hkeq : k = R := by omega
        subst hkeq
        exact hb_step_le

end OMA.P_mo_168099_R2_H3

theorem OMA.solution : OMA.R_mo_168099_R2.H3 := by
  intro q d hq hleaf _
  have hsb := OMA.P_mo_168099_R2_H3.sVal_bounds hq
  have hpos := (OMA.P_mo_168099_R2_H3.positivity_up_to hq hleaf d le_rfl).1
  exact OMA.P_mo_168099_R2_H3.sufficiency_criterion (by omega) hsb.1 (fun k hk => (hpos k hk).1)
