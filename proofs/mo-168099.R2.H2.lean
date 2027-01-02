import OMAReductions.R_mo_168099_R2

-- Step mo-168099.R2.H2: hypothesis H2 of reduction mo-168099.R2
-- Credit: @CainMinami
-- Formalization of the reverse-spine recursion and large-surplus proof of @mahdip72 (PR #260662).

namespace OMA.P_mo_168099_R2_H2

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

lemma end1_nat : ∀ k, 13 ≤ k → 140 * (8 * k + 7) ^ 3 * 2 ^ k ≤ 9 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hlin : 4 * (8 * (k + 1) + 7) ≤ 5 * (8 * k + 7) := by omega
    have hpow3 : 4 ^ 3 * (8 * (k + 1) + 7) ^ 3 ≤ 5 ^ 3 * (8 * k + 7) ^ 3 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hlin 3
    have hconst : 2 * 5 ^ 3 ≤ 9 * 4 ^ 3 := by norm_num
    have hmul : 4 ^ 3 * (140 * (8 * (k + 1) + 7) ^ 3 * 2 ^ (k + 1)) ≤ 4 ^ 3 * 9 ^ (k + 1) := by
      calc 4 ^ 3 * (140 * (8 * (k + 1) + 7) ^ 3 * 2 ^ (k + 1))
          = 140 * (4 ^ 3 * (8 * (k + 1) + 7) ^ 3) * (2 * 2 ^ k) := by rw [pow_succ' 2 k]; ring
        _ ≤ 140 * (5 ^ 3 * (8 * k + 7) ^ 3) * (2 * 2 ^ k) := by gcongr
        _ = (2 * 5 ^ 3) * (140 * (8 * k + 7) ^ 3 * 2 ^ k) := by ring
        _ ≤ (9 * 4 ^ 3) * 9 ^ k := Nat.mul_le_mul hconst ih
        _ = 4 ^ 3 * 9 ^ (k + 1) := by rw [pow_succ' 9 k]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

lemma delta_left_endpoint {q : ℕ} (hq : 104 ≤ q) :
    delta q (q / 8) ≤ 1 / (140 * (q : ℚ) ^ 3) := by
  let k := q / 8
  have hk13 : 13 ≤ k := by omega
  have h8k : 8 * k ≤ q := by omega
  have hqle : q ≤ 8 * k + 7 := by omega
  have hnat : 140 * q ^ 3 * 2 ^ k ≤ (q + k).choose k := by
    calc 140 * q ^ 3 * 2 ^ k ≤ 140 * (8 * k + 7) ^ 3 * 2 ^ k := by gcongr
      _ ≤ 9 ^ k := end1_nat k hk13
      _ ≤ (q + k).choose k := nine_pow_le_choose h8k
  unfold delta xval
  have hpos1 : (0 : ℚ) < (((q + k).choose k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ q + k)
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hQ : (140 : ℚ) * (q : ℚ) ^ 3 * (2 : ℚ) ^ k ≤ (((q + k).choose k : ℕ) : ℚ) := by exact_mod_cast hnat
  linarith

lemma modal_term_le_7 (m : ℕ) : ∀ j ≤ 7 * m,
    (7 * m).choose j * 5 ^ j * 2 ^ (7 * m - j) ≤ (7 * m).choose (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m) := by
  intro j hj
  by_cases h5 : j ≤ 5 * m
  · have hdec : ∀ t, t ≤ 5 * m →
        (7 * m).choose (5 * m - t) * 5 ^ (5 * m - t) * 2 ^ (7 * m - (5 * m - t)) ≤
          (7 * m).choose (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m) := by
      intro t
      induction t with
      | zero => intro _; simp [show 7 * m - 5 * m = 2 * m by omega]
      | succ t ih =>
        intro ht
        refine le_trans ?_ (ih (by omega))
        let k := 5 * m - (t + 1)
        have hk1 : 5 * m - t = k + 1 := by omega
        rw [hk1]
        have hid := choose_succ_mul (7 * m) k
        have hge : 2 * (k + 1) ≤ 5 * (7 * m - k) := by omega
        have hsub : 7 * m - k = (7 * m - (k + 1)) + 1 := by omega
        have hmul : (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - k)) ≤
            (2 * (k + 1)) * ((7 * m).choose (k + 1) * 5 ^ (k + 1) * 2 ^ (7 * m - (k + 1))) := by
          rw [pow_succ' 5 k, hsub, pow_succ' 2 (7 * m - (k + 1))]
          calc (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * (2 * 2 ^ (7 * m - (k + 1))))
              = (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - (k + 1))) * 2 := by ring
            _ ≤ (5 * (7 * m - k)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - (k + 1))) * 2 := by gcongr
            _ = 5 * ((7 * m - k) * (7 * m).choose k) * 5 ^ k * 2 ^ (7 * m - (k + 1)) * 2 := by ring
            _ = 5 * ((k + 1) * (7 * m).choose (k + 1)) * 5 ^ k * 2 ^ (7 * m - (k + 1)) * 2 := by rw [hid]
            _ = (2 * (k + 1)) * ((7 * m).choose (k + 1) * (5 * 5 ^ k) * 2 ^ (7 * m - (k + 1))) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hsub : 5 * m - (5 * m - j) = j := by omega
    simpa [hsub] using hdec (5 * m - j) (by omega)
  · have h5j : 5 * m ≤ j := by omega
    clear h5
    induction j, h5j using Nat.le_induction with
    | base => simp [show 7 * m - 5 * m = 2 * m by omega]
    | succ k h5k ih =>
      refine le_trans ?_ (ih (by omega))
      have hid := choose_succ_mul (7 * m) k
      have hle : 5 * (7 * m - k) ≤ 2 * (k + 1) := by omega
      have hsub : 7 * m - k = (7 * m - (k + 1)) + 1 := by omega
      have hmul : (2 * (k + 1)) * ((7 * m).choose (k + 1) * 5 ^ (k + 1) * 2 ^ (7 * m - (k + 1))) ≤
          (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - k)) := by
        rw [pow_succ' 5 k, hsub, pow_succ' 2 (7 * m - (k + 1))]
        calc (2 * (k + 1)) * ((7 * m).choose (k + 1) * (5 * 5 ^ k) * 2 ^ (7 * m - (k + 1)))
            = 5 * ((k + 1) * (7 * m).choose (k + 1)) * 5 ^ k * 2 ^ (7 * m - (k + 1)) * 2 := by ring
          _ = 5 * ((7 * m - k) * (7 * m).choose k) * 5 ^ k * 2 ^ (7 * m - (k + 1)) * 2 := by rw [hid]
          _ = (5 * (7 * m - k)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - (k + 1))) * 2 := by ring
          _ ≤ (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * 2 ^ (7 * m - (k + 1))) * 2 := by gcongr
          _ = (2 * (k + 1)) * ((7 * m).choose k * 5 ^ k * (2 * 2 ^ (7 * m - (k + 1)))) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)

lemma end2_nat : ∀ m, 52 ≤ m → 140 * (2 * m + 1) ^ 3 * (7 * m + 1) * 400000 ^ m ≤ 823543 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 50 * (2 * (m + 1) + 1) ≤ 51 * (2 * m + 1) := by omega
    have h2 : 50 * (7 * (m + 1) + 1) ≤ 51 * (7 * m + 1) := by omega
    have hpow3 : 50 ^ 3 * (2 * (m + 1) + 1) ^ 3 ≤ 51 ^ 3 * (2 * m + 1) ^ 3 := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left h1 3
    have hpow4 : 50 ^ 4 * ((2 * (m + 1) + 1) ^ 3 * (7 * (m + 1) + 1)) ≤
        51 ^ 4 * ((2 * m + 1) ^ 3 * (7 * m + 1)) := by
      calc 50 ^ 4 * ((2 * (m + 1) + 1) ^ 3 * (7 * (m + 1) + 1))
          = (50 ^ 3 * (2 * (m + 1) + 1) ^ 3) * (50 * (7 * (m + 1) + 1)) := by ring
        _ ≤ (51 ^ 3 * (2 * m + 1) ^ 3) * (51 * (7 * m + 1)) := Nat.mul_le_mul hpow3 h2
        _ = 51 ^ 4 * ((2 * m + 1) ^ 3 * (7 * m + 1)) := by ring
    have hconst : 400000 * 51 ^ 4 ≤ 823543 * 50 ^ 4 := by norm_num
    have hmul : 50 ^ 4 * (140 * (2 * (m + 1) + 1) ^ 3 * (7 * (m + 1) + 1) * 400000 ^ (m + 1)) ≤
        50 ^ 4 * 823543 ^ (m + 1) := by
      calc 50 ^ 4 * (140 * (2 * (m + 1) + 1) ^ 3 * (7 * (m + 1) + 1) * 400000 ^ (m + 1))
          = 140 * (50 ^ 4 * ((2 * (m + 1) + 1) ^ 3 * (7 * (m + 1) + 1))) * (400000 * 400000 ^ m) := by
              rw [pow_succ' 400000 m]; ring
        _ ≤ 140 * (51 ^ 4 * ((2 * m + 1) ^ 3 * (7 * m + 1))) * (400000 * 400000 ^ m) := by gcongr
        _ = (400000 * 51 ^ 4) * (140 * (2 * m + 1) ^ 3 * (7 * m + 1) * 400000 ^ m) := by ring
        _ ≤ (823543 * 50 ^ 4) * 823543 ^ m := Nat.mul_le_mul hconst ih
        _ = 50 ^ 4 * 823543 ^ (m + 1) := by rw [pow_succ' 823543 m]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

lemma delta_mid_right_endpoint {q : ℕ} (hq : 104 ≤ q) :
    delta q (5 * (q / 2)) ≤ 1 / (140 * (q : ℚ) ^ 3) := by
  let m := q / 2
  have hm52 : 52 ≤ m := by omega
  have hqle : q ≤ 2 * m + 1 := by omega
  have hqge : 2 * m ≤ q := by omega
  have hbinom : 7 ^ (7 * m) ≤ (7 * m + 1) * ((7 * m).choose (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m)) := by
    have hadd : (5 + 2 : ℕ) ^ (7 * m) =
        ∑ j ∈ Finset.range (7 * m + 1), 5 ^ j * 2 ^ (7 * m - j) * (7 * m).choose j :=
      add_pow 5 2 (7 * m)
    have hsum : ∑ j ∈ Finset.range (7 * m + 1), 5 ^ j * 2 ^ (7 * m - j) * (7 * m).choose j ≤
        ∑ _j ∈ Finset.range (7 * m + 1), (7 * m).choose (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m) := by
      refine sum_le_sum fun j hj => ?_
      have h1 := modal_term_le_7 m j (by simp only [mem_range] at hj; omega)
      linarith [show 5 ^ j * 2 ^ (7 * m - j) * (7 * m).choose j =
        (7 * m).choose j * 5 ^ j * 2 ^ (7 * m - j) by ring]
    rw [sum_const, card_range, smul_eq_mul] at hsum
    simpa [show 5 + 2 = 7 by norm_num, hadd] using hsum
  have hrel : 2 ^ (5 * m) * 823543 ^ m ≤ (7 * m + 1) * (7 * m).choose (5 * m) * 400000 ^ m := by
    have h7 : 823543 ^ m = 7 ^ (7 * m) := by
      rw [show (823543 : ℕ) = 7 ^ 7 by norm_num, ← pow_mul]
    have h4 : 400000 ^ m = 2 ^ (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m) := by
      rw [show (400000 : ℕ) = 2 ^ 5 * 5 ^ 5 * 2 ^ 2 by norm_num, mul_pow, mul_pow,
          ← pow_mul, ← pow_mul, ← pow_mul]
    rw [h7, h4]
    calc 2 ^ (5 * m) * 7 ^ (7 * m)
        ≤ 2 ^ (5 * m) * ((7 * m + 1) * ((7 * m).choose (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m))) :=
          Nat.mul_le_mul_left _ hbinom
      _ = (7 * m + 1) * (7 * m).choose (5 * m) * (2 ^ (5 * m) * 5 ^ (5 * m) * 2 ^ (2 * m)) := by ring
  have hnat7 : 140 * q ^ 3 * 2 ^ (5 * m) ≤ (7 * m).choose (5 * m) := by
    have hmul : 140 * q ^ 3 * 2 ^ (5 * m) * 823543 ^ m ≤ (7 * m).choose (5 * m) * 823543 ^ m := by
      calc 140 * q ^ 3 * 2 ^ (5 * m) * 823543 ^ m
          = 140 * q ^ 3 * (2 ^ (5 * m) * 823543 ^ m) := by ring
        _ ≤ 140 * q ^ 3 * ((7 * m + 1) * (7 * m).choose (5 * m) * 400000 ^ m) :=
            Nat.mul_le_mul_left _ hrel
        _ ≤ 140 * (2 * m + 1) ^ 3 * ((7 * m + 1) * (7 * m).choose (5 * m) * 400000 ^ m) := by gcongr
        _ = (7 * m).choose (5 * m) * (140 * (2 * m + 1) ^ 3 * (7 * m + 1) * 400000 ^ m) := by ring
        _ ≤ (7 * m).choose (5 * m) * 823543 ^ m := Nat.mul_le_mul_left _ (end2_nat m hm52)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hnat : 140 * q ^ 3 * 2 ^ (5 * m) ≤ (q + 5 * m).choose (5 * m) :=
    hnat7.trans (Nat.choose_le_choose (5 * m) (by omega))
  unfold delta xval
  have hpos1 : (0 : ℚ) < (((q + 5 * m).choose (5 * m) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 5 * m ≤ q + 5 * m)
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hQ : (140 : ℚ) * (q : ℚ) ^ 3 * (2 : ℚ) ^ (5 * m) ≤ (((q + 5 * m).choose (5 * m) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  linarith

lemma delta_le_inv_140q3 {q i : ℕ} (hq : 104 ≤ q) (hlo : q / 8 < i) (hhi : i ≤ 5 * (q / 2)) :
    delta q i ≤ 1 / (140 * (q : ℚ) ^ 3) := by
  have h := delta_le_max_endpoints (q := q) (a := q / 8) (b := 5 * (q / 2)) (i := i)
    (by omega) hhi (by omega)
  exact h.trans (max_le (delta_left_endpoint hq) (delta_mid_right_endpoint hq))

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

lemma end3_nat : ∀ q, 104 ≤ q → 100 * q * (4 * q + 1) * 27 ^ q ≤ 32 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have h1 : 50 * (q + 1) ≤ 51 * q := by omega
    have h2 : 50 * (4 * (q + 1) + 1) ≤ 51 * (4 * q + 1) := by omega
    have hconst : 27 * 51 ^ 2 ≤ 32 * 50 ^ 2 := by norm_num
    have hmul : 50 ^ 2 * (100 * (q + 1) * (4 * (q + 1) + 1) * 27 ^ (q + 1)) ≤ 50 ^ 2 * 32 ^ (q + 1) := by
      calc 50 ^ 2 * (100 * (q + 1) * (4 * (q + 1) + 1) * 27 ^ (q + 1))
          = 100 * ((50 * (q + 1)) * (50 * (4 * (q + 1) + 1))) * (27 * 27 ^ q) := by
              rw [pow_succ' 27 q]; ring
        _ ≤ 100 * ((51 * q) * (51 * (4 * q + 1))) * (27 * 27 ^ q) := by gcongr
        _ = (27 * 51 ^ 2) * (100 * q * (4 * q + 1) * 27 ^ q) := by ring
        _ ≤ (32 * 50 ^ 2) * 32 ^ q := Nat.mul_le_mul hconst ih
        _ = 50 ^ 2 * 32 ^ (q + 1) := by rw [pow_succ' 32 q]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

lemma delta_3q_le {q : ℕ} (hq : 104 ≤ q) :
    delta q (3 * q) ≤ 1 / (100 * (q : ℚ)) := by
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
  have hnat : 100 * q * 2 ^ (3 * q) ≤ (4 * q).choose (3 * q) := by
    have hmul : 100 * q * 2 ^ (3 * q) * 32 ^ q ≤ (4 * q).choose (3 * q) * 32 ^ q := by
      calc 100 * q * 2 ^ (3 * q) * 32 ^ q
          = 100 * q * (2 ^ (3 * q) * 32 ^ q) := by ring
        _ ≤ 100 * q * ((4 * q + 1) * (4 * q).choose (3 * q) * 27 ^ q) := Nat.mul_le_mul_left _ h232
        _ = (4 * q).choose (3 * q) * (100 * q * (4 * q + 1) * 27 ^ q) := by ring
        _ ≤ (4 * q).choose (3 * q) * 32 ^ q := Nat.mul_le_mul_left _ (end3_nat q hq)
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  unfold delta xval
  rw [show q + 3 * q = 4 * q by omega]
  have hpos1 : (0 : ℚ) < (((4 * q).choose (3 * q) : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 * q ≤ 4 * q)
  rw [div_le_div_iff₀ hpos1 (by positivity)]
  have hQ : (100 : ℚ) * (q : ℚ) * (2 : ℚ) ^ (3 * q) ≤ (((4 * q).choose (3 * q) : ℕ) : ℚ) := by exact_mod_cast hnat
  linarith

def Dlo (q r : ℕ) : ℚ := if 5 * (q / 2) < r ∧ r ≤ 3 * q then delta q r else 0

lemma Dlo_nonneg (q r : ℕ) : 0 ≤ Dlo q r := by
  unfold Dlo; split_ifs; exact delta_nonneg q r; exact le_rfl

lemma delta_prev_le_three_fourths {q r : ℕ} (hq : 4 ≤ q) (hr : 5 * (q / 2) < r) :
    delta q (r - 1) ≤ (3 / 4) * delta q r := by
  unfold delta xval
  have hid : (r : ℚ) * (((q + r).choose r : ℕ) : ℚ) =
      ((q + r : ℕ) : ℚ) * (((q + (r - 1)).choose (r - 1) : ℕ) : ℚ) := by
    cases r with
    | zero => omega
    | succ m =>
      have h := Nat.add_one_mul_choose_eq (q + m) m
      rw [show q + (m + 1) = (q + m) + 1 by omega]
      have hnat : (m + 1) * (q + m + 1).choose (m + 1) = (q + m + 1) * (q + m).choose m := by linarith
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
  have hrat : ((q + r : ℕ) : ℚ) / (2 * (r : ℚ)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : (q + r) * 4 ≤ 3 * (2 * r) := by omega
    exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hrat (by positivity)

lemma sum_Dlo_le_four_mul {q : ℕ} (hq : 4 ≤ q) :
    ∀ m ≤ 3 * q, ∑ r ∈ Finset.Icc 1 m, Dlo q r ≤ 4 * delta q m := by
  intro m
  induction m with
  | zero => intro _; simp [Dlo, delta_nonneg]
  | succ m ih =>
    intro hm
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
    by_cases h5 : 5 * (q / 2) < m + 1
    · have hih := ih (by omega)
      have hprev := delta_prev_le_three_fourths hq h5
      simp only [Nat.add_sub_cancel] at hprev
      have hD : Dlo q (m + 1) = delta q (m + 1) := if_pos ⟨h5, hm⟩
      rw [hD]
      linarith
    · have hzero : ∑ r ∈ Finset.Icc 1 m, Dlo q r = 0 :=
        sum_eq_zero fun r hr => by
          unfold Dlo; rw [if_neg (by simp only [mem_Icc] at hr; omega)]
      have hD0 : Dlo q (m + 1) = 0 := if_neg (by omega)
      rw [hzero, hD0, add_zero]
      linarith [delta_nonneg q (m + 1)]

lemma sum_Dlo_le {q d : ℕ} (hq : 104 ≤ q) :
    ∑ r ∈ Finset.Icc 1 d, Dlo q r ≤ 4 / (100 * (q : ℚ)) := by
  have hsub : ∑ r ∈ Finset.Icc 1 d, Dlo q r ≤ ∑ r ∈ Finset.Icc 1 (3 * q), Dlo q r := by
    have hfilt : ∑ r ∈ Finset.Icc 1 d, Dlo q r =
        ∑ r ∈ (Finset.Icc 1 d).filter (· ≤ 3 * q), Dlo q r := by
      symm
      refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
      simp only [mem_filter, not_and] at hnot
      unfold Dlo; rw [if_neg (fun h => hnot hr h.2)]
    rw [hfilt]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Dlo_nonneg q _)
    intro r hr; simp only [mem_filter, mem_Icc] at hr ⊢; omega
  have h1 := sum_Dlo_le_four_mul (by omega : 4 ≤ q) (3 * q) le_rfl
  have h2 := delta_3q_le hq
  have hring : 4 * (1 / (100 * (q : ℚ))) = 4 / (100 * (q : ℚ)) := by ring
  linarith

/-! ### Explicit bounds on sVal q t (t ≤ 3) and aa q 3 for all q ≥ 15 -/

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

lemma sVal_one_exact {q : ℕ} (hq : 1 ≤ q) : sVal q 1 = ((q - 1 : ℕ) : ℚ) / (q : ℚ) := by
  rw [sVal_one]
  have hqpos : (q : ℚ) ≠ 0 := by positivity
  rw [Nat.cast_sub hq, Nat.cast_one]
  field_simp [hqpos]

lemma sVal_two_exact {q : ℕ} (hq : 4 ≤ q) :
    sVal q 2 = ((q * q - q - 4 : ℕ) : ℚ) / ((q : ℚ) * ((q + 1 : ℕ) : ℚ)) := by
  rw [sVal_two, sVal_one_exact (by omega)]
  have hqpos : (q : ℚ) ≠ 0 := by positivity
  have hq1pos : ((q + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsub1 : q + 4 ≤ q * q := by nlinarith
  have hcast1 : ((q * q - q - 4 : ℕ) : ℚ) = (q : ℚ) * (q : ℚ) - (q : ℚ) - 4 := by
    have hnat : (q * q - q - 4) + q + 4 = q * q := by omega
    have hQ : ((q * q - q - 4 : ℕ) : ℚ) + (q : ℚ) + 4 = (q : ℚ) * (q : ℚ) := by exact_mod_cast hnat
    linarith
  have hcast2 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast3 : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
  rw [hcast1, hcast2, hcast3]
  field_simp [hqpos, show (q : ℚ) + 1 ≠ 0 by positivity]
  ring

lemma sVal_three_exact {q : ℕ} (hq : 5 ≤ q) :
    sVal q 3 = ((q * q * q - 9 * q - 24 : ℕ) : ℚ) /
      ((q : ℚ) * ((q + 1 : ℕ) : ℚ) * ((q + 2 : ℕ) : ℚ)) := by
  rw [sVal_three q (by omega), sVal_two_exact (by omega), sVal_one_exact (by omega)]
  have hqpos : (q : ℚ) ≠ 0 := by positivity
  have hq1pos : ((q + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hq2pos : ((q + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hsub1 : q + 4 ≤ q * q := by nlinarith
  have hsub2 : 9 * q + 24 ≤ q * q * q := by nlinarith
  have hc1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((q * q - q - 4 : ℕ) : ℚ) = (q : ℚ) * (q : ℚ) - (q : ℚ) - 4 := by
    have hnat : (q * q - q - 4) + q + 4 = q * q := by omega
    have hQ : ((q * q - q - 4 : ℕ) : ℚ) + (q : ℚ) + 4 = (q : ℚ) * (q : ℚ) := by exact_mod_cast hnat
    linarith
  have hc3 : ((q * q * q - 9 * q - 24 : ℕ) : ℚ) = (q : ℚ) * (q : ℚ) * (q : ℚ) - 9 * (q : ℚ) - 24 := by
    have hnat : (q * q * q - 9 * q - 24) + 9 * q + 24 = q * q * q := by omega
    have hQ : ((q * q * q - 9 * q - 24 : ℕ) : ℚ) + 9 * (q : ℚ) + 24 = (q : ℚ) * (q : ℚ) * (q : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hq1 : ((q + 1 : ℕ) : ℚ) = (q : ℚ) + 1 := by push_cast; ring
  have hq2 : ((q + 2 : ℕ) : ℚ) = (q : ℚ) + 2 := by push_cast; ring
  rw [hc1, hc2, hc3, hq1, hq2]
  field_simp [hqpos, show (q : ℚ) + 1 ≠ 0 by positivity, show (q : ℚ) + 2 ≠ 0 by positivity]
  ring

lemma sVal_bounds {q : ℕ} (hq : 15 ≤ q) :
    (∀ t ≤ 3, 0 < sVal q t) ∧ sVal q 3 ≤ sVal q 2 ∧ sVal q 2 ≤ sVal q 1 ∧
      sVal q 1 ≤ 1 ∧ 1 - sVal q 3 ≤ 4 / (q : ℚ) := by
  have hqQ : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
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
      have h1 : 2 / (q : ℚ) ≤ 2 / 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hqQ
      have h2 : 4 / (q : ℚ) ^ 2 ≤ 4 / 15 ^ 2 :=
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
      have h1 : 8 / (q : ℚ) ^ 2 ≤ 8 / (15 * (q : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : 24 / (q : ℚ) ^ 3 ≤ 24 / (15 ^ 2 * (q : ℚ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h3 : 8 / (15 * (q : ℚ)) + 24 / (15 ^ 2 * (q : ℚ)) ≤ 1 / (q : ℚ) := by
        rw [show 8 / (15 * (q : ℚ)) = (8 / 15) / (q : ℚ) by ring,
            show 24 / (15 ^ 2 * (q : ℚ)) = (24 / 15 ^ 2) / (q : ℚ) by ring, ← add_div]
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

lemma aa_three_eq_sVal {q : ℕ} (hq : 15 ≤ q) : aa q 3 = sVal q 3 := by
  have hsb := sVal_bounds hq
  have hs1 := hsb.1 1 (by omega)
  have hs2 := hsb.1 2 (by omega)
  have hb1 : bb q 1 = (q : ℚ) / ((q : ℚ) + 1) := by
    rw [bb_succ, bb_zero, if_neg (by omega)]
    have hC0 : CC q 0 = 0 := by unfold CC Cval; simp
    rw [hC0]; ring
  have hw21 : ww q 2 1 = (q : ℚ) / ((q : ℚ) + 1) := by
    rw [ww_succ_pos (by omega), if_pos (by omega), if_neg (by omega), add_zero]
    simpa [ww_zero_eq_bb] using hb1
  have hw22 : ww q 2 2 = 1 := (ww_diag_one q 2).1
  have h1 : 1 ≤ ww q 2 1 / sVal q 2 := by
    rw [le_div_iff₀ hs2, one_mul, hw21]
    have hs1_eq := sVal_one q
    have hqQ : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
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

/-! ### Block 4: Cost Bounds and Positivity Induction for q ≥ 104 -/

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

lemma zz_le_eight_div_pow {q r : ℕ} (hr : r ≤ 7) (ℓ : ℕ) :
    zz q r ℓ ≤ 8 / (2 : ℚ) ^ r := by
  unfold zz zVal HsumVal
  split_ifs
  · have hzero : ∑ v ∈ Finset.Icc 3 (r - 1), (2 : ℚ) ^ v * (row q v).f ℓ = 0 :=
      sum_eq_zero fun v hv => by
        change (2 : ℚ) ^ v * ff q v ℓ = 0
        rw [ff_eq_zero_of_le7 (by simp only [mem_Icc] at hv; omega), mul_zero]
    rw [hzero, add_zero, inv_mul_eq_div]
  · rw [mul_zero]; positivity

lemma zz_le_one {q r : ℕ} (hr : 3 ≤ r) (ℓ : ℕ) : zz q r ℓ ≤ 1 := by
  by_cases h8 : 8 ≤ r
  · exact (zz_le_inv_32 h8 ℓ).trans (by norm_num)
  · have h := zz_le_eight_div_pow (q := q) (by omega : r ≤ 7) ℓ
    have h8le : (8 : ℚ) ≤ (2 : ℚ) ^ r := by
      have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      exact_mod_cast this
    have h1 : 8 / (2 : ℚ) ^ r ≤ 1 := by rw [div_le_one (by positivity)]; exact h8le
    exact h.trans h1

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

lemma aa_le_one {q R : ℕ} (hq : 15 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k) :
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

lemma ww_bounds {q R : ℕ} (hq : 15 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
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
            have hqle : (q : ℚ) ≤ ((q + (k + 1 - (i + 1)) : ℕ) : ℚ) := by
              exact_mod_cast (by omega : q ≤ q + (k + 1 - (i + 1)))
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
        · have hm : k + 1 - (i + 1) < 3 := by omega
          have ha0 : aa q (k + 1 - (i + 1)) = 0 := by
            interval_cases (k + 1 - (i + 1)) <;> simp [aa_zero, aa_one, aa_two]
          rw [ha0, zero_div, add_zero]
          exact hprev
        · linarith
        · exact hprev

lemma ww_le_nine_halves {q R : ℕ} (hq : 15 ≤ q) (hR : 2 * R < 7 * q)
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

lemma CC_le_sum_Wval {q R r : ℕ} (hq : 15 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k) (hrR : r ≤ R) :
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

lemma TT_le_sum_Wval {q R r : ℕ} (hq : 15 ≤ q) (hb : ∀ k ≤ R, 0 ≤ bb q k)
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

lemma Wval_bounds {q R r i : ℕ} (hq : 15 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) (hi2 : 2 ≤ i) (hir : i ≤ r + 1) :
    (i ≤ q / 8 → Wval q r i ≤ 13 / 10) ∧
    (Wval q r i ≤ 9 / 2) ∧
    (8 ≤ r → r ≤ i + 1 → Wval q r i ≤ 112 / 100) := by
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
      · by_cases hr8 : 8 ≤ r
        · have hw1 : ww q r (i - 1) ≤ 1 := hwb.2 (i - 1) (by omega)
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
        · have hw1 : ww q r (i - 1) ≤ 1 := hwb.2 (i - 1) (by omega)
          have hw2 : ww q r i ≤ 1 := hwb.2 i (by omega)
          have hrat : (i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ) ≤ 1 := by
            rw [div_le_one (by exact_mod_cast (by omega : 0 < q + r + 1 - i))]
            exact_mod_cast (by omega : i ≤ q + r + 1 - i)
          have hmul : fz q r (r + 2 - i) * ((i : ℚ) / ((q + r + 1 - i : ℕ) : ℚ)) * ww q r i ≤ 1 * 1 * 1 := by
            exact mul_le_mul (mul_le_mul (fz_le_one q r _) hrat (by positivity) zero_le_one) hw2 (hw_nn i) (by norm_num)
          linarith
    · rw [fz_eq_zero_of_out (by omega), zero_mul, zero_mul, add_zero]
      exact hw9 (i - 1)
  · intro hr8 hnear
    unfold Wval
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

lemma sum_geom_21_50 (n : ℕ) : ∑ k ∈ Finset.range n, (21 / 50 : ℚ) ^ k ≤ 50 / 29 := by
  have := geom_sum_mul (21 / 50 : ℚ) n
  have hpow : (0 : ℚ) ≤ (21 / 50 : ℚ) ^ n := by positivity
  linarith

lemma low_sum_xval {q r : ℕ} (hq : 15 ≤ q) :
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

lemma high_sum_Wval_xval {q R r : ℕ} (hq : 104 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
    ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i), Wval q r i * xval q (r + 1) i ≤
      (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1) := by
  let Shi := (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i)
  have hback_gen : ∀ i, 5 * (q / 2) < i → i ≤ r + 1 →
      xval q (r + 1) (i - 1) ≤ (21 / 50) * xval q (r + 1) i := by
    intro i hi1 hi2
    have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    have hrat : ((q + (r + 1) - (i - 1) : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 21 / 50 := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < 2 * i)) (by norm_num)]
      have hnat : (q + (r + 1) - (i - 1)) * 50 ≤ 21 * (2 * i) := by omega
      exact_mod_cast hnat
    have hipos : (0 : ℚ) < (i : ℚ) := by exact_mod_cast (by omega : 0 < i)
    have hpos_den : (0 : ℚ) < ((q + (r + 1) - (i - 1) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < q + (r + 1) - (i - 1))
    have hinv : xval q (r + 1) (i - 1) =
        (((q + (r + 1) - (i - 1) : ℕ) : ℚ) / (2 * (i : ℚ))) * xval q (r + 1) i := by
      rw [hsucc]; field_simp [hipos.ne', hpos_den.ne']
    rw [hinv]
    exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
  by_cases h5 : 5 * (q / 2) < r + 1
  · by_cases h3q : 3 * q < r + 1
    · have hD : Dterm q (r + 1) = xval q (r + 1) (r + 1) := by unfold Dterm delta; rw [if_pos h3q]
      have hD_nn : 0 ≤ Dterm q (r + 1) := Dterm_nonneg q (r + 1)
      have hDlo_nn : 0 ≤ Dlo q (r + 1) := Dlo_nonneg q (r + 1)
      have hback1 : xval q (r + 1) r ≤ (7 / 40) * Dterm q (r + 1) := by
        rw [hD]
        have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := r) (by omega)
        rw [show q + (r + 1) - r = q + 1 by omega] at hsucc
        have hpos_num : (0 : ℚ) < 2 * ((r + 1 : ℕ) : ℚ) := by positivity
        have hpos_den : (0 : ℚ) < ((q + 1 : ℕ) : ℚ) := by positivity
        have hinv : xval q (r + 1) r =
            (((q + 1 : ℕ) : ℚ) / (2 * ((r + 1 : ℕ) : ℚ))) * xval q (r + 1) (r + 1) := by
          rw [hsucc]; field_simp [hpos_num.ne', hpos_den.ne']
        rw [hinv]
        have hrat : ((q + 1 : ℕ) : ℚ) / (2 * ((r + 1 : ℕ) : ℚ)) ≤ 7 / 40 := by
          rw [div_le_div_iff₀ hpos_num (by norm_num)]
          have hnat : (q + 1) * 40 ≤ 7 * (2 * (r + 1)) := by omega
          exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
      have hback2 : xval q (r + 1) (r - 1) ≤ (7 / 40) * xval q (r + 1) r := by
        have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := r - 1) (by omega)
        rw [show r - 1 + 1 = r by omega, show q + (r + 1) - (r - 1) = q + 2 by omega] at hsucc
        have hrpos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
        have hpos_num : (0 : ℚ) < 2 * (r : ℚ) := by positivity
        have hpos_den : (0 : ℚ) < ((q + 2 : ℕ) : ℚ) := by positivity
        have hinv : xval q (r + 1) (r - 1) =
            (((q + 2 : ℕ) : ℚ) / (2 * (r : ℚ))) * xval q (r + 1) r := by
          rw [hsucc]; field_simp [hrpos.ne', hpos_den.ne']
        rw [hinv]
        have hrat : ((q + 2 : ℕ) : ℚ) / (2 * (r : ℚ)) ≤ 7 / 40 := by
          rw [div_le_div_iff₀ hpos_num (by norm_num)]
          have hnat : (q + 2) * 40 ≤ 7 * (2 * r) := by omega
          exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
      have hback3 : xval q (r + 1) (r - 2) ≤ (7 / 40) * xval q (r + 1) (r - 1) := by
        have hsucc := xval_succ_eq (q := q) (r := r + 1) (i := r - 2) (by omega)
        rw [show r - 2 + 1 = r - 1 by omega, show q + (r + 1) - (r - 2) = q + 3 by omega] at hsucc
        have hrm1pos : (0 : ℚ) < ((r - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < r - 1)
        have hpos_num : (0 : ℚ) < 2 * ((r - 1 : ℕ) : ℚ) := by positivity
        have hpos_den : (0 : ℚ) < ((q + 3 : ℕ) : ℚ) := by positivity
        have hinv : xval q (r + 1) (r - 2) =
            (((q + 3 : ℕ) : ℚ) / (2 * ((r - 1 : ℕ) : ℚ))) * xval q (r + 1) (r - 1) := by
          rw [hsucc]; field_simp [hrm1pos.ne', hpos_den.ne']
        rw [hinv]
        have hrat : ((q + 3 : ℕ) : ℚ) / (2 * ((r - 1 : ℕ) : ℚ)) ≤ 7 / 40 := by
          rw [div_le_div_iff₀ hpos_num (by norm_num)]
          have hnat : (q + 3) * 40 ≤ 7 * (2 * (r - 1)) := by omega
          exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right hrat (xval_nonneg _ _ _)
      have hrm1_le : xval q (r + 1) (r - 1) ≤ (7 / 40) ^ 2 * Dterm q (r + 1) := by
        calc xval q (r + 1) (r - 1) ≤ (7 / 40) * xval q (r + 1) r := hback2
          _ ≤ (7 / 40) * ((7 / 40) * Dterm q (r + 1)) := mul_le_mul_of_nonneg_left hback1 (by norm_num)
          _ = (7 / 40) ^ 2 * Dterm q (r + 1) := by ring
      have hrm2_le : xval q (r + 1) (r - 2) ≤ (7 / 40) ^ 3 * Dterm q (r + 1) := by
        calc xval q (r + 1) (r - 2) ≤ (7 / 40) * xval q (r + 1) (r - 1) := hback3
          _ ≤ (7 / 40) * ((7 / 40) ^ 2 * Dterm q (r + 1)) := mul_le_mul_of_nonneg_left hrm1_le (by norm_num)
          _ = (7 / 40) ^ 3 * Dterm q (r + 1) := by ring
      let Stail := Shi.filter (· ≤ r - 2)
      have hgeom_i : ∀ i ∈ Stail,
          xval q (r + 1) i ≤ (21 / 50 : ℚ) ^ (r - 2 - i) * xval q (r + 1) (r - 2) := by
        intro i hi
        simp only [Stail, Shi, mem_filter, mem_Icc] at hi
        have hdec : ∀ k, k ≤ r - 2 - (5 * (q / 2) + 1) →
            xval q (r + 1) (r - 2 - k) ≤ (21 / 50 : ℚ) ^ k * xval q (r + 1) (r - 2) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hih := ih (by omega)
            have hb1 := hback_gen (r - 2 - k) (by omega) (by omega)
            rw [show r - 2 - k - 1 = r - 2 - (k + 1) by omega] at hb1
            rw [pow_succ']
            calc xval q (r + 1) (r - 2 - (k + 1))
                ≤ (21 / 50) * xval q (r + 1) (r - 2 - k) := hb1
              _ ≤ (21 / 50) * ((21 / 50 : ℚ) ^ k * xval q (r + 1) (r - 2)) :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
              _ = 21 / 50 * (21 / 50 : ℚ) ^ k * xval q (r + 1) (r - 2) := by ring
        have hsub : r - 2 - (r - 2 - i) = i := by omega
        simpa [hsub] using hdec (r - 2 - i) (by omega)
      have htail_le : ∑ i ∈ Stail, Wval q r i * xval q (r + 1) i ≤
          (9 / 2) * ((50 / 29) * (7 / 40) ^ 3 * Dterm q (r + 1)) := by
        calc ∑ i ∈ Stail, Wval q r i * xval q (r + 1) i
            ≤ ∑ i ∈ Stail, (9 / 2) * ((21 / 50 : ℚ) ^ (r - 2 - i) * xval q (r + 1) (r - 2)) := by
              refine sum_le_sum fun i hi => ?_
              have hi' := hi
              simp only [Stail, Shi, mem_filter, mem_Icc] at hi'
              have hW := (Wval_bounds (by omega) hrR hR hb hi'.1.1.1 hi'.1.1.2).2.1
              exact mul_le_mul hW (hgeom_i i hi) (xval_nonneg _ _ _) (by norm_num)
          _ = (9 / 2) * ((∑ i ∈ Stail, (21 / 50 : ℚ) ^ (r - 2 - i)) * xval q (r + 1) (r - 2)) := by
              rw [← mul_sum, ← sum_mul]
          _ ≤ (9 / 2) * ((50 / 29) * ((7 / 40) ^ 3 * Dterm q (r + 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have hsum_le : ∑ i ∈ Stail, (21 / 50 : ℚ) ^ (r - 2 - i) ≤ 50 / 29 := by
                have hinj : ∑ i ∈ Stail, (21 / 50 : ℚ) ^ (r - 2 - i) =
                    ∑ k ∈ Stail.image (fun i => r - 2 - i), (21 / 50 : ℚ) ^ k := by
                  rw [sum_image]
                  intro a ha b hb hab
                  dsimp only at hab
                  simp only [mem_coe, Stail, Shi, mem_filter, mem_Icc] at ha hb
                  omega
                rw [hinj]
                refine (sum_le_sum_of_subset_of_nonneg (t := Finset.range (r + 1)) ?_
                  (fun _ _ _ => by positivity)).trans (sum_geom_21_50 _)
                intro k hk
                rcases mem_image.mp hk with ⟨i, hi, rfl⟩
                simp only [Stail, Shi, mem_filter, mem_Icc, mem_range] at hi ⊢
                omega
              exact mul_le_mul hsum_le hrm2_le (xval_nonneg _ _ _) (by norm_num)
          _ = (9 / 2) * ((50 / 29) * (7 / 40) ^ 3 * Dterm q (r + 1)) := by ring
      have hsplit : Shi = insert (r + 1) (insert r (insert (r - 1) Stail)) := by
        ext i; simp only [Stail, Shi, mem_insert, mem_filter, mem_Icc]; omega
      have hW_top : Wval q r (r + 1) ≤ 112 / 100 :=
        (Wval_bounds (by omega) hrR hR hb (by omega) le_rfl).2.2 (by omega) (by omega)
      have hW_r : Wval q r r ≤ 112 / 100 :=
        (Wval_bounds (by omega) hrR hR hb (by omega) (by omega)).2.2 (by omega) (by omega)
      have hW_rm1 : Wval q r (r - 1) ≤ 112 / 100 :=
        (Wval_bounds (by omega) hrR hR hb (by omega) (by omega)).2.2 (by omega) (by omega)
      change ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1)
      rw [hsplit, sum_insert (by simp [Stail, Shi]; omega),
          sum_insert (by simp [Stail, Shi]; omega),
          sum_insert (by simp [Stail]; omega)]
      have ht1 : Wval q r (r + 1) * xval q (r + 1) (r + 1) ≤ (112 / 100) * Dterm q (r + 1) := by
        rw [← hD]; exact mul_le_mul_of_nonneg_right hW_top hD_nn
      have ht2 : Wval q r r * xval q (r + 1) r ≤ (112 / 100) * ((7 / 40) * Dterm q (r + 1)) :=
        mul_le_mul hW_r hback1 (xval_nonneg _ _ _) (by norm_num)
      have ht3 : Wval q r (r - 1) * xval q (r + 1) (r - 1) ≤
          (112 / 100) * ((7 / 40) ^ 2 * Dterm q (r + 1)) :=
        mul_le_mul hW_rm1 hrm1_le (xval_nonneg _ _ _) (by norm_num)
      linarith
    · have hDlo : Dlo q (r + 1) = xval q (r + 1) (r + 1) := by
        unfold Dlo delta; rw [if_pos ⟨h5, by omega⟩]
      have hD_nn : 0 ≤ Dterm q (r + 1) := Dterm_nonneg q (r + 1)
      have hgeom_i : ∀ i ∈ Shi,
          xval q (r + 1) i ≤ (21 / 50 : ℚ) ^ (r + 1 - i) * Dlo q (r + 1) := by
        intro i hi
        simp only [Shi, mem_filter, mem_Icc] at hi
        rw [hDlo]
        have hdec : ∀ k, k ≤ r + 1 - (5 * (q / 2) + 1) →
            xval q (r + 1) (r + 1 - k) ≤ (21 / 50 : ℚ) ^ k * xval q (r + 1) (r + 1) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hih := ih (by omega)
            have hb1 := hback_gen (r + 1 - k) (by omega) (by omega)
            rw [show r + 1 - k - 1 = r + 1 - (k + 1) by omega] at hb1
            rw [pow_succ']
            calc xval q (r + 1) (r + 1 - (k + 1))
                ≤ (21 / 50) * xval q (r + 1) (r + 1 - k) := hb1
              _ ≤ (21 / 50) * ((21 / 50 : ℚ) ^ k * xval q (r + 1) (r + 1)) :=
                  mul_le_mul_of_nonneg_left hih (by norm_num)
              _ = 21 / 50 * (21 / 50 : ℚ) ^ k * xval q (r + 1) (r + 1) := by ring
        have hsub : r + 1 - (r + 1 - i) = i := by omega
        simpa [hsub] using hdec (r + 1 - i) (by omega)
      have hsum_le : ∑ i ∈ Shi, (21 / 50 : ℚ) ^ (r + 1 - i) ≤ 50 / 29 := by
        have hinj : ∑ i ∈ Shi, (21 / 50 : ℚ) ^ (r + 1 - i) =
            ∑ k ∈ Shi.image (fun i => r + 1 - i), (21 / 50 : ℚ) ^ k := by
          rw [sum_image]
          intro a ha b hb hab
          dsimp only at hab
          simp only [mem_coe, Shi, mem_filter, mem_Icc] at ha hb
          omega
        rw [hinj]
        refine (sum_le_sum_of_subset_of_nonneg (t := Finset.range (r + 2)) ?_
          (fun _ _ _ => by positivity)).trans (sum_geom_21_50 _)
        intro k hk
        rcases mem_image.mp hk with ⟨i, hi, rfl⟩
        simp only [Shi, mem_filter, mem_Icc, mem_range] at hi ⊢
        omega
      have htot : ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (9 / 2) * (50 / 29) * Dlo q (r + 1) := by
        calc ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i
            ≤ ∑ i ∈ Shi, (9 / 2) * ((21 / 50 : ℚ) ^ (r + 1 - i) * Dlo q (r + 1)) := by
              refine sum_le_sum fun i hi => ?_
              have hi' := hi
              simp only [Shi, mem_filter, mem_Icc] at hi'
              have hW := (Wval_bounds (by omega) hrR hR hb hi'.1.1 hi'.1.2).2.1
              exact mul_le_mul hW (hgeom_i i hi) (xval_nonneg _ _ _) (by norm_num)
          _ = (9 / 2) * ((∑ i ∈ Shi, (21 / 50 : ℚ) ^ (r + 1 - i)) * Dlo q (r + 1)) := by
              rw [← mul_sum, ← sum_mul]
          _ ≤ (9 / 2) * ((50 / 29) * Dlo q (r + 1)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le (Dlo_nonneg q _)) (by norm_num)
          _ = (9 / 2) * (50 / 29) * Dlo q (r + 1) := by ring
      have hDlo_nn : 0 ≤ Dlo q (r + 1) := Dlo_nonneg q (r + 1)
      change ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1)
      linarith
  · have hemp : Shi = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro i hi; simp only [Shi, mem_filter, mem_Icc] at hi; omega
    change ∑ i ∈ Shi, Wval q r i * xval q (r + 1) i ≤ (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1)
    rw [hemp, sum_empty]
    have h1 := Dterm_nonneg q (r + 1)
    have h2 := Dlo_nonneg q (r + 1)
    linarith

lemma cost_bounds {q R r : ℕ} (hq : 104 ≤ q) (hrR : r ≤ R) (hR : 2 * (R + 1) < 7 * q)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1) :
    CC q r ≤ 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) +
        (7 / 10) * Dterm q (r + 1) + 4 * Dlo q (r + 1) ∧
    (3 ≤ r → TT q r ≤ 4 / ((q + r : ℕ) : ℚ) + (7 / 5) * Dterm q (r + 1)) := by
  have hb0 : ∀ k ≤ R, 0 ≤ bb q k := fun k hk => (hb k hk).1
  have hsplit_sum : ∀ g : ℕ → ℚ,
      ∑ i ∈ Finset.Icc 2 (r + 1), g i =
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), g i) +
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)), g i) +
        (∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i), g i) := by
    intro g
    let A := (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8)
    let B := (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2))
    let C := (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i)
    have hAB : Disjoint A B := by rw [disjoint_left]; intro i h1 h2; simp only [A, B, mem_filter] at h1 h2; omega
    have hABC : Disjoint (A ∪ B) C := by
      rw [disjoint_left]; intro i h1 h2; simp only [A, B, C, mem_union, mem_filter] at h1 h2; omega
    have hunion : Finset.Icc 2 (r + 1) = (A ∪ B) ∪ C := by
      ext i; simp only [A, B, C, mem_union, mem_filter, mem_Icc]; omega
    calc ∑ i ∈ Finset.Icc 2 (r + 1), g i = ∑ i ∈ (A ∪ B) ∪ C, g i := by rw [hunion]
      _ = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + (∑ i ∈ C, g i) := by rw [sum_union hABC, sum_union hAB]
  have hqQ : (104 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hqpos : (0 : ℚ) < (q : ℚ) := by linarith
  have hmid_card : (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2))).card : ℚ) ≤ 3 * (q : ℚ) := by
    have hsub : (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)) ⊆ Finset.Icc 1 (3 * q) := by
      intro i hi; simp only [mem_filter, mem_Icc] at hi ⊢; omega
    have hle := card_le_card hsub
    rw [Nat.card_Icc] at hle
    have hnat : ((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2))).card ≤ 3 * q := by omega
    exact_mod_cast hnat
  have hn_lt : ((q + r + 1 : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
    have hnat : 2 * (q + r + 1) ≤ 9 * q := by omega
    have hQ : (2 : ℚ) * ((q + r + 1 : ℕ) : ℚ) ≤ 9 * (q : ℚ) := by exact_mod_cast hnat
    linarith
  have hqr_le : ((q + r : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
    have : ((q + r : ℕ) : ℚ) ≤ ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : q + r ≤ q + r + 1)
    linarith
  have hlow := low_sum_xval (q := q) (r := r) (by omega)
  have hhi := high_sum_Wval_xval hq hrR hR hb
  constructor
  · refine (CC_le_sum_Wval (by omega) hb0 hrR).trans ?_
    rw [hsplit_sum]
    have hc_low : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 2) * Wval q r i * xval q (r + 1) i ≤
        7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (1 / 2) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), (13 / 20) * xval q (r + 1) i := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds (by omega) hrR hR hb hi.1.1 hi.1.2).1 hi.2
            have hx := xval_nonneg q (r + 1) i
            nlinarith
        _ = (13 / 20) * ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8), xval q (r + 1) i := by rw [← mul_sum]
        _ ≤ (13 / 20) * ((32 / 3) / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ))) :=
            mul_le_mul_of_nonneg_left hlow (by norm_num)
        _ ≤ 7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
            rw [mul_div_assoc']
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hc_mid : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
        (1 / 2) * Wval q r i * xval q (r + 1) i ≤
        1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
            (1 / 2) * Wval q r i * xval q (r + 1) i
          ≤ ∑ _i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
            (9 / 4) * (1 / (140 * (q : ℚ) ^ 3)) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds (by omega) hrR hR hb hi.1.1 hi.1.2).2.1
            have hx := (xval_le_delta hi.1.2).trans (delta_le_inv_140q3 hq hi.2.1 hi.2.2)
            have hxnn := xval_nonneg q (r + 1) i
            have : (1 / 2) * Wval q r i ≤ 9 / 4 := by linarith
            exact mul_le_mul this hx hxnn (by norm_num)
        _ = (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2))).card : ℚ) *
            ((9 / 4) * (1 / (140 * (q : ℚ) ^ 3))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (q : ℚ)) * ((9 / 4) * (1 / (140 * (q : ℚ) ^ 3))) :=
            mul_le_mul_of_nonneg_right hmid_card (by positivity)
        _ = (27 / 560) / (q : ℚ) ^ 2 := by field_simp; ring
        _ ≤ 1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hprod : ((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ) ≤ (81 / 4) * (q : ℚ) ^ 2 := by
              nlinarith
            nlinarith [show (0 : ℚ) ≤ (q : ℚ) ^ 2 by positivity]
    have hc_hi : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
        (1 / 2) * Wval q r i * xval q (r + 1) i ≤ (7 / 10) * Dterm q (r + 1) + 4 * Dlo q (r + 1) := by
      have hrew : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
          (1 / 2) * Wval q r i * xval q (r + 1) i =
          (1 / 2) * ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i), Wval q r i * xval q (r + 1) i := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [hrew]; linarith
    have hadd : 7 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) +
        1 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) =
        8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) := by ring
    linarith
  · intro hr3
    refine (TT_le_sum_Wval (by omega) hb0 hr3 hrR).trans ?_
    rw [hsplit_sum]
    have ht_low : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (52 / 15) / ((q + r : ℕ) : ℚ) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (· ≤ q / 8),
            ((((q + r + 1 : ℕ) : ℚ) / 4) * (13 / 10)) * xval q (r + 1) i := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds (by omega) hrR hR hb hi.1.1 hi.1.2).1 hi.2
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ ((q + r + 1 : ℕ) : ℚ) / 4 := by
              refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
              exact_mod_cast (by omega : 4 ≤ 2 * i)
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds (by omega : 15 ≤ q)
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
    have ht_mid : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (1 / 10) / ((q + r : ℕ) : ℚ) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ _i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2)),
            (18 * (9 / 2)) * (1 / (140 * (q : ℚ) ^ 3)) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hW := (Wval_bounds (by omega) hrR hR hb hi.1.1 hi.1.2).2.1
            have hx := (xval_le_delta hi.1.2).trans (delta_le_inv_140q3 hq hi.2.1 hi.2.2)
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 18 := by
              rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * i))]
              have hnat : q + r + 1 ≤ 36 * i := by omega
              have hQ : ((q + r + 1 : ℕ) : ℚ) ≤ 36 * (i : ℚ) := by exact_mod_cast hnat
              linarith
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds (by omega : 15 ≤ q)
              have hw := (nonneg_aa_ww hsb.1 hb0 r hrR).2
              exact add_nonneg (hw _) (mul_nonneg (mul_nonneg (fz_nonneg _ _ _) (by positivity)) (hw _))
            exact mul_le_mul (mul_le_mul hrat hW hW_nn (by norm_num)) hx (xval_nonneg _ _ _) (by norm_num)
        _ = (((Finset.Icc 2 (r + 1)).filter (fun i => q / 8 < i ∧ i ≤ 5 * (q / 2))).card : ℚ) *
            ((18 * (9 / 2)) * (1 / (140 * (q : ℚ) ^ 3))) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (3 * (q : ℚ)) * ((18 * (9 / 2)) * (1 / (140 * (q : ℚ) ^ 3))) :=
            mul_le_mul_of_nonneg_right hmid_card (by positivity)
        _ = (243 / 140) / (q : ℚ) ^ 2 := by field_simp; ring
        _ ≤ (1 / 10) / ((q + r : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have ht_hi : ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
        (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i ≤
        (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1) := by
      calc ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
            (((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ))) * Wval q r i * xval q (r + 1) i
          ≤ ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
            1 * (Wval q r i * xval q (r + 1) i) := by
            refine sum_le_sum fun i hi => ?_
            simp only [mem_filter, mem_Icc] at hi
            have hrat : ((q + r + 1 : ℕ) : ℚ) / (2 * (i : ℚ)) ≤ 1 := by
              rw [div_le_one (by exact_mod_cast (by omega : 0 < 2 * i))]
              have hnat : q + r + 1 ≤ 2 * i := by omega
              exact_mod_cast hnat
            have hW_nn : 0 ≤ Wval q r i := by
              unfold Wval
              have hsb := sVal_bounds (by omega : 15 ≤ q)
              have hw := (nonneg_aa_ww hsb.1 hb0 r hrR).2
              exact add_nonneg (hw _) (mul_nonneg (mul_nonneg (fz_nonneg _ _ _) (by positivity)) (hw _))
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hrat (mul_nonneg hW_nn (xval_nonneg _ _ _))
        _ = ∑ i ∈ (Finset.Icc 2 (r + 1)).filter (fun i => 5 * (q / 2) < i),
            Wval q r i * xval q (r + 1) i := by simp
        _ ≤ (7 / 5) * Dterm q (r + 1) + 8 * Dlo q (r + 1) := hhi
    have hDlo_le : 8 * Dlo q (r + 1) ≤ (36 / 100) / ((q + r : ℕ) : ℚ) := by
      have hd3 : Dlo q (r + 1) ≤ 1 / (100 * (q : ℚ)) := by
        unfold Dlo
        split_ifs with hcond
        · exact (delta_le_max_endpoints (q := q) (a := q) (b := 3 * q) (i := r + 1)
            (by omega) hcond.2 (by omega)).trans (by
              have hstep : ∀ j, q ≤ j → j ≤ 3 * q → delta q j ≤ delta q (3 * q) := by
                intro j hqj hj3
                induction h3 : 3 * q - j generalizing j with
                | zero =>
                  have hj : j = 3 * q := by omega
                  rw [hj]
                | succ m ihm =>
                  have := ihm (j + 1) (by omega) (by omega) (by omega)
                  exact (delta_step_ge_of_ge hqj).trans this
              exact (max_le (hstep q le_rfl (by omega)) le_rfl).trans (delta_3q_le hq))
        · positivity
      calc 8 * Dlo q (r + 1) ≤ 8 * (1 / (100 * (q : ℚ))) := by linarith
        _ = (8 / 100) / (q : ℚ) := by ring
        _ ≤ (36 / 100) / ((q + r : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hsum_const : (52 / 15 : ℚ) / ((q + r : ℕ) : ℚ) + (1 / 10) / ((q + r : ℕ) : ℚ) +
        (36 / 100) / ((q + r : ℕ) : ℚ) ≤ 4 / ((q + r : ℕ) : ℚ) := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

lemma positivity_up_to {q d : ℕ} (hq : 104 ≤ q) (hleaf : SatisfiesLeafCount d (d + q - 1)) :
    ∀ R ≤ d, (∀ k ≤ R, 0 < bb q k ∧ bb q k ≤ 1) ∧ (∀ k < R, bb q (k + 1) ≤ bb q k) := by
  have hd_lt : 2 * d < 7 * q := two_mul_d_lt_seven_mul_q (by omega) hleaf
  have hD_sum : ∑ r ∈ Finset.Icc 1 d, Dterm q r ≤ 9 / 8 := sum_Dterm_le_nine_eighths (by omega) hleaf
  have hDlo_sum : ∑ r ∈ Finset.Icc 1 d, Dlo q r ≤ 4 / (100 * (q : ℚ)) := sum_Dlo_le hq
  have hsb := sVal_bounds (by omega : 15 ≤ q)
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
        CC q r ≤ 8 / (((q + r + 1 : ℕ) : ℚ) * ((q + r : ℕ) : ℚ)) +
          (7 / 10) * Dterm q (r + 1) + 4 * Dlo q (r + 1) ∧
        (3 ≤ r → TT q r ≤ 4 / ((q + r : ℕ) : ℚ) + (7 / 5) * Dterm q (r + 1)) :=
      fun r hr => cost_bounds hq hr (by omega) hb01
    have hba_diff : ∀ k, 3 ≤ k → k ≤ R + 1 →
        bb q (k - 1) - aa q k ≤ 4 / (q : ℚ) + (7 / 5) * Dterm q k := by
      intro k hk3 hkR
      induction k, hk3 using Nat.le_induction with
      | base =>
        rw [show 3 - 1 = 2 by omega, aa_three_eq_sVal (by omega)]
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
          (7 / 10) * Dterm q (r + 1) + 4 * Dlo q (r + 1) +
          (if r < 7 then 1 / (q : ℚ)
           else (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1)) := by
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
          else (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1) := by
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
          have hcast_n : ((q + r + 1 : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
          calc (bb q r - aa q (r + 1)) / (q + r + 1 : ℚ)
              ≤ (4 / (q : ℚ) + (7 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ) :=
                div_le_div_of_nonneg_right hdiff hpos_n.le
            _ = (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + ((7 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ) := by
                rw [hcast_n, add_div]
            _ ≤ (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1) := by
                refine add_le_add le_rfl ?_
                by_cases hD : 3 * q < r + 1
                · have h4q : 4 * (q : ℚ) ≤ (q + r + 1 : ℚ) := by
                    have hnat : 4 * q ≤ q + r + 1 := by omega
                    have hQ : 4 * (q : ℚ) ≤ ((q + r + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
                    push_cast at hQ; linarith
                  calc ((7 / 5) * Dterm q (r + 1)) / (q + r + 1 : ℚ)
                      ≤ ((7 / 5) * Dterm q (r + 1)) / (4 * (q : ℚ)) :=
                        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Dterm_nonneg q _)) (by positivity) h4q
                    _ = (7 / (20 * (q : ℚ))) * Dterm q (r + 1) := by ring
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
      have hsum_Dlo : ∑ r ∈ Finset.range (R + 1), Dlo q (r + 1) ≤ 4 / (100 * (q : ℚ)) := by
        have heq : ∑ r ∈ Finset.range (R + 1), Dlo q (r + 1) = ∑ m ∈ Finset.Icc 1 (R + 1), Dlo q m := by
          refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
          · intro r hr; simp only [mem_range, mem_Icc] at hr ⊢; omega
          · intro r₁ _ r₂ _ h; omega
          · intro m hm; simp only [mem_Icc] at hm
            exact ⟨m - 1, by simp only [mem_range]; omega, by omega⟩
          · intro _ _; rfl
        rw [heq]
        refine (sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 d) ?_
          (fun _ _ _ => Dlo_nonneg q _)).trans hDlo_sum
        intro m hm; simp only [mem_Icc] at hm ⊢; omega
      have hsum_tele : ∑ r ∈ Finset.range (R + 1),
          8 * (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) ≤ (56 / 9) / (q : ℚ) := by
        rw [← mul_sum]
        have ht := Finset.sum_range_sub' (fun r => (1 : ℚ) / ((q + r : ℕ) : ℚ)) (R + 1)
        simp only [Nat.add_zero] at ht
        have heq : ∑ r ∈ Finset.range (R + 1), (1 / ((q + r : ℕ) : ℚ) - 1 / ((q + r + 1 : ℕ) : ℚ)) =
            1 / (q : ℚ) - 1 / ((q + (R + 1) : ℕ) : ℚ) := by
          convert ht using 2; simp [add_assoc]
        rw [heq]
        have hqR : ((q + (R + 1) : ℕ) : ℚ) ≤ (9 / 2) * (q : ℚ) := by
          have hnat : 2 * (q + (R + 1)) ≤ 9 * q := by omega
          have hQ : (2 : ℚ) * ((q + (R + 1) : ℕ) : ℚ) ≤ 9 * (q : ℚ) := by exact_mod_cast hnat
          linarith
        have hlb : 2 / (9 * (q : ℚ)) ≤ 1 / ((q + (R + 1) : ℕ) : ℚ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hring : 8 * (1 / (q : ℚ) - 2 / (9 * (q : ℚ))) = (56 / 9) / (q : ℚ) := by ring
        linarith
      have hsum_harm : ∑ r ∈ Finset.range (R + 1), (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) ≤ 8 / (q : ℚ) := by
        let S1 := (Finset.range (R + 1)).filter (· < q)
        let S2 := (Finset.range (R + 1)).filter (fun r => q ≤ r ∧ r < 2 * q)
        let S3 := (Finset.range (R + 1)).filter (fun r => 2 * q ≤ r)
        have h12 : Disjoint S1 S2 := by rw [disjoint_left]; intro r h1 h2; simp only [S1, S2, mem_filter] at h1 h2; omega
        have h123 : Disjoint (S1 ∪ S2) S3 := by
          rw [disjoint_left]; intro r h1 h2; simp only [S1, S2, S3, mem_union, mem_filter] at h1 h2; omega
        have hun : Finset.range (R + 1) = (S1 ∪ S2) ∪ S3 := by
          ext r; simp only [S1, S2, S3, mem_union, mem_filter, mem_range]; omega
        rw [hun, sum_union h123, sum_union h12]
        have hp1 : ∑ r ∈ S1, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) ≤ 4 / (q : ℚ) := by
          have hc : (S1.card : ℚ) ≤ (q : ℚ) := by
            have hsub : S1 ⊆ Finset.range q := by intro r hr; simp only [S1, mem_filter, mem_range] at hr ⊢; exact hr.2
            have := card_le_card hsub; rw [card_range] at this; exact_mod_cast this
          calc ∑ r ∈ S1, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ)
              ≤ ∑ _r ∈ S1, (4 / (q : ℚ)) / (q : ℚ) := by
                refine sum_le_sum fun r _ => div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (by exact_mod_cast (by omega : q ≤ q + r + 1))
            _ = (S1.card : ℚ) * ((4 / (q : ℚ)) / (q : ℚ)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (q : ℚ) * ((4 / (q : ℚ)) / (q : ℚ)) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 4 / (q : ℚ) := by field_simp
        have hp2 : ∑ r ∈ S2, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) ≤ 2 / (q : ℚ) := by
          have hc : (S2.card : ℚ) ≤ (q : ℚ) := by
            have hsub : S2 ⊆ Finset.Ico q (2 * q) := by
              intro r hr; simp only [S2, mem_filter, mem_Ico] at hr ⊢; exact hr.2
            have := card_le_card hsub; rw [Nat.card_Ico] at this
            have : S2.card ≤ q := by omega
            exact_mod_cast this
          calc ∑ r ∈ S2, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ)
              ≤ ∑ _r ∈ S2, (4 / (q : ℚ)) / (2 * (q : ℚ)) := by
                refine sum_le_sum fun r hr => div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                simp only [S2, mem_filter] at hr
                exact_mod_cast (by omega : 2 * q ≤ q + r + 1)
            _ = (S2.card : ℚ) * ((4 / (q : ℚ)) / (2 * (q : ℚ))) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (q : ℚ) * ((4 / (q : ℚ)) / (2 * (q : ℚ))) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 2 / (q : ℚ) := by field_simp; ring
        have hp3 : ∑ r ∈ S3, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) ≤ 2 / (q : ℚ) := by
          have hc : (S3.card : ℚ) ≤ (3 / 2) * (q : ℚ) := by
            have hsub : S3 ⊆ Finset.Ico (2 * q) (R + 1) := by
              intro r hr; simp only [S3, mem_filter, mem_range, mem_Ico] at hr ⊢; exact ⟨hr.2, hr.1⟩
            have := card_le_card hsub; rw [Nat.card_Ico] at this
            have hnat : 2 * S3.card ≤ 3 * q := by omega
            have hQ : (2 : ℚ) * (S3.card : ℚ) ≤ 3 * (q : ℚ) := by exact_mod_cast hnat
            linarith
          calc ∑ r ∈ S3, (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ)
              ≤ ∑ _r ∈ S3, (4 / (q : ℚ)) / (3 * (q : ℚ)) := by
                refine sum_le_sum fun r hr => div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                simp only [S3, mem_filter] at hr
                exact_mod_cast (by omega : 3 * q ≤ q + r + 1)
            _ = (S3.card : ℚ) * ((4 / (q : ℚ)) / (3 * (q : ℚ))) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((3 / 2) * (q : ℚ)) * ((4 / (q : ℚ)) / (3 * (q : ℚ))) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 2 / (q : ℚ) := by field_simp; ring
        have hring : (4 : ℚ) / (q : ℚ) + 2 / (q : ℚ) + 2 / (q : ℚ) = 8 / (q : ℚ) := by ring
        linarith
      have hsum_if : ∑ r ∈ Finset.range (R + 1),
          (if r < 7 then 1 / (q : ℚ)
           else (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1)) ≤
          7 / (q : ℚ) + 8 / (q : ℚ) + (7 / (20 * (q : ℚ))) * (9 / 8) := by
        have hle_each : ∀ r ∈ Finset.range (R + 1),
            (if r < 7 then 1 / (q : ℚ)
             else (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1)) ≤
            (if r < 7 then 1 / (q : ℚ) else 0) +
            (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) + (7 / (20 * (q : ℚ))) * Dterm q (r + 1) := by
          intro r _
          split_ifs
          · have h1 : (0 : ℚ) ≤ (4 / (q : ℚ)) / ((q + r + 1 : ℕ) : ℚ) := by positivity
            have h2 : (0 : ℚ) ≤ (7 / (20 * (q : ℚ))) * Dterm q (r + 1) :=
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
        have hpart3 : ∑ r ∈ Finset.range (R + 1), (7 / (20 * (q : ℚ))) * Dterm q (r + 1) ≤
            (7 / (20 * (q : ℚ))) * (9 / 8) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_D (by positivity)
        linarith
      have htotal : 1 - bb q (R + 1) ≤
          (56 / 9) / (q : ℚ) + (7 / 10) * (9 / 8) + 4 * (4 / (100 * (q : ℚ))) +
          7 / (q : ℚ) + 8 / (q : ℚ) + (7 / (20 * (q : ℚ))) * (9 / 8) := by
        rw [htele]
        refine (sum_le_sum hstep_loss).trans ?_
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
        have hDpart : ∑ r ∈ Finset.range (R + 1), (7 / 10) * Dterm q (r + 1) ≤ (7 / 10) * (9 / 8) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_D (by norm_num)
        have hDlopart : ∑ r ∈ Finset.range (R + 1), 4 * Dlo q (r + 1) ≤ 4 * (4 / (100 * (q : ℚ))) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hsum_Dlo (by norm_num)
        linarith
      have hqQ : (104 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hqinv : (1 : ℚ) / (q : ℚ) ≤ 1 / 104 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hqQ
      have hnum : (56 / 9) / (q : ℚ) + (7 / 10) * (9 / 8) + 4 * (4 / (100 * (q : ℚ))) +
          7 / (q : ℚ) + 8 / (q : ℚ) + (7 / (20 * (q : ℚ))) * (9 / 8) =
          (156787 / 7200) * (1 / (q : ℚ)) + 63 / 80 := by ring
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

theorem case_ge_104 {q d : ℕ} (hq : 104 ≤ q) (hleaf : SatisfiesLeafCount d (d + q - 1)) :
    AdmitsMonotoneEmbedding d (d + q) := by
  have hsb := sVal_bounds (by omega : 15 ≤ q)
  have hpos := (positivity_up_to hq hleaf d le_rfl).1
  exact sufficiency_criterion (by omega) hsb.1 (fun k hk => (hpos k hk).1)

end OMA.P_mo_168099_R2_H2

namespace OMA.P_mo_168099_R2_H2

open Finset OMA.S_mo_168099

/-! ### Block 5: Leaf-count failure verifier and Scalar interval verifier (24 ≤ q ≤ 103) -/

def nmax (a b : ℕ) : ℕ := match Nat.ble a b with | true => b | false => a
def nmin (a b : ℕ) : ℕ := match Nat.ble a b with | true => a | false => b
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma nmax_eq (a b : ℕ) : nmax a b = max a b := by
  unfold nmax
  cases h : Nat.ble a b
  · have hlt : b < a := by
      by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
    exact (max_eq_left hlt.le).symm
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    exact (max_eq_right hle).symm

lemma nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have hlt : b < a := by
      by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
    exact (min_eq_right hlt.le).symm
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    exact (min_eq_left hle).symm

lemma le_ceilDiv_cast {a b : ℕ} (hb : 0 < b) : (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have hnat : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    omega
  exact_mod_cast hnat

lemma div_nat_cast_le (a b : ℕ) : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [le_div_iff₀ (by exact_mod_cast (Nat.pos_of_ne_zero hb))]
    exact_mod_cast Nat.div_mul_le_self a b

def pow2Aux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => match Nat.ble n 128 with
    | true => 2 ^ n
    | false => 2 ^ 128 * pow2Aux k (n - 128)

def pow2 (n : ℕ) : ℕ := pow2Aux (n / 128 + 1) n

lemma pow2Aux_eq : ∀ k n, n ≤ 128 * k → pow2Aux k n = 2 ^ n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    intro n hn
    unfold pow2Aux
    cases h : Nat.ble n 128
    · have hgt : 128 < n := by
        by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
      rw [ih (n - 128) (by omega), ← pow_add, show 128 + (n - 128) = n by omega]
    · rfl

lemma pow2_eq (n : ℕ) : pow2 n = 2 ^ n :=
  pow2Aux_eq (n / 128 + 1) n (by omega)

def checkLeafFailAux (n q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | i' + 1, k, c, acc =>
    checkLeafFailAux n q i' (k + 1) (c * (n - k) / (k + 1)) (acc + c)

def checkLeafFail (q d : ℕ) : Bool :=
  Nat.ble (checkLeafFailAux (d + q) q q 0 1 0 + 1) (pow2 (d + 1))

lemma choose_step_nat (n k : ℕ) : n.choose k * (n - k) / (k + 1) = n.choose (k + 1) := by
  have h := choose_succ_mul n k
  rw [mul_comm (n.choose k), ← h, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]

lemma choose_back_step {m j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ m) :
    m.choose j * j / (m + 1 - j) = m.choose (j - 1) := by
  have h := choose_succ_mul m (j - 1)
  have h1 : j - 1 + 1 = j := by omega
  have h2 : m - (j - 1) = m + 1 - j := by omega
  rw [h1, h2] at h
  have hpos : 0 < m + 1 - j := by omega
  rw [mul_comm (m.choose j), h, Nat.mul_div_cancel_left _ hpos]

lemma checkLeafFailAux_eq (n q : ℕ) :
    ∀ i k acc, checkLeafFailAux n q i k (n.choose k) acc =
      acc + ∑ j ∈ Finset.Ico k (k + i), n.choose j := by
  intro i
  induction i with
  | zero => intro k acc; simp [checkLeafFailAux]
  | succ i ih =>
    intro k acc
    simp only [checkLeafFailAux, choose_step_nat]
    rw [ih (k + 1) (acc + n.choose k)]
    have hIco : Finset.Ico k (k + (i + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + i)) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    rw [hIco, sum_insert (by simp only [mem_Ico]; omega)]
    ring

lemma checkLeafFail_sound {q d : ℕ} (h : checkLeafFail q d = true) :
    ¬ SatisfiesLeafCount (d + 1) (d + q) := by
  unfold checkLeafFail at h
  have hle : checkLeafFailAux (d + q) q q 0 1 0 + 1 ≤ pow2 (d + 1) := Nat.le_of_ble_eq_true h
  rw [pow2_eq] at hle
  have haux := checkLeafFailAux_eq (d + q) q q 0 0
  simp only [Nat.choose_zero_right, zero_add] at haux
  rw [haux] at hle
  have hsymm : ∑ j ∈ Finset.Ico 0 q, (d + q).choose j =
      ∑ i ∈ Finset.Icc (d + 1) (d + q), (d + q).choose i := by
    refine Finset.sum_bij (fun j _ => d + q - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
    · intro i hi; simp only [mem_Icc] at hi
      exact ⟨d + q - i, by simp only [mem_Ico]; omega, by omega⟩
    · intro j hj; simp only [mem_Ico] at hj
      exact (Nat.choose_symm (by omega : j ≤ d + q)).symm
  rw [hsymm] at hle
  unfold SatisfiesLeafCount
  omega

lemma d_le_of_leafFail {q d D : ℕ} (hq : 1 ≤ q)
    (hleaf : SatisfiesLeafCount d (d + q - 1))
    (hfail : ¬ SatisfiesLeafCount (D + 1) (D + q)) : d ≤ D := by
  by_contra hlt
  have hD1 : D + 1 ≤ d := by omega
  have hdown : ∀ y, D + 1 ≤ y → SatisfiesLeafCount y (y + (q - 1)) →
      SatisfiesLeafCount (D + 1) (D + 1 + (q - 1)) := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base => intro h; exact h
    | succ y _ ih =>
      intro h
      rw [show y + 1 + (q - 1) = (y + (q - 1)) + 1 by omega] at h
      exact ih (OMA.R_mo_168099_R2.count_back h)
  have h1 : SatisfiesLeafCount d (d + (q - 1)) := by
    rwa [show d + (q - 1) = d + q - 1 by omega]
  have h2 := hdown d hD1 h1
  rw [show D + 1 + (q - 1) = D + q by omega] at h2
  exact hfail h2

/-! ### Unimodality of 2^j / choose(m, j) -/

lemma pow_two_div_choose_unimodal {m a b j : ℕ} (ha : a ≤ j) (hb : j ≤ b) (hbm : b ≤ m) :
    (2 : ℚ) ^ j / ((m.choose j : ℕ) : ℚ) ≤
      max ((2 : ℚ) ^ a / ((m.choose a : ℕ) : ℚ)) ((2 : ℚ) ^ b / ((m.choose b : ℕ) : ℚ)) := by
  have hstep_le : ∀ k, 3 * k + 3 ≤ m →
      (2 : ℚ) ^ (k + 1) / ((m.choose (k + 1) : ℕ) : ℚ) ≤ (2 : ℚ) ^ k / ((m.choose k : ℕ) : ℚ) := by
    intro k hk
    have hpos1 : (0 : ℚ) < ((m.choose (k + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ m)
    have hpos2 : (0 : ℚ) < ((m.choose k : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
    rw [div_le_div_iff₀ hpos1 hpos2, pow_succ']
    have hid : ((k + 1 : ℕ) : ℚ) * ((m.choose (k + 1) : ℕ) : ℚ) =
        ((m - k : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) := by exact_mod_cast choose_succ_mul m k
    have h2k : 2 * ((k + 1 : ℕ) : ℚ) ≤ ((m - k : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 * (k + 1) ≤ m - k)
    have hmul : 2 * ((k + 1 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) ≤
        ((k + 1 : ℕ) : ℚ) * ((m.choose (k + 1) : ℕ) : ℚ) := by
      rw [hid]; exact mul_le_mul_of_nonneg_right h2k hpos2.le
    have hposk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hcancel : 2 * ((m.choose k : ℕ) : ℚ) ≤ ((m.choose (k + 1) : ℕ) : ℚ) := by nlinarith
    nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ k by positivity]
  have hstep_ge : ∀ k, k < m → m ≤ 3 * k + 2 →
      (2 : ℚ) ^ k / ((m.choose k : ℕ) : ℚ) ≤ (2 : ℚ) ^ (k + 1) / ((m.choose (k + 1) : ℕ) : ℚ) := by
    intro k hkm hk
    have hpos1 : (0 : ℚ) < ((m.choose (k + 1) : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : k + 1 ≤ m)
    have hpos2 : (0 : ℚ) < ((m.choose k : ℕ) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ m)
    rw [div_le_div_iff₀ hpos2 hpos1, pow_succ']
    have hid : ((k + 1 : ℕ) : ℚ) * ((m.choose (k + 1) : ℕ) : ℚ) =
        ((m - k : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) := by exact_mod_cast choose_succ_mul m k
    have h2k : ((m - k : ℕ) : ℚ) ≤ 2 * ((k + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : m - k ≤ 2 * (k + 1))
    have hmul : ((k + 1 : ℕ) : ℚ) * ((m.choose (k + 1) : ℕ) : ℚ) ≤
        2 * ((k + 1 : ℕ) : ℚ) * ((m.choose k : ℕ) : ℚ) := by
      rw [hid]; exact mul_le_mul_of_nonneg_right h2k hpos2.le
    have hposk : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
    have hcancel : ((m.choose (k + 1) : ℕ) : ℚ) ≤ 2 * ((m.choose k : ℕ) : ℚ) := by nlinarith
    nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ k by positivity]
  by_cases hjp : j ≤ m / 3
  · refine le_max_of_le_left ?_
    induction j, ha using Nat.le_induction with
    | base => exact le_rfl
    | succ k hka ih => exact (hstep_le k (by omega)).trans (ih (by omega) (by omega))
  · refine le_max_of_le_right ?_
    have hpj : m / 3 ≤ j := by omega
    clear hjp
    revert hbm
    induction b, hb using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hjk ih => intro hkm; exact (ih (by omega)).trans (hstep_ge k (by omega) (by omega))

/-! ### Scalar verifier for 24 ≤ q ≤ 103 -/

def S : ℕ := 1048576

def s3Floor (q : ℕ) : ℕ :=
  (S * (q * q * q - 9 * q - 24)) / (q * (q + 1) * (q + 2))

lemma s3Floor_le {q : ℕ} (hq : 15 ≤ q) : (s3Floor q : ℚ) / (S : ℚ) ≤ aa q 3 := by
  rw [aa_three_eq_sVal hq, sVal_three_exact (by omega)]
  unfold s3Floor
  have hSpos : (0 : ℚ) < (S : ℚ) := by unfold S; norm_num
  have hden_pos : (0 : ℚ) < ((q * (q + 1) * (q + 2) : ℕ) : ℚ) := by positivity
  calc (((S * (q * q * q - 9 * q - 24)) / (q * (q + 1) * (q + 2)) : ℕ) : ℚ) / (S : ℚ)
      ≤ (((S * (q * q * q - 9 * q - 24) : ℕ) : ℚ) / ((q * (q + 1) * (q + 2) : ℕ) : ℚ)) / (S : ℚ) :=
        div_le_div_of_nonneg_right (div_nat_cast_le _ _) hSpos.le
    _ = ((q * q * q - 9 * q - 24 : ℕ) : ℚ) / ((q : ℚ) * ((q + 1 : ℕ) : ℚ) * ((q + 2 : ℕ) : ℚ)) := by
        push_cast; field_simp [hSpos.ne']

def lowLoop (q r n fNum zNum : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, _, c, ch, th, dh3 => (c, ch, th, dh3)
  | rem + 1, j, p2, c, ch, th, dh3 =>
    let c' := c * (n - j) / j
    let l := r - j
    let isSmall := Nat.ble l 3
    let wj := match isSmall with | true => S | false => S + ceilDiv (j * S) q
    let B := ceilDiv (wj * p2) c'
    let ch1 := ch + j * B
    let th1 := th + B
    match isSmall with
    | true =>
      let i := j + 1
      let e := c' * (n - i) / i
      let Y := ceilDiv (S * p2) e
      lowLoop q r n fNum zNum rem (j + 1) (p2 * 2) c' (ch1 + ceilDiv (fNum * i * Y) 32) th1 (dh3 + ceilDiv (zNum * Y) 32)
    | false =>
      lowLoop q r n fNum zNum rem (j + 1) (p2 * 2) c' ch1 th1 dh3

def hiLoop (q r n fNum zNum : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, p2, c, ch, th, dh3 => (p2, c, ch, th, dh3)
  | rem + 1, j, p2, c, ch, th, dh3 =>
    let l := r - j
    let isSmall := Nat.ble l 3
    let wj := match isSmall with | true => S | false => S + ceilDiv (j * S) q
    let B := ceilDiv (wj * p2) c
    let ch1 := ch + j * B
    let th1 := th + B
    let c' := c * j / (n - j)
    match isSmall with
    | true =>
      let i := j + 1
      let e := c * (n - i) / i
      let Y := ceilDiv (S * p2) e
      hiLoop q r n fNum zNum rem (j - 1) (p2 / 2) c' (ch1 + ceilDiv (fNum * i * Y) 32) th1 (dh3 + ceilDiv (zNum * Y) 32)
    | false =>
      hiLoop q r n fNum zNum rem (j - 1) (p2 / 2) c' ch1 th1 dh3

def scalarRows (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | rem + 1, r, bl, al, cTop, p2Top =>
    let n := q + r
    let cTop' := match Nat.ble r 1 with | true => 1 | false => cTop * (n - 1) / (r - 1)
    let p2Top' := match Nat.ble r 1 with | true => 1 | false => p2Top * 2
    let fNum := match Nat.ble r 8 with | true => 0 | false => 1
    let zNum := match Nat.ble 9 r with | true => 1 | false => 256 / p2Top'
    let jMax := r - 1
    let kHi := match Nat.ble (2 * r) (5 * q) with | true => 3 | false => 6
    let jLowEnd := nmin jMax 5
    let (cLoPrev, ch1, th1, dh1) := lowLoop q r n fNum zNum jLowEnd 1 2 1 0 0 0
    let jMidLo := 6
    let jMidHi := jMax - kHi
    let jHiStart := nmax (jLowEnd + 1) (jMidHi + 1)
    let hiCnt := match Nat.ble jHiStart jMax with | true => jMax - jHiStart + 1 | false => 0
    let (p2HiNext, cHiNext, ch2, th2, dh2) := hiLoop q r n fNum zNum hiCnt jMax p2Top' cTop' ch1 th1 dh1
    let (ch3, th3) :=
      match Nat.ble jMidLo jMidHi with
      | true =>
        let cLo := cLoPrev * (n - jMidLo) / jMidLo
        let wMax := S + ceilDiv (jMidHi * S) q
        let bLo := ceilDiv (wMax * 64) cLo
        let bHi := ceilDiv (wMax * p2HiNext) cHiNext
        let bMid := nmax bLo bHi
        let cntMid := jMidHi - jMidLo + 1
        (ch2 + cntMid * jMidHi * bMid, th2 + cntMid * bMid)
      | false => (ch2, th2)
    let al' :=
      match Nat.ble r 2 with
      | true => 0
      | false =>
        match Nat.beq r 3 with
        | true => s3Floor q
        | false => nmin al (bl - th3 - dh2)
    let act := match Nat.ble 8 r with | true => al' | false => 0
    let num := (n - 1) * bl + act
    match Nat.ble num ch3 with
    | true => false
    | false =>
      let bl' := (num - ch3) / n
      match Nat.beq bl' 0 with
      | true => false
      | false => scalarRows q rem (r + 1) bl' al' cTop' p2Top'

def checkScalar (q d : ℕ) : Bool :=
  scalarRows q d 1 S 0 1 1

/-! ### Soundness of scalarRows -/

def termC (q r j : ℕ) : ℚ :=
  (j : ℚ) * UU q (r - 1) (j + 1) +
    ff q (r - 1) (r - j) * max (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1) - (j : ℚ) * UU q (r - 1) (j + 1)) 0

def termT (q r j : ℕ) : ℚ :=
  (if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q (r - 1) (j + 1) +
    zz q (r - 1) (r - j) * max (VV q (r - 1) (j + 1) - UU q (r - 1) (j + 1)) 0

lemma single_term_bound {q R r fNum zNum j : ℕ} (hq : 15 ≤ q) (hr1 : 1 ≤ r) (hrR : r - 1 ≤ R)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1)
    (hj1 : 1 ≤ j) (hjr : j ≤ r - 1)
    (hf : ff q (r - 1) (r - j) ≤ (fNum : ℚ) / 32)
    (hz : 4 ≤ r → zz q (r - 1) (r - j) ≤ (zNum : ℚ) / 32) :
    let n := q + r
    let c := (n - 1).choose j
    let isSmall := Nat.ble (r - j) 3
    let wj := match isSmall with | true => S | false => S + ceilDiv (j * S) q
    let B := ceilDiv (wj * 2 ^ j) c
    let (dc, dt, dd) :=
      match isSmall with
      | true =>
        let i := j + 1
        let e := c * (n - i) / i
        let Y := ceilDiv (S * 2 ^ j) e
        (j * B + ceilDiv (fNum * i * Y) 32, B, ceilDiv (zNum * Y) 32)
      | false => (j * B, B, 0)
    (S : ℚ) * termC q r j ≤ (dc : ℚ) ∧
      (4 ≤ r → (S : ℚ) * termT q r j ≤ (dt : ℚ) + (dd : ℚ)) := by
  intro n c isSmall wj B
  have hSpos : (0 : ℚ) < (S : ℚ) := by unfold S; norm_num
  have hsb := sVal_bounds hq
  have hw_nn := (nonneg_aa_ww hsb.1 (fun k hk => (hb k hk).1) (r - 1) hrR).2
  have hwb := ww_bounds hq hb (r - 1) hrR
  have hn1 : q + (r - 1) = n - 1 := by omega
  have hc_pos : 0 < c := Nat.choose_pos (by omega : j ≤ n - 1)
  have hU_nn : 0 ≤ UU q (r - 1) (j + 1) := by
    unfold UU Uval; exact div_nonneg (mul_nonneg (by positivity) (hw_nn _)) (by positivity)
  have hV_nn : 0 ≤ VV q (r - 1) (j + 1) := by
    unfold VV Vval; exact div_nonneg (mul_nonneg (by positivity) (hw_nn _)) (by positivity)
  have hU_le_B : (S : ℚ) * UU q (r - 1) (j + 1) ≤ (B : ℚ) := by
    have hw_le : (S : ℚ) * ww q (r - 1) j ≤ (wj : ℚ) := by
      dsimp only [wj, isSmall]
      cases hle : Nat.ble (r - j) 3
      · have h1 := hwb.1 j
        have h2 : (S : ℚ) * ((j : ℚ) / (q : ℚ)) ≤ (ceilDiv (j * S) q : ℚ) := by
          have h3 := le_ceilDiv_cast (a := j * S) (b := q) (by omega)
          push_cast at h3
          have : (S : ℚ) * ((j : ℚ) / (q : ℚ)) = (j : ℚ) * (S : ℚ) / (q : ℚ) := by ring
          linarith
        push_cast; nlinarith
      · have h3 : r - j ≤ 3 := Nat.le_of_ble_eq_true hle
        have h1 := hwb.2 j (by omega)
        dsimp only; nlinarith
    have hUeq : (S : ℚ) * UU q (r - 1) (j + 1) =
        ((S : ℚ) * ww q (r - 1) j) * (2 : ℚ) ^ j / (c : ℚ) := by
      unfold UU Uval ww; simp only [Nat.add_sub_cancel, hn1]; ring
    rw [hUeq]
    calc ((S : ℚ) * ww q (r - 1) j) * (2 : ℚ) ^ j / (c : ℚ)
        ≤ ((wj : ℚ) * (2 : ℚ) ^ j) / (c : ℚ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw_le (by positivity)) (by positivity)
      _ = ((wj * 2 ^ j : ℕ) : ℚ) / (c : ℚ) := by push_cast; ring
      _ ≤ (B : ℚ) := le_ceilDiv_cast hc_pos
  have hcoef_le : (if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) ≤ 1 := by
    split_ifs
    · have : (0 : ℚ) ≤ ((2 : ℚ) ^ j)⁻¹ := by positivity
      linarith
    · exact le_rfl
  dsimp only [isSmall]
  cases hle : Nat.ble (r - j) 3
  · have hgt : 3 < r - j := by
      by_contra h; exact Bool.false_ne_true (hle.symm.trans (Nat.ble_eq_true_of_le (by omega)))
    have hff0 : ff q (r - 1) (r - j) = 0 := ff_eq_zero_of_out (by omega)
    have hzz0 : zz q (r - 1) (r - j) = 0 := zz_eq_zero_of_out (by omega)
    constructor
    · unfold termC; rw [hff0, zero_mul, add_zero]
      push_cast
      have h1 : (S : ℚ) * ((j : ℚ) * UU q (r - 1) (j + 1)) = (j : ℚ) * ((S : ℚ) * UU q (r - 1) (j + 1)) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hU_le_B (by positivity)
    · intro _
      unfold termT; rw [hzz0, zero_mul, add_zero, Nat.cast_zero, add_zero]
      calc (S : ℚ) * ((if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q (r - 1) (j + 1))
          ≤ (S : ℚ) * (1 * UU q (r - 1) (j + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef_le hU_nn) hSpos.le
        _ = (S : ℚ) * UU q (r - 1) (j + 1) := by ring
        _ ≤ (B : ℚ) := hU_le_B
  · have h3 : r - j ≤ 3 := Nat.le_of_ble_eq_true hle
    have he_eq : c * (n - (j + 1)) / (j + 1) = (n - 1).choose (j + 1) := by
      have hsub : n - (j + 1) = (n - 1) - j := by omega
      rw [hsub]; exact choose_step_nat (n - 1) j
    have he_pos : 0 < c * (n - (j + 1)) / (j + 1) := by
      rw [he_eq]; exact Nat.choose_pos (by omega : j + 1 ≤ n - 1)
    have hV_le_Y : (S : ℚ) * VV q (r - 1) (j + 1) ≤ (ceilDiv (S * 2 ^ j) (c * (n - (j + 1)) / (j + 1)) : ℚ) := by
      have hw1 : ww q (r - 1) (j + 1) ≤ 1 := hwb.2 (j + 1) (by omega)
      have hVeq : (S : ℚ) * VV q (r - 1) (j + 1) =
          (S : ℚ) * (2 : ℚ) ^ j * ww q (r - 1) (j + 1) / ((c * (n - (j + 1)) / (j + 1) : ℕ) : ℚ) := by
        unfold VV Vval ww; simp only [Nat.add_sub_cancel, hn1, he_eq]; ring
      rw [hVeq]
      calc (S : ℚ) * (2 : ℚ) ^ j * ww q (r - 1) (j + 1) / ((c * (n - (j + 1)) / (j + 1) : ℕ) : ℚ)
          ≤ (S : ℚ) * (2 : ℚ) ^ j * 1 / ((c * (n - (j + 1)) / (j + 1) : ℕ) : ℚ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw1 (by positivity)) (by positivity)
        _ = ((S * 2 ^ j : ℕ) : ℚ) / ((c * (n - (j + 1)) / (j + 1) : ℕ) : ℚ) := by push_cast; ring
        _ ≤ _ := le_ceilDiv_cast he_pos
    set Y := ceilDiv (S * 2 ^ j) (c * (n - (j + 1)) / (j + 1))
    constructor
    · unfold termC
      have hmax : max (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1) - (j : ℚ) * UU q (r - 1) (j + 1)) 0 ≤
          ((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1) := by
        refine max_le ?_ (mul_nonneg (by positivity) hV_nn)
        have : 0 ≤ (j : ℚ) * UU q (r - 1) (j + 1) := mul_nonneg (by positivity) hU_nn
        linarith
      have h1 : (S : ℚ) * ((j : ℚ) * UU q (r - 1) (j + 1)) ≤ (j : ℚ) * (B : ℚ) := by
        have : (S : ℚ) * ((j : ℚ) * UU q (r - 1) (j + 1)) = (j : ℚ) * ((S : ℚ) * UU q (r - 1) (j + 1)) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hU_le_B (by positivity)
      have h2 : (S : ℚ) * (ff q (r - 1) (r - j) *
          max (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1) - (j : ℚ) * UU q (r - 1) (j + 1)) 0) ≤
          (ceilDiv (fNum * (j + 1) * Y) 32 : ℚ) := by
        calc (S : ℚ) * (ff q (r - 1) (r - j) *
              max (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1) - (j : ℚ) * UU q (r - 1) (j + 1)) 0)
            ≤ (S : ℚ) * (ff q (r - 1) (r - j) * (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (ff_nonneg _ _ _)) hSpos.le
          _ ≤ (S : ℚ) * (((fNum : ℚ) / 32) * (((j + 1 : ℕ) : ℚ) * VV q (r - 1) (j + 1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (mul_nonneg (by positivity) hV_nn)) hSpos.le
          _ = ((fNum : ℚ) * ((j + 1 : ℕ) : ℚ) * ((S : ℚ) * VV q (r - 1) (j + 1))) / 32 := by ring
          _ ≤ ((fNum : ℚ) * ((j + 1 : ℕ) : ℚ) * (Y : ℚ)) / 32 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le_Y (by positivity)) (by norm_num)
          _ = ((fNum * (j + 1) * Y : ℕ) : ℚ) / (32 : ℕ) := by push_cast; ring
          _ ≤ (ceilDiv (fNum * (j + 1) * Y) 32 : ℚ) := le_ceilDiv_cast (by norm_num)
      rw [mul_add]; push_cast at h2 ⊢; linarith
    · intro hr4
      unfold termT
      have hmax : max (VV q (r - 1) (j + 1) - UU q (r - 1) (j + 1)) 0 ≤ VV q (r - 1) (j + 1) :=
        max_le (by linarith) hV_nn
      have h1 : (S : ℚ) * ((if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q (r - 1) (j + 1)) ≤ (B : ℚ) := by
        calc (S : ℚ) * ((if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q (r - 1) (j + 1))
            ≤ (S : ℚ) * (1 * UU q (r - 1) (j + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef_le hU_nn) hSpos.le
          _ = (S : ℚ) * UU q (r - 1) (j + 1) := by ring
          _ ≤ (B : ℚ) := hU_le_B
      have h2 : (S : ℚ) * (zz q (r - 1) (r - j) * max (VV q (r - 1) (j + 1) - UU q (r - 1) (j + 1)) 0) ≤
          (ceilDiv (zNum * Y) 32 : ℚ) := by
        calc (S : ℚ) * (zz q (r - 1) (r - j) * max (VV q (r - 1) (j + 1) - UU q (r - 1) (j + 1)) 0)
            ≤ (S : ℚ) * (zz q (r - 1) (r - j) * VV q (r - 1) (j + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (zz_nonneg _ _ _)) hSpos.le
          _ ≤ (S : ℚ) * (((zNum : ℚ) / 32) * VV q (r - 1) (j + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hz hr4) hV_nn) hSpos.le
          _ = ((zNum : ℚ) * ((S : ℚ) * VV q (r - 1) (j + 1))) / 32 := by ring
          _ ≤ ((zNum : ℚ) * (Y : ℚ)) / 32 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le_Y (by positivity)) (by norm_num)
          _ = ((zNum * Y : ℕ) : ℚ) / (32 : ℕ) := by push_cast; ring
          _ ≤ (ceilDiv (zNum * Y) 32 : ℚ) := le_ceilDiv_cast (by norm_num)
      rw [mul_add]; linarith

lemma lowLoop_sound {q R r fNum zNum : ℕ} (hq : 15 ≤ q) (hr1 : 1 ≤ r) (hrR : r - 1 ≤ R)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1)
    (hf : ∀ ℓ, ff q (r - 1) ℓ ≤ (fNum : ℚ) / 32)
    (hz : 4 ≤ r → ∀ ℓ, zz q (r - 1) ℓ ≤ (zNum : ℚ) / 32) :
    ∀ rem j ch th dh3, 1 ≤ j → j + rem ≤ r →
      let res := lowLoop q r (q + r) fNum zNum rem j (2 ^ j) ((q + r - 1).choose (j - 1)) ch th dh3
      res.1 = (q + r - 1).choose (j + rem - 1) ∧
      (ch : ℚ) + (S : ℚ) * ∑ k ∈ Finset.Ico j (j + rem), termC q r k ≤ (res.2.1 : ℚ) ∧
      (4 ≤ r → (th : ℚ) + (dh3 : ℚ) + (S : ℚ) * ∑ k ∈ Finset.Ico j (j + rem), termT q r k ≤
        (res.2.2.1 : ℚ) + (res.2.2.2 : ℚ)) := by
  intro rem
  induction rem with
  | zero =>
    intro j ch th dh3 _ _
    simp [lowLoop]
  | succ rem ih =>
    intro j ch th dh3 hj1 hjr
    have hc' : (q + r - 1).choose (j - 1) * (q + r - j) / j = (q + r - 1).choose j := by
      have hsub : q + r - j = (q + r - 1) - (j - 1) := by omega
      have h1 : j - 1 + 1 = j := by omega
      rw [hsub, ← h1]
      exact choose_step_nat (q + r - 1) (j - 1)
    have hsingle := single_term_bound hq hr1 hrR hb hj1 (by omega) (hf (r - j)) (fun h => hz h (r - j))
    have hIco : Finset.Ico j (j + (rem + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + rem)) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hpow : 2 ^ j * 2 = 2 ^ (j + 1) := by ring
    dsimp only [lowLoop]
    rw [hc', hpow]
    cases hle : Nat.ble (r - j) 3
    · dsimp only at hsingle; simp only [hle] at hsingle ⊢
      have hih := ih (j + 1) (ch + j * ceilDiv ((S + ceilDiv (j * S) q) * 2 ^ j) ((q + r - 1).choose j))
        (th + ceilDiv ((S + ceilDiv (j * S) q) * 2 ^ j) ((q + r - 1).choose j)) dh3 (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hih
      rw [show j + 1 + rem - 1 = j + (rem + 1) - 1 by omega] at hih
      refine ⟨hih.1, ?_, ?_⟩
      · rw [hIco, sum_insert (by simp only [mem_Ico]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.1, hih.2.1]
      · intro hr4
        rw [hIco, sum_insert (by simp only [mem_Ico]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.2 hr4, hih.2.2 hr4]
    · dsimp only at hsingle; simp only [hle] at hsingle ⊢
      have hih := ih (j + 1)
        (ch + j * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j) +
          ceilDiv (fNum * (j + 1) * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j * (q + r - (j + 1)) / (j + 1))) 32)
        (th + ceilDiv (S * 2 ^ j) ((q + r - 1).choose j))
        (dh3 + ceilDiv (zNum * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j * (q + r - (j + 1)) / (j + 1))) 32)
        (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hih
      rw [show j + 1 + rem - 1 = j + (rem + 1) - 1 by omega] at hih
      refine ⟨hih.1, ?_, ?_⟩
      · rw [hIco, sum_insert (by simp only [mem_Ico]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.1, hih.2.1]
      · intro hr4
        rw [hIco, sum_insert (by simp only [mem_Ico]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.2 hr4, hih.2.2 hr4]

lemma hiLoop_sound {q R r fNum zNum : ℕ} (hq : 15 ≤ q) (hr1 : 1 ≤ r) (hrR : r - 1 ≤ R)
    (hb : ∀ k ≤ R, 0 ≤ bb q k ∧ bb q k ≤ 1)
    (hf : ∀ ℓ, ff q (r - 1) ℓ ≤ (fNum : ℚ) / 32)
    (hz : 4 ≤ r → ∀ ℓ, zz q (r - 1) ℓ ≤ (zNum : ℚ) / 32) :
    ∀ rem j ch th dh3, rem ≤ j → j ≤ r - 1 →
      let res := hiLoop q r (q + r) fNum zNum rem j (2 ^ j) ((q + r - 1).choose j) ch th dh3
      res.1 = 2 ^ (j - rem) ∧
      res.2.1 = (q + r - 1).choose (j - rem) ∧
      (ch : ℚ) + (S : ℚ) * ∑ k ∈ Finset.Ioc (j - rem) j, termC q r k ≤ (res.2.2.1 : ℚ) ∧
      (4 ≤ r → (th : ℚ) + (dh3 : ℚ) + (S : ℚ) * ∑ k ∈ Finset.Ioc (j - rem) j, termT q r k ≤
        (res.2.2.2.1 : ℚ) + (res.2.2.2.2 : ℚ)) := by
  intro rem
  induction rem with
  | zero =>
    intro j ch th dh3 _ _
    simp [hiLoop]
  | succ rem ih =>
    intro j ch th dh3 hrem hjr
    have hj1 : 1 ≤ j := by omega
    have hpow : 2 ^ j / 2 = 2 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    have hc' : (q + r - 1).choose j * j / (q + r - j) = (q + r - 1).choose (j - 1) := by
      have hsub : q + r - j = (q + r - 1) + 1 - j := by omega
      rw [hsub]
      exact choose_back_step hj1 (by omega)
    have hsingle := single_term_bound hq hr1 hrR hb hj1 hjr (hf (r - j)) (fun h => hz h (r - j))
    have hIoc : Finset.Ioc (j - (rem + 1)) j = insert j (Finset.Ioc (j - (rem + 1)) (j - 1)) := by
      ext k; simp only [mem_Ioc, mem_insert]; omega
    dsimp only [hiLoop]
    rw [hpow, hc']
    cases hle : Nat.ble (r - j) 3
    · dsimp only at hsingle; simp only [hle] at hsingle ⊢
      have hih := ih (j - 1) (ch + j * ceilDiv ((S + ceilDiv (j * S) q) * 2 ^ j) ((q + r - 1).choose j))
        (th + ceilDiv ((S + ceilDiv (j * S) q) * 2 ^ j) ((q + r - 1).choose j)) dh3 (by omega) (by omega)
      rw [show j - 1 - rem = j - (rem + 1) by omega] at hih
      refine ⟨hih.1, hih.2.1, ?_, ?_⟩
      · rw [hIoc, sum_insert (by simp only [mem_Ioc]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.1, hih.2.2.1]
      · intro hr4
        rw [hIoc, sum_insert (by simp only [mem_Ioc]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.2 hr4, hih.2.2.2 hr4]
    · dsimp only at hsingle; simp only [hle] at hsingle ⊢
      have hih := ih (j - 1)
        (ch + j * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j) +
          ceilDiv (fNum * (j + 1) * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j * (q + r - (j + 1)) / (j + 1))) 32)
        (th + ceilDiv (S * 2 ^ j) ((q + r - 1).choose j))
        (dh3 + ceilDiv (zNum * ceilDiv (S * 2 ^ j) ((q + r - 1).choose j * (q + r - (j + 1)) / (j + 1))) 32)
        (by omega) (by omega)
      rw [show j - 1 - rem = j - (rem + 1) by omega] at hih
      refine ⟨hih.1, hih.2.1, ?_, ?_⟩
      · rw [hIoc, sum_insert (by simp only [mem_Ioc]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.1, hih.2.2.1]
      · intro hr4
        rw [hIoc, sum_insert (by simp only [mem_Ioc]; omega), mul_add]
        push_cast at hsingle hih ⊢; linarith [hsingle.2 hr4, hih.2.2.2 hr4]

lemma scalarRows_sound {q : ℕ} (hq : 15 ≤ q) :
    ∀ (rem r bl al : ℕ), 1 ≤ r →
      (∀ k ≤ r - 1, 0 < bb q k ∧ bb q k ≤ 1) →
      (bl : ℚ) / (S : ℚ) ≤ bb q (r - 1) →
      (al : ℚ) / (S : ℚ) ≤ aa q (r - 1) →
      scalarRows q rem r bl al ((q + r - 2).choose (r - 2)) (2 ^ (r - 2)) = true →
      ∀ k ≤ r - 1 + rem, 0 < bb q k ∧ bb q k ≤ 1 := by
  have hsb := sVal_bounds hq
  have hSpos : (0 : ℚ) < (S : ℚ) := by unfold S; norm_num
  intro rem
  induction rem with
  | zero =>
    intro r bl al _ hprev _ _ _ k hk
    exact hprev k (by omega)
  | succ rem ih =>
    intro r bl al hr1 hprev hbl hal hrun
    have hb01 : ∀ k ≤ r - 1, 0 ≤ bb q k ∧ bb q k ≤ 1 := fun k hk => ⟨(hprev k hk).1.le, (hprev k hk).2⟩
    have hb0 : ∀ k ≤ r - 1, 0 ≤ bb q k := fun k hk => (hprev k hk).1.le
    set n := q + r
    have hcTop_eq : (match Nat.ble r 1 with | true => 1 | false => (q + r - 2).choose (r - 2) * (n - 1) / (r - 1)) =
        (n - 1).choose (r - 1) := by
      cases h : Nat.ble r 1
      · have hr2 : 2 ≤ r := by
          by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        have hid : (r - 1) * (n - 1).choose (r - 1) = (n - 1) * (q + r - 2).choose (r - 2) := by
          have h1 := Nat.add_one_mul_choose_eq (q + r - 2) (r - 2)
          rw [show q + r - 2 + 1 = n - 1 by omega, show r - 2 + 1 = r - 1 by omega] at h1
          linarith
        dsimp only; rw [mul_comm _ (n - 1), ← hid, Nat.mul_div_cancel_left _ (by omega)]
      · have hr1' : r = 1 := by have := Nat.le_of_ble_eq_true h; omega
        subst hr1'; simp
    have hp2Top_eq : (match Nat.ble r 1 with | true => 1 | false => 2 ^ (r - 2) * 2) = 2 ^ (r - 1) := by
      cases h : Nat.ble r 1
      · have hr2 : 2 ≤ r := by
          by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
      · have hr1' : r = 1 := by have := Nat.le_of_ble_eq_true h; omega
        subst hr1'; simp
    dsimp only [scalarRows] at hrun
    rw [hcTop_eq, hp2Top_eq] at hrun
    set fNum := match Nat.ble r 8 with | true => 0 | false => 1
    set zNum := match Nat.ble 9 r with | true => 1 | false => 256 / 2 ^ (r - 1)
    have hf_bound : ∀ ℓ, ff q (r - 1) ℓ ≤ (fNum : ℚ) / 32 := by
      intro ℓ
      dsimp only [fNum]
      cases h : Nat.ble r 8
      · exact ff_le_inv_32 q (r - 1) ℓ
      · have h8 : r ≤ 8 := Nat.le_of_ble_eq_true h
        rw [ff_eq_zero_of_le7 (by omega)]; norm_num
    have hz_bound : 4 ≤ r → ∀ ℓ, zz q (r - 1) ℓ ≤ (zNum : ℚ) / 32 := by
      intro hr4 ℓ
      dsimp only [zNum]
      cases h : Nat.ble 9 r
      · have hr8 : r ≤ 8 := by
          by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        have hle1 := zz_le_eight_div_pow (q := q) (by omega : r - 1 ≤ 7) ℓ
        have hdiv : 2 ^ (r - 1) ∣ 256 := by
          have : 2 ^ (r - 1) ∣ 2 ^ 8 := Nat.pow_dvd_pow 2 (by omega)
          simpa using this
        have heq : ((256 / 2 ^ (r - 1) : ℕ) : ℚ) / 32 = 8 / (2 : ℚ) ^ (r - 1) := by
          have hmul : (256 / 2 ^ (r - 1)) * 2 ^ (r - 1) = 256 := Nat.div_mul_cancel hdiv
          have hQ : ((256 / 2 ^ (r - 1) : ℕ) : ℚ) * (2 : ℚ) ^ (r - 1) = 256 := by exact_mod_cast hmul
          have hpos : (0 : ℚ) < (2 : ℚ) ^ (r - 1) := by positivity
          field_simp [hpos.ne']; linarith
        linarith
      · have hr9 : 9 ≤ r := Nat.le_of_ble_eq_true h
        exact zz_le_inv_32 (by omega) ℓ
    set jMax := r - 1
    set kHi := match Nat.ble (2 * r) (5 * q) with | true => 3 | false => 6
    have hkHi3 : 3 ≤ kHi := by dsimp only [kHi]; cases Nat.ble (2 * r) (5 * q) <;> decide
    set jLowEnd := nmin jMax 5
    have hjLowEnd_eq : jLowEnd = min jMax 5 := nmin_eq _ _
    set lowRes := lowLoop q r n fNum zNum jLowEnd 1 2 1 0 0 0
    have hlow := lowLoop_sound hq hr1 le_rfl hb01 hf_bound hz_bound jLowEnd 1 0 0 0 le_rfl (by omega)
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.pow_one, Nat.cast_zero, zero_add] at hlow
    set jMidLo := 6
    set jMidHi := jMax - kHi
    set jHiStart := nmax (jLowEnd + 1) (jMidHi + 1)
    have hjHiStart_eq : jHiStart = max (jLowEnd + 1) (jMidHi + 1) := nmax_eq _ _
    have hjHi_pos : 1 ≤ jHiStart := by rw [hjHiStart_eq]; omega
    set hiCnt := match Nat.ble jHiStart jMax with | true => jMax - jHiStart + 1 | false => 0
    have hsub_id : ∀ a b : ℕ, 1 ≤ b → b ≤ a → a - b + 1 ≤ a ∧ a - (a - b + 1) = b - 1 := fun a b h1 h2 => by omega
    have hhiCnt_le : hiCnt ≤ jMax := by
      dsimp only [hiCnt]; cases h : Nat.ble jHiStart jMax
      · exact Nat.zero_le _
      · exact (hsub_id jMax jHiStart hjHi_pos (Nat.le_of_ble_eq_true h)).1
    set hiRes := hiLoop q r n fNum zNum hiCnt jMax (2 ^ jMax) ((n - 1).choose jMax) lowRes.2.1 lowRes.2.2.1 lowRes.2.2.2
    have hhi := hiLoop_sound hq hr1 le_rfl hb01 hf_bound hz_bound hiCnt jMax lowRes.2.1 lowRes.2.2.1 lowRes.2.2.2 hhiCnt_le le_rfl
    set midRes : ℕ × ℕ :=
      match Nat.ble jMidLo jMidHi with
      | true =>
        let cLo := lowRes.1 * (n - jMidLo) / jMidLo
        let wMax := S + ceilDiv (jMidHi * S) q
        let bLo := ceilDiv (wMax * 64) cLo
        let bHi := ceilDiv (wMax * hiRes.1) hiRes.2.1
        let bMid := nmax bLo bHi
        let cntMid := jMidHi - jMidLo + 1
        (hiRes.2.2.1 + cntMid * jMidHi * bMid, hiRes.2.2.2.1 + cntMid * bMid)
      | false => (hiRes.2.2.1, hiRes.2.2.2.1)
    -- Prove total C and T bounds!
    have hCC_eq : (n : ℚ) * CC q (r - 1) = ∑ j ∈ Finset.Icc 1 jMax, termC q r j := by
      unfold CC Cval
      have hnpos : (q : ℚ) + ((r - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
        exact_mod_cast (by omega : q + (r - 1) + 1 = n)
      have hne : (n : ℚ) ≠ 0 := by positivity
      rw [hnpos, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [mem_Icc] at hi
        unfold termC
        rw [show i - 1 + 1 = i by omega, show r - (i - 1) = r - 1 + 2 - i by omega]
        rfl
    have hTT_eq : TT q (r - 1) = ∑ j ∈ Finset.Icc 1 jMax, termT q r j := by
      unfold TT Tval
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [mem_Icc] at hi
        unfold termT
        rw [show i - 1 + 1 = i by omega, show r - (i - 1) = r - 1 + 2 - i by omega]
        rfl
    have hCT_bound : (S : ℚ) * ((n : ℚ) * CC q (r - 1)) ≤ (midRes.1 : ℚ) ∧
        (4 ≤ r → (S : ℚ) * TT q (r - 1) ≤ (midRes.2 : ℚ) + (hiRes.2.2.2.2 : ℚ)) := by
      rw [hCC_eq, hTT_eq]
      dsimp only [midRes]
      cases hmid : Nat.ble jMidLo jMidHi
      · have hnotmid : jMidHi < 6 := by
          by_contra h; exact Bool.false_ne_true (hmid.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        have hpart : Finset.Icc 1 jMax = Finset.Ico 1 (1 + jLowEnd) ∪ Finset.Ioc (jMax - hiCnt) jMax := by
          have hhi_eq : jMax - hiCnt = jLowEnd := by
            dsimp only [hiCnt]
            cases hb' : Nat.ble jHiStart jMax
            · dsimp only
              have : jMax < jHiStart := by
                by_contra h; exact Bool.false_ne_true (hb'.symm.trans (Nat.ble_eq_true_of_le (by omega)))
              omega
            · dsimp only; rw [(hsub_id jMax jHiStart hjHi_pos (Nat.le_of_ble_eq_true hb')).2, hjHiStart_eq, hjLowEnd_eq]; omega
          ext j; simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ico 1 (1 + jLowEnd)) (Finset.Ioc (jMax - hiCnt) jMax) := by
          have hhi_eq : jMax - hiCnt = jLowEnd := by
            dsimp only [hiCnt]
            cases hb' : Nat.ble jHiStart jMax
            · dsimp only
              have : jMax < jHiStart := by
                by_contra h; exact Bool.false_ne_true (hb'.symm.trans (Nat.ble_eq_true_of_le (by omega)))
              omega
            · dsimp only; rw [(hsub_id jMax jHiStart hjHi_pos (Nat.le_of_ble_eq_true hb')).2, hjHiStart_eq, hjLowEnd_eq]; omega
          rw [disjoint_left]; intro j h1 h2; simp only [mem_Ico, mem_Ioc] at h1 h2; omega
        rw [hpart, sum_union hdisj, sum_union hdisj, mul_add, mul_add]
        exact ⟨by linarith [hlow.2.1, hhi.2.2.1], fun hr4 => by linarith [hlow.2.2 hr4, hhi.2.2.2 hr4]⟩
      · have hmidle : jMidLo ≤ jMidHi := Nat.le_of_ble_eq_true hmid
        have hjLow5 : jLowEnd = 5 := by omega
        have hhi_eq : jMax - hiCnt = jMidHi := by
          dsimp only [hiCnt]
          have hle' : jHiStart ≤ jMax := by omega
          rw [Nat.ble_eq_true_of_le hle']; dsimp only; rw [(hsub_id jMax jHiStart hjHi_pos hle').2, hjHiStart_eq, hjLowEnd_eq]; omega
        have hpart : Finset.Icc 1 jMax =
            (Finset.Ico 1 (1 + jLowEnd) ∪ Finset.Icc jMidLo jMidHi) ∪ Finset.Ioc (jMax - hiCnt) jMax := by
          ext j; simp only [mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
        have hdisj1 : Disjoint (Finset.Ico 1 (1 + jLowEnd)) (Finset.Icc jMidLo jMidHi) := by
          rw [disjoint_left]; intro j h1 h2; simp only [mem_Ico, mem_Icc] at h1 h2; omega
        have hdisj2 : Disjoint (Finset.Ico 1 (1 + jLowEnd) ∪ Finset.Icc jMidLo jMidHi)
            (Finset.Ioc (jMax - hiCnt) jMax) := by
          rw [disjoint_left]; intro j h1 h2; simp only [mem_union, mem_Ico, mem_Icc, mem_Ioc] at h1 h2; omega
        have hcLo_eq : lowRes.1 * (n - jMidLo) / jMidLo = (n - 1).choose jMidLo := by
          rw [hlow.1, show 1 + jLowEnd - 1 = 5 by omega, show n - jMidLo = (n - 1) - 5 by omega,
              show jMidLo = 5 + 1 by omega]
          exact choose_step_nat (n - 1) 5
        have hcHi_eq : hiRes.2.1 = (n - 1).choose jMidHi := by rw [hhi.2.1, hhi_eq]
        have hp2Hi_eq : hiRes.1 = 2 ^ jMidHi := by rw [hhi.1, hhi_eq]
        set cLo := lowRes.1 * (n - jMidLo) / jMidLo
        set wMax := S + ceilDiv (jMidHi * S) q
        set bLo := ceilDiv (wMax * 64) cLo
        set bHi := ceilDiv (wMax * hiRes.1) hiRes.2.1
        set bMid := nmax bLo bHi
        have hbMid_eq : bMid = max bLo bHi := nmax_eq _ _
        have hwb := ww_bounds hq hb01 (r - 1) le_rfl
        have hU_mid : ∀ j ∈ Finset.Icc jMidLo jMidHi, (S : ℚ) * UU q (r - 1) (j + 1) ≤ (bMid : ℚ) := by
          intro j hj
          simp only [mem_Icc] at hj
          have hw_le : (S : ℚ) * ww q (r - 1) j ≤ (wMax : ℚ) := by
            have h1 := hwb.1 j
            have h2 : (j : ℚ) / (q : ℚ) ≤ (jMidHi : ℚ) / (q : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hj.2) (by positivity)
            have h3 := le_ceilDiv_cast (a := jMidHi * S) (b := q) (by omega)
            dsimp only [wMax]; push_cast at h3 ⊢
            have h4 : (S : ℚ) * ((jMidHi : ℚ) / (q : ℚ)) = (jMidHi : ℚ) * (S : ℚ) / (q : ℚ) := by ring
            nlinarith
          have hunim := pow_two_div_choose_unimodal (m := n - 1) (a := jMidLo) (b := jMidHi) (j := j)
            hj.1 hj.2 (by omega)
          have hUeq : (S : ℚ) * UU q (r - 1) (j + 1) =
              ((S : ℚ) * ww q (r - 1) j) * ((2 : ℚ) ^ j / (((n - 1).choose j : ℕ) : ℚ)) := by
            unfold UU Uval ww; simp only [Nat.add_sub_cancel, show q + (r - 1) = n - 1 by omega]; ring
          have hlo_le : (wMax : ℚ) * ((2 : ℚ) ^ jMidLo / (((n - 1).choose jMidLo : ℕ) : ℚ)) ≤ (bLo : ℚ) := by
            rw [← hcLo_eq]
            have hpos : 0 < cLo := by rw [hcLo_eq]; exact Nat.choose_pos (by omega)
            calc (wMax : ℚ) * ((2 : ℚ) ^ jMidLo / (cLo : ℚ))
                = ((wMax * 64 : ℕ) : ℚ) / (cLo : ℚ) := by push_cast; norm_num [jMidLo]; ring
              _ ≤ (bLo : ℚ) := le_ceilDiv_cast hpos
          have hhi_le : (wMax : ℚ) * ((2 : ℚ) ^ jMidHi / (((n - 1).choose jMidHi : ℕ) : ℚ)) ≤ (bHi : ℚ) := by
            rw [← hcHi_eq]
            have hpos : 0 < hiRes.2.1 := by rw [hcHi_eq]; exact Nat.choose_pos (by omega)
            calc (wMax : ℚ) * ((2 : ℚ) ^ jMidHi / (hiRes.2.1 : ℚ))
                = ((wMax * hiRes.1 : ℕ) : ℚ) / (hiRes.2.1 : ℚ) := by rw [hp2Hi_eq]; push_cast; ring
              _ ≤ (bHi : ℚ) := le_ceilDiv_cast hpos
          have hmax_le : (wMax : ℚ) * max ((2 : ℚ) ^ jMidLo / (((n - 1).choose jMidLo : ℕ) : ℚ))
              ((2 : ℚ) ^ jMidHi / (((n - 1).choose jMidHi : ℕ) : ℚ)) ≤ (bMid : ℚ) := by
            rw [hbMid_eq, Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
            exact max_le_max hlo_le hhi_le
          have hw_nn := (nonneg_aa_ww hsb.1 hb0 (r - 1) le_rfl).2 j
          rw [hUeq]
          calc ((S : ℚ) * ww q (r - 1) j) * ((2 : ℚ) ^ j / (((n - 1).choose j : ℕ) : ℚ))
              ≤ (wMax : ℚ) * ((2 : ℚ) ^ j / (((n - 1).choose j : ℕ) : ℚ)) :=
                mul_le_mul_of_nonneg_right hw_le (by positivity)
            _ ≤ (wMax : ℚ) * max ((2 : ℚ) ^ jMidLo / (((n - 1).choose jMidLo : ℕ) : ℚ))
                  ((2 : ℚ) ^ jMidHi / (((n - 1).choose jMidHi : ℕ) : ℚ)) :=
                mul_le_mul_of_nonneg_left hunim (by positivity)
            _ ≤ (bMid : ℚ) := hmax_le
        have hmid_C : (S : ℚ) * ∑ j ∈ Finset.Icc jMidLo jMidHi, termC q r j ≤
            (((jMidHi - jMidLo + 1) * jMidHi * bMid : ℕ) : ℚ) := by
          rw [mul_sum]
          calc ∑ j ∈ Finset.Icc jMidLo jMidHi, (S : ℚ) * termC q r j
              ≤ ∑ _j ∈ Finset.Icc jMidLo jMidHi, (jMidHi : ℚ) * (bMid : ℚ) := by
                refine sum_le_sum fun j hj => ?_
                have hj' := mem_Icc.mp hj
                unfold termC
                rw [ff_eq_zero_of_out (by omega), zero_mul, add_zero]
                have h1 : (S : ℚ) * ((j : ℚ) * UU q (r - 1) (j + 1)) =
                    (j : ℚ) * ((S : ℚ) * UU q (r - 1) (j + 1)) := by ring
                rw [h1]
                have hU_nn : 0 ≤ (S : ℚ) * UU q (r - 1) (j + 1) := by
                  unfold UU Uval
                  exact mul_nonneg hSpos.le (div_nonneg (mul_nonneg (by positivity) ((nonneg_aa_ww hsb.1 hb0 (r - 1) le_rfl).2 _)) (by positivity))
                exact mul_le_mul (by exact_mod_cast hj'.2) (hU_mid j hj) hU_nn (by positivity)
            _ = (((Finset.Icc jMidLo jMidHi).card : ℕ) : ℚ) * ((jMidHi : ℚ) * (bMid : ℚ)) := by
                rw [sum_const, nsmul_eq_mul]
            _ = (((jMidHi - jMidLo + 1) * jMidHi * bMid : ℕ) : ℚ) := by
                rw [Nat.card_Icc, show jMidHi + 1 - jMidLo = jMidHi - jMidLo + 1 by omega]; push_cast; ring
        have hmid_T : (S : ℚ) * ∑ j ∈ Finset.Icc jMidLo jMidHi, termT q r j ≤
            (((jMidHi - jMidLo + 1) * bMid : ℕ) : ℚ) := by
          rw [mul_sum]
          calc ∑ j ∈ Finset.Icc jMidLo jMidHi, (S : ℚ) * termT q r j
              ≤ ∑ _j ∈ Finset.Icc jMidLo jMidHi, (bMid : ℚ) := by
                refine sum_le_sum fun j hj => ?_
                have hj' := mem_Icc.mp hj
                unfold termT
                rw [zz_eq_zero_of_out (by omega), zero_mul, add_zero]
                have hcoef : (if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) ≤ 1 := by
                  split_ifs
                  · linarith [show (0 : ℚ) ≤ ((2 : ℚ) ^ j)⁻¹ by positivity]
                  · exact le_rfl
                have hU_nn : 0 ≤ UU q (r - 1) (j + 1) := by
                  unfold UU Uval
                  exact div_nonneg (mul_nonneg (by positivity) ((nonneg_aa_ww hsb.1 hb0 (r - 1) le_rfl).2 _)) (by positivity)
                calc (S : ℚ) * ((if 3 < r - j then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UU q (r - 1) (j + 1))
                    ≤ (S : ℚ) * (1 * UU q (r - 1) (j + 1)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef hU_nn) hSpos.le
                  _ = (S : ℚ) * UU q (r - 1) (j + 1) := by ring
                  _ ≤ (bMid : ℚ) := hU_mid j hj
            _ = (((Finset.Icc jMidLo jMidHi).card : ℕ) : ℚ) * (bMid : ℚ) := by
                rw [sum_const, nsmul_eq_mul]
            _ = (((jMidHi - jMidLo + 1) * bMid : ℕ) : ℚ) := by
                rw [Nat.card_Icc, show jMidHi + 1 - jMidLo = jMidHi - jMidLo + 1 by omega]; push_cast; ring
        rw [hpart, sum_union hdisj2, sum_union hdisj1, sum_union hdisj2, sum_union hdisj1, mul_add, mul_add, mul_add, mul_add]
        push_cast at hmid_C hmid_T ⊢
        exact ⟨by linarith [hlow.2.1, hhi.2.2.1, hmid_C],
               fun hr4 => by linarith [hlow.2.2 hr4, hhi.2.2.2 hr4, hmid_T]⟩
    -- Now extract next step from hrun!
    set al' :=
      match Nat.ble r 2 with
      | true => 0
      | false =>
        match Nat.beq r 3 with
        | true => s3Floor q
        | false => nmin al (bl - midRes.2 - hiRes.2.2.2.2)
    set act := match Nat.ble 8 r with | true => al' | false => 0
    set num := (n - 1) * bl + act
    have hnum_gt : midRes.1 < num := by
      cases h : Nat.ble num midRes.1
      · by_contra hle; exact Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le (by omega)))
      · simp only [h] at hrun; exact absurd hrun Bool.false_ne_true
    have hnum_ble : Nat.ble num midRes.1 = false := by
      cases h : Nat.ble num midRes.1
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    set bl' := (num - midRes.1) / n
    have hbl'_pos : 0 < bl' := by
      simp only [hnum_ble] at hrun
      cases h : Nat.beq bl' 0
      · exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact Bool.false_ne_true h.symm
      · simp only [h] at hrun; exact absurd hrun Bool.false_ne_true
    have hbl'_beq : Nat.beq bl' 0 = false := by
      cases h : Nat.beq bl' 0
      · rfl
      · have : bl' = 0 := Nat.eq_of_beq_eq_true h
        omega
    have hrun_next : scalarRows q rem (r + 1) bl' al' ((n - 1).choose (r - 1)) (2 ^ (r - 1)) = true := by
      simpa only [hnum_ble, hbl'_beq] using hrun
    clear hrun
    have hal'_le : (al' : ℚ) / (S : ℚ) ≤ aa q r := by
      dsimp only [al']
      cases h2 : Nat.ble r 2
      · have hr3 : 3 ≤ r := by
          by_contra h; exact Bool.false_ne_true (h2.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        cases h3 : Nat.beq r 3
        · have hr4 : 4 ≤ r := by
            have hne : r ≠ 3 := fun heq => by subst heq; simp at h3
            omega
          rw [nmin_eq]
          have ha_eq : aa q r = max 0 (min (aa q (r - 1)) (bb q (r - 1) - TT q (r - 1))) := by
            have h := aa_succ_of_ge3 (q := q) (r := r - 1) (by omega)
            rwa [show r - 1 + 1 = r by omega] at h
          rw [ha_eq]
          by_cases hsub : bl ≤ midRes.2 + hiRes.2.2.2.2
          · have hzero : bl - midRes.2 - hiRes.2.2.2.2 = 0 := by omega
            rw [hzero, Nat.min_zero, Nat.cast_zero, zero_div]
            exact le_max_left _ _
          · refine le_max_of_le_right (le_min ?_ ?_)
            · calc ((min al (bl - midRes.2 - hiRes.2.2.2.2) : ℕ) : ℚ) / (S : ℚ)
                  ≤ (al : ℚ) / (S : ℚ) := div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left _ _) hSpos.le
                _ ≤ aa q (r - 1) := hal
            · have hle_sub : ((bl - midRes.2 - hiRes.2.2.2.2 : ℕ) : ℚ) =
                  (bl : ℚ) - (midRes.2 : ℚ) - (hiRes.2.2.2.2 : ℚ) := by
                have hnat : (bl - midRes.2 - hiRes.2.2.2.2) + midRes.2 + hiRes.2.2.2.2 = bl := by omega
                have hQ : ((bl - midRes.2 - hiRes.2.2.2.2 : ℕ) : ℚ) + (midRes.2 : ℚ) + (hiRes.2.2.2.2 : ℚ) = (bl : ℚ) := by
                  exact_mod_cast hnat
                linarith
              have hT := hCT_bound.2 hr4
              have hTdiv : TT q (r - 1) ≤ ((midRes.2 : ℚ) + (hiRes.2.2.2.2 : ℚ)) / (S : ℚ) := by
                rw [le_div_iff₀ hSpos, mul_comm]; exact hT
              calc ((min al (bl - midRes.2 - hiRes.2.2.2.2) : ℕ) : ℚ) / (S : ℚ)
                  ≤ ((bl - midRes.2 - hiRes.2.2.2.2 : ℕ) : ℚ) / (S : ℚ) :=
                    div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right _ _) hSpos.le
                _ = (bl : ℚ) / (S : ℚ) - ((midRes.2 : ℚ) + (hiRes.2.2.2.2 : ℚ)) / (S : ℚ) := by
                    rw [hle_sub]; ring
                _ ≤ bb q (r - 1) - TT q (r - 1) := by linarith
        · have hr3' : r = 3 := Nat.eq_of_beq_eq_true h3
          subst hr3'; exact s3Floor_le hq
      · have hr2 : r ≤ 2 := Nat.le_of_ble_eq_true h2
        rw [Nat.cast_zero, zero_div]
        interval_cases r <;> simp [aa_one, aa_two]
    have hact_le : (act : ℚ) / (S : ℚ) ≤ (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0) := by
      dsimp only [act]
      cases h8 : Nat.ble 8 r
      · have hr7 : r < 8 := by
          by_contra h; exact Bool.false_ne_true (h8.symm.trans (Nat.ble_eq_true_of_le (by omega)))
        rw [if_neg (by omega), Nat.cast_zero, zero_div]
      · have hr8 : 8 ≤ r := Nat.le_of_ble_eq_true h8
        by_cases hap : 0 < aa q r
        · rw [if_pos ⟨hr8, hap⟩]; exact hal'_le
        · have ha_nn : 0 ≤ aa q r := by
            have h := aa_succ_of_ge3 (q := q) (r := r - 1) (by omega)
            rw [show r - 1 + 1 = r by omega] at h
            rw [h]; exact le_max_left _ _
          have ha0 : aa q r = 0 := le_antisymm (not_lt.mp hap) ha_nn
          rw [if_neg (fun h => hap h.2)]
          linarith [hal'_le, ha0]
    have hbl'_le : (bl' : ℚ) / (S : ℚ) ≤ bb q r := by
      have hbb_eq : bb q r =
          (((n - 1 : ℕ) : ℚ) * bb q (r - 1) + (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0)) / (n : ℚ) -
            CC q (r - 1) := by
        have h := bb_succ q (r - 1)
        rw [show r - 1 + 1 = r by omega] at h
        have h1 : (q : ℚ) + ((r - 1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) := by
          exact_mod_cast (by omega : q + (r - 1) = n - 1)
        have h2 : (q : ℚ) + ((r - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
          exact_mod_cast (by omega : q + (r - 1) + 1 = n)
        rw [h, h2, h1]
      have hnpos : (0 : ℚ) < (n : ℚ) := by positivity
      have hC_le : (n : ℚ) * CC q (r - 1) ≤ (midRes.1 : ℚ) / (S : ℚ) := by
        rw [le_div_iff₀ hSpos, mul_comm]; exact hCT_bound.1
      have hsub_cast : ((num - midRes.1 : ℕ) : ℚ) = ((n - 1 : ℕ) : ℚ) * (bl : ℚ) + (act : ℚ) - (midRes.1 : ℚ) := by
        have hnat : (num - midRes.1) + midRes.1 = (n - 1) * bl + act := by omega
        have hQ : ((num - midRes.1 : ℕ) : ℚ) + (midRes.1 : ℚ) = ((n - 1 : ℕ) : ℚ) * (bl : ℚ) + (act : ℚ) := by
          exact_mod_cast hnat
        linarith
      calc (bl' : ℚ) / (S : ℚ)
          ≤ (((num - midRes.1 : ℕ) : ℚ) / (n : ℚ)) / (S : ℚ) :=
            div_le_div_of_nonneg_right (div_nat_cast_le _ _) hSpos.le
        _ = (((n - 1 : ℕ) : ℚ) * ((bl : ℚ) / (S : ℚ)) + (act : ℚ) / (S : ℚ) - (midRes.1 : ℚ) / (S : ℚ)) / (n : ℚ) := by
            rw [hsub_cast]; field_simp [hnpos.ne', hSpos.ne']
        _ ≤ (((n - 1 : ℕ) : ℚ) * bb q (r - 1) + (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0) -
              (n : ℚ) * CC q (r - 1)) / (n : ℚ) := by
            refine div_le_div_of_nonneg_right ?_ hnpos.le
            have h1 := mul_le_mul_of_nonneg_left hbl (by positivity : (0 : ℚ) ≤ ((n - 1 : ℕ) : ℚ))
            linarith
        _ = (((n - 1 : ℕ) : ℚ) * bb q (r - 1) + (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0)) / (n : ℚ) -
              CC q (r - 1) := by field_simp [hnpos.ne']
        _ = bb q r := hbb_eq.symm
    have hbb_pos : 0 < bb q r := by
      have hpos : (0 : ℚ) < (bl' : ℚ) / (S : ℚ) := div_pos (by exact_mod_cast hbl'_pos) hSpos
      exact hpos.trans_le hbl'_le
    have hbb_le1 : bb q r ≤ 1 := by
      have hbb_eq := bb_succ q (r - 1)
      rw [show r - 1 + 1 = r by omega] at hbb_eq
      have hC_nn := CC_nonneg hsb.1 hb0 (r := r - 1) le_rfl
      have hact_le_b : (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0) ≤ bb q (r - 1) := by
        split_ifs with hcond
        · have hT_nn : 0 ≤ TT q (r - 1) := by
            unfold TT Tval
            refine sum_nonneg fun i _ => ?_
            have hw := (nonneg_aa_ww hsb.1 hb0 (r - 1) le_rfl).2
            have hU_nn : 0 ≤ Uval (row q) q (r - 1) i := by
              unfold Uval; exact div_nonneg (mul_nonneg (by positivity) (hw _)) (by positivity)
            have hc_nn : 0 ≤ (if 3 < r - 1 + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) := by
              split_ifs
              · have : (1 : ℚ) ≤ (2 : ℚ) ^ (i - 1) := one_le_pow₀ (by norm_num)
                have : ((2 : ℚ) ^ (i - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
                linarith
              · norm_num
            exact add_nonneg (mul_nonneg hc_nn hU_nn) (mul_nonneg (zz_nonneg q (r - 1) _) (le_max_right _ _))
          have h := aa_add_TT_le (q := q) (r := r - 1) (by omega) (by simpa [show r - 1 + 1 = r by omega] using hcond.2)
          rw [show r - 1 + 1 = r by omega] at h
          linarith
        · exact (hprev (r - 1) le_rfl).1.le
      have hpos_den : (0 : ℚ) < ((q : ℚ) + ((r - 1 : ℕ) : ℚ) + 1) := by positivity
      have hdiv_le : (((q : ℚ) + ((r - 1 : ℕ) : ℚ)) * bb q (r - 1) + (if 8 ≤ r ∧ 0 < aa q r then aa q r else 0)) /
          ((q : ℚ) + ((r - 1 : ℕ) : ℚ) + 1) ≤ bb q (r - 1) := by
        rw [div_le_iff₀ hpos_den]; linarith
      have hbr1 : bb q (r - 1) ≤ 1 := (hprev (r - 1) le_rfl).2
      linarith
    have hprev' : ∀ k ≤ r + 1 - 1, 0 < bb q k ∧ bb q k ≤ 1 := by
      intro k hk
      by_cases hle : k ≤ r - 1
      · exact hprev k hle
      · have hkeq : k = r := by omega
        subst hkeq; exact ⟨hbb_pos, hbb_le1⟩
    have hrec := ih (r + 1) bl' al' (by omega) hprev' (by simpa using hbl'_le) (by simpa using hal'_le)
      (by simpa [show q + (r + 1) - 2 = n - 1 by omega, show r + 1 - 2 = r - 1 by omega] using hrun_next)
    intro k hk
    exact hrec k (by omega)

lemma checkScalar_sound {q d : ℕ} (hq : 15 ≤ q) (h : checkScalar q d = true) :
    ∀ k ≤ d, 0 < bb q k := by
  have h1 := scalarRows_sound hq d 1 S 0 le_rfl
    (fun k hk => by
      have hk0 : k = 0 := by omega
      subst hk0; rw [bb_zero]; norm_num)
    (by rw [bb_zero, div_self (by unfold S; norm_num)])
    (by rw [aa_zero]; simp)
    (by simpa [checkScalar] using h)
  intro k hk
  exact (h1 k (by omega)).1

def checkAll : List (ℕ × ℕ) → (ℕ → ℕ → Bool) → Bool
  | [], _ => true
  | (q, d) :: rest, f => match f q d with | true => checkAll rest f | false => false

lemma checkAll_sound {L : List (ℕ × ℕ)} {f : ℕ → ℕ → Bool} (h : checkAll L f = true) :
    ∀ p ∈ L, f p.1 p.2 = true := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨q, d⟩
    simp only [checkAll] at h
    cases hf : f q d
    · rw [hf] at h; exact absurd h Bool.false_ne_true
    · rw [hf] at h
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact hf
      · exact ih h p hmem

def midPairs : List (ℕ × ℕ) :=
  [(24, 73), (25, 76), (26, 80), (27, 83), (28, 87), (29, 90), (30, 93), (31, 97), (32, 100), (33, 103), (34, 107), (35, 110), (36, 113), (37, 117), (38, 120), (39, 124), (40, 127), (41, 130), (42, 134), (43, 137), (44, 140), (45, 144), (46, 147), (47, 151), (48, 154), (49, 157), (50, 161), (51, 164), (52, 168), (53, 171), (54, 174), (55, 178), (56, 181), (57, 184), (58, 188), (59, 191), (60, 195), (61, 198), (62, 201), (63, 205), (64, 208), (65, 212), (66, 215), (67, 218), (68, 222), (69, 225), (70, 228), (71, 232), (72, 235), (73, 239), (74, 242), (75, 245), (76, 249), (77, 252), (78, 256), (79, 259), (80, 262), (81, 266), (82, 269), (83, 272), (84, 276), (85, 279), (86, 283), (87, 286), (88, 289), (89, 293), (90, 296), (91, 300), (92, 303), (93, 306), (94, 310), (95, 313), (96, 317), (97, 320), (98, 323), (99, 327), (100, 330), (101, 334), (102, 337), (103, 340)]

set_option maxRecDepth 20000 in
lemma mid_leaf_ok : checkAll midPairs checkLeafFail = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma mid_scalar_ok : checkAll midPairs checkScalar = true := by decide +kernel

lemma midPairs_complete : ∀ q, 24 ≤ q → q ≤ 103 → ∃ D, (q, D) ∈ midPairs := by
  intro q h1 h2
  have h : (List.range 80).all (fun k => midPairs.any (fun p => Nat.beq p.1 (k + 24))) = true := by
    decide +kernel
  have hmem : q - 24 ∈ List.range 80 := List.mem_range.mpr (by omega)
  have hany := List.all_eq_true.mp h (q - 24) hmem
  rcases List.any_eq_true.mp hany with ⟨⟨q', D⟩, hp, heq⟩
  have hqq : q' = q := by have := Nat.eq_of_beq_eq_true heq; omega
  subst hqq
  exact ⟨D, hp⟩

theorem case_24_103 {q d : ℕ} (hq1 : 24 ≤ q) (hq2 : q ≤ 103)
    (hleaf : SatisfiesLeafCount d (d + q - 1)) : AdmitsMonotoneEmbedding d (d + q) := by
  obtain ⟨D, hmem⟩ := midPairs_complete q hq1 hq2
  have hfail := checkLeafFail_sound (checkAll_sound mid_leaf_ok (q, D) hmem)
  have hdD : d ≤ D := d_le_of_leafFail (by omega) hleaf hfail
  have hpos := checkScalar_sound (by omega : 15 ≤ q) (checkAll_sound mid_scalar_ok (q, D) hmem)
  have hsb := sVal_bounds (by omega : 15 ≤ q)
  exact sufficiency_criterion (by omega) hsb.1 (fun k hk => hpos k (hk.trans hdD))



open Finset OMA.S_mo_168099

/-! ### Block 6A: Generalized J = 4, K ∈ {1, 2, 3} Recursion and Sufficiency Criterion -/

section GeneralTrees

variable {α : Type*} [DecidableEq α]

structure ValidTreeG (r : ℕ) (U : Finset α) (B : Finset (Finset α)) where
  f : List Bool → Finset α
  root_empty : f [] = ∅
  subset_U : ∀ l, l.length ≤ r → f l ⊆ U
  inj : ∀ l₁ l₂, l₁.length ≤ r → l₂.length ≤ r → f l₁ = f l₂ → l₁ = l₂
  mono : ∀ l b, l.length < r → f l ⊂ f (l ++ [b])
  avoid : ∀ l, l.length ≤ r → l ≠ [] → f l ∉ B
  rank_int : ∀ l, l.length < r → (f l).card = l.length ∨ (f l).card = l.length + 1
  rank_leaf : ∀ l, l.length = r → r ≤ (f l).card ∧ (f l).card ≤ r + 4

def shiftedAtG (f : List Bool → Finset α) (i : ℕ) : ℕ :=
  ((wordsOfLen i).filter (fun l => i < (f l).card)).card

def combineTreesG {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U)
    (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTreeG r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTreeG r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f))) :
    ValidTreeG (r + 1) U B where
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
      | cons b t => cases b <;> exact absurd heq.symm (Finset.insert_ne_empty _ _)
    | cons b₁ t₁ =>
      cases l₂ with
      | nil => cases b₁ <;> exact absurd heq (Finset.insert_ne_empty _ _)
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
    | nil => cases b <;> simp [T₁.root_empty, T₂.root_empty]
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
        · subst htn; intro hmem; exact hyB (mem_union_left _ (by simpa [T₂.root_empty] using hmem))
        · intro hmem
          have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht h)).1 rfl
          exact T₂.avoid t ht htn ((mem_sliceIn hy2).mpr (mem_union_left _ hmem))
  rank_int := by
    intro l hl
    cases l with
    | nil => left; simp
    | cons b t =>
      have ht : t.length < r := by simpa using hl
      cases b
      · have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t ht.le h)).1 rfl
        simp only [List.length_cons, card_insert_of_notMem hx1]
        rcases T₁.rank_int t ht with h | h <;> [left; right] <;> omega
      · have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht.le h)).1 rfl
        simp only [List.length_cons, card_insert_of_notMem hy2]
        rcases T₂.rank_int t ht with h | h <;> [left; right] <;> omega
  rank_leaf := by
    intro l hl
    cases l with
    | nil => simp at hl
    | cons b t =>
      have ht : t.length = r := by simpa using hl
      cases b
      · have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t ht.le h)).1 rfl
        simp only [card_insert_of_notMem hx1]
        have := T₁.rank_leaf t ht; omega
      · have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t ht.le h)).1 rfl
        simp only [card_insert_of_notMem hy2]
        have := T₂.rank_leaf t ht; omega

lemma shiftedAtG_combine_one {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U) (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTreeG r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTreeG r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f))) :
    shiftedAtG (combineTreesG hxU hyU hxB T₁ hyB T₂).f 1 = 0 := by
  unfold shiftedAtG
  rw [card_eq_zero, filter_eq_empty_iff]
  intro l hl
  have hlen := mem_wordsOfLen.mp hl
  cases l with
  | nil => simp at hlen
  | cons b t =>
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst ht
    cases b <;> simp [combineTreesG, T₁.root_empty, T₂.root_empty]

lemma shiftedAtG_combine_succ {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hyU : y ∈ U) (hxB : ({x} : Finset α) ∉ B)
    (T₁ : ValidTreeG r (U.erase x) (sliceIn x B))
    (hyB : ({y} : Finset α) ∉ B ∪ liftedLabels r x T₁.f)
    (T₂ : ValidTreeG r (U.erase y) (sliceIn y (B ∪ liftedLabels r x T₁.f)))
    {j : ℕ} (hj : j ≤ r) :
    shiftedAtG (combineTreesG hxU hyU hxB T₁ hyB T₂).f (j + 1) =
      shiftedAtG T₁.f j + shiftedAtG T₂.f j := by
  unfold shiftedAtG
  rw [wordsOfLen, filter_union, card_union_of_disjoint]
  · congr 1
    · rw [filter_image, card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      refine congrArg Finset.card (filter_congr fun t ht => ?_)
      have htl : t.length ≤ r := (mem_wordsOfLen.mp ht).le.trans hj
      have hx1 : x ∉ T₁.f t := fun h => (mem_erase.mp (T₁.subset_U t htl h)).1 rfl
      simp [combineTreesG, card_insert_of_notMem hx1]
    · rw [filter_image, card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)]
      refine congrArg Finset.card (filter_congr fun t ht => ?_)
      have htl : t.length ≤ r := (mem_wordsOfLen.mp ht).le.trans hj
      have hy2 : y ∉ T₂.f t := fun h => (mem_erase.mp (T₂.subset_U t htl h)).1 rfl
      simp [combineTreesG, card_insert_of_notMem hy2]
  · rw [disjoint_left]
    intro l h1 h2
    rcases mem_image.mp (mem_filter.mp h1).1 with ⟨t1, _, rfl⟩
    rcases mem_image.mp (mem_filter.mp h2).1 with ⟨t2, _, h⟩
    simp at h

def adjoinNonrootG {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {x : α} (hxU : x ∈ U)
    (T : ValidTreeG r (U.erase x) (sliceIn x B))
    (hcard_int : ∀ l, l.length < r → (T.f l).card = l.length)
    (hcard_leaf : ∀ l, l.length = r → r ≤ (T.f l).card ∧ (T.f l).card ≤ r + 3) :
    ValidTreeG r U B where
  f := fun l => if l = [] then ∅ else insert x (T.f l)
  root_empty := by simp
  subset_U := by
    intro l hl; split_ifs
    · exact empty_subset U
    · exact insert_subset hxU ((T.subset_U l hl).trans (erase_subset x U))
  inj := by
    intro l₁ l₂ h₁ h₂ heq
    have hx : ∀ l, l.length ≤ r → x ∉ T.f l := fun l hl h => (mem_erase.mp (T.subset_U l hl h)).1 rfl
    by_cases hn1 : l₁ = [] <;> by_cases hn2 : l₂ = []
    · rw [hn1, hn2]
    · simp only [if_pos hn1, if_neg hn2] at heq; exact absurd heq.symm (Finset.insert_ne_empty _ _)
    · simp only [if_neg hn1, if_pos hn2] at heq; exact absurd heq (Finset.insert_ne_empty _ _)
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
    intro l hl hne; simp only [if_neg hne]
    intro hmem
    have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl h)).1 rfl
    exact T.avoid l hl hne ((mem_sliceIn hx1).mpr hmem)
  rank_int := by
    intro l hl
    by_cases hn : l = []
    · subst hn; left; simp
    · simp only [if_neg hn]
      have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl.le h)).1 rfl
      right; rw [card_insert_of_notMem hx1, hcard_int l hl]
  rank_leaf := by
    intro l hl
    by_cases hn : l = []
    · subst hn; simp at hl; subst hl; simp
    · simp only [if_neg hn]
      have hx1 : x ∉ T.f l := fun h => (mem_erase.mp (T.subset_U l hl.le h)).1 rfl
      rw [card_insert_of_notMem hx1]
      have := hcard_leaf l hl; omega

/-! ### Generalized Terminal Weights Hypothesis and Auxiliary Tree (Section 3) -/

structure ValidLam (q d : ℕ) (lam : ℕ → ℚ) : Prop where
  zero_out : ∀ j, j = 0 ∨ 5 ≤ j → lam j = 0
  nonneg : ∀ j, 0 ≤ lam j
  sum_pos : 0 < ∑ j ∈ Finset.Icc 1 4, lam j
  sum_le_one : ∑ j ∈ Finset.Icc 1 4, lam j ≤ 1
  ratio : ∀ j ∈ Finset.Icc 1 3,
    lam (j + 1) * ((d + j : ℕ) : ℚ) ^ 2 ≤ lam j * ((q - j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ)

def lamSum (lam : ℕ → ℚ) : ℚ := ∑ j ∈ Finset.Icc 1 4, lam j

def wAux (q : ℕ) (lam : ℕ → ℚ) (t i : ℕ) : ℚ :=
  if i < t then sVal q (t - i)
  else if i ≤ t + 3 then lam (i + 1 - t) / lamSum lam
  else 0

lemma lam_step_cost_le {q d : ℕ} {lam : ℕ → ℚ} (hq : 4 ≤ q) (hd : 3 ≤ d) (hlam : ValidLam q d lam)
    {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    ∀ j ∈ Finset.Icc 1 4,
      (lam j / lamSum lam) / (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) ≤
        1 / (((q - 1 + t).choose t : ℕ) : ℚ) := by
  have hLpos : 0 < lamSum lam := hlam.sum_pos
  have hstep : ∀ j ∈ Finset.Icc 1 3,
      lam (j + 1) / (((q - 1 + t).choose (t + j) : ℕ) : ℚ) ≤
        lam j / (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) := by
    intro j hj
    simp only [mem_Icc] at hj
    have hp1 : (0 : ℚ) < (((q - 1 + t).choose (t + j) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t + j ≤ q - 1 + t)
    have hp2 : (0 : ℚ) < (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : t + j - 1 ≤ q - 1 + t)
    rw [div_le_div_iff₀ hp1 hp2]
    have hid : ((t + j : ℕ) : ℚ) * (((q - 1 + t).choose (t + j) : ℕ) : ℚ) =
        ((q - j : ℕ) : ℚ) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) := by
      have h := choose_succ_mul (q - 1 + t) (t + j - 1)
      rw [show t + j - 1 + 1 = t + j by omega, show q - 1 + t - (t + j - 1) = q - j by omega] at h
      exact_mod_cast h
    have hrat := hlam.ratio j (mem_Icc.mpr hj)
    have hle_nat : (t + j) * (d + j - 1) ≤ (d + j) ^ 2 := by
      have h1 : t + j ≤ d + j := by omega
      have h2 : d + j - 1 ≤ d + j := by omega
      calc (t + j) * (d + j - 1) ≤ (d + j) * (d + j) := Nat.mul_le_mul h1 h2
        _ = (d + j) ^ 2 := by ring
    have hleQ : ((t + j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ) ≤ ((d + j : ℕ) : ℚ) ^ 2 := by exact_mod_cast hle_nat
    have hlam_nn : 0 ≤ lam (j + 1) := hlam.nonneg (j + 1)
    have h1 : lam (j + 1) * ((t + j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ) ≤
        lam j * ((q - j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ) := by
      calc lam (j + 1) * ((t + j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ)
          = lam (j + 1) * (((t + j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ)) := by ring
        _ ≤ lam (j + 1) * ((d + j : ℕ) : ℚ) ^ 2 := mul_le_mul_of_nonneg_left hleQ hlam_nn
        _ ≤ lam j * ((q - j : ℕ) : ℚ) * ((d + j - 1 : ℕ) : ℚ) := hrat
    have hdj_pos : (0 : ℚ) < ((d + j - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d + j - 1)
    have h2 : lam (j + 1) * ((t + j : ℕ) : ℚ) ≤ lam j * ((q - j : ℕ) : ℚ) :=
      le_of_mul_le_mul_right h1 hdj_pos
    have htpos : (0 : ℚ) < ((t + j : ℕ) : ℚ) := by positivity
    have h3 : ((t + j : ℕ) : ℚ) * (lam (j + 1) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ)) ≤
        ((t + j : ℕ) : ℚ) * (lam j * (((q - 1 + t).choose (t + j) : ℕ) : ℚ)) := by
      calc ((t + j : ℕ) : ℚ) * (lam (j + 1) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ))
          = (lam (j + 1) * ((t + j : ℕ) : ℚ)) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) := by ring
        _ ≤ (lam j * ((q - j : ℕ) : ℚ)) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right h2 hp2.le
        _ = lam j * (((q - j : ℕ) : ℚ) * (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ)) := by ring
        _ = lam j * (((t + j : ℕ) : ℚ) * (((q - 1 + t).choose (t + j) : ℕ) : ℚ)) := by rw [← hid]
        _ = ((t + j : ℕ) : ℚ) * (lam j * (((q - 1 + t).choose (t + j) : ℕ) : ℚ)) := by ring
    exact le_of_mul_le_mul_left h3 htpos
  have h1_le : lam 1 / lamSum lam ≤ 1 := by
    rw [div_le_one hLpos]
    unfold lamSum
    exact single_le_sum (f := lam) (fun j _ => hlam.nonneg j) (by decide : 1 ∈ Finset.Icc 1 4)
  intro j hj
  simp only [mem_Icc] at hj
  have hdec : lam j / (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ) ≤
      lam 1 / (((q - 1 + t).choose t : ℕ) : ℚ) := by
    have h1 := hj.1; have h2 := hj.2
    interval_cases j
    · simp
    · exact hstep 1 (by decide)
    · exact (hstep 2 (by decide)).trans (hstep 1 (by decide))
    · exact (hstep 3 (by decide)).trans ((hstep 2 (by decide)).trans (hstep 1 (by decide)))
  calc (lam j / lamSum lam) / (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ)
      = (lam j / (((q - 1 + t).choose (t + j - 1) : ℕ) : ℚ)) / lamSum lam := by ring
    _ ≤ (lam 1 / (((q - 1 + t).choose t : ℕ) : ℚ)) / lamSum lam :=
        div_le_div_of_nonneg_right hdec hLpos.le
    _ = (lam 1 / lamSum lam) / (((q - 1 + t).choose t : ℕ) : ℚ) := by ring
    _ ≤ 1 / (((q - 1 + t).choose t : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right h1_le (by positivity)

lemma auxTreeG_exists {q d : ℕ} {lam : ℕ → ℚ} (hq : 4 ≤ q) (hd : 3 ≤ d)
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam) :
    ∀ t, 1 ≤ t → t ≤ 3 →
      ∀ {U : Finset α} {B : Finset (Finset α)},
        U.card = q - 1 + t →
        (∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p U B i) < sVal q t →
        ∃ T : ValidTreeG t U B,
          (∀ l, l.length < t → (T.f l).card = l.length) ∧
          (∀ l, l.length = t → t ≤ (T.f l).card ∧ (T.f l).card ≤ t + 3) := by
  have hLpos : 0 < lamSum lam := hlam.sum_pos
  have hw_nn : ∀ t i, t ≤ 3 → 0 ≤ wAux q lam t i := by
    intro t i ht; unfold wAux
    split_ifs with h1 h2
    · exact (hs (t - i) (by omega)).le
    · exact div_nonneg (hlam.nonneg _) hLpos.le
    · exact le_rfl
  intro t ht1
  induction t, ht1 using Nat.le_induction with
  | base =>
    intro _ U B hU hcost
    have hUq : U.card = q := by omega
    have hsum1 : ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) = 1 := by
      rw [← sum_div]; exact div_self hLpos.ne'
    have hrew : ∑ i ∈ Finset.Icc 1 (1 + 3), wAux q lam 1 i * p U B i =
        ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * p U B j := by
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_Icc] at hj
      unfold wAux
      rw [if_neg (by omega), if_pos (by omega), show j + 1 - 1 = j by omega]
    rw [hrew, sVal_one] at hcost
    let freeAt (j : ℕ) : Finset (Finset α) := U.powersetCard j \ B
    have hfree_eq : ∀ j ∈ Finset.Icc 1 4,
        1 - p U B j = ((freeAt j).card : ℚ) / ((q.choose j : ℕ) : ℚ) := by
      intro j hj
      unfold p cnt freeAt
      rw [hUq]
      have hpos : (0 : ℚ) < ((q.choose j : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_pos (by simp only [mem_Icc] at hj; omega)
      have hcard_p : (U.powersetCard j).card = q.choose j := by rw [card_powersetCard, hUq]
      have hadd : (B ∩ U.powersetCard j).card + (U.powersetCard j \ B).card = q.choose j := by
        rw [← hcard_p, inter_comm]
        exact card_inter_add_card_sdiff (U.powersetCard j) B
      have haddQ : ((B ∩ U.powersetCard j).card : ℚ) + ((U.powersetCard j \ B).card : ℚ) =
          ((q.choose j : ℕ) : ℚ) := by exact_mod_cast hadd
      field_simp [hpos.ne']; linarith
    have hfree_sum : 1 / (q : ℚ) < ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * (1 - p U B j) := by
      have h1 : ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * (1 - p U B j) =
          1 - ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * p U B j := by
        have : ∀ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * (1 - p U B j) =
            (lam j / lamSum lam) - (lam j / lamSum lam) * p U B j := fun j _ => by ring
        rw [sum_congr rfl this, sum_sub_distrib, hsum1]
      linarith
    have hcard_gt : 1 < ∑ j ∈ Finset.Icc 1 4, (freeAt j).card := by
      have hle : ∑ j ∈ Finset.Icc 1 4, (lam j / lamSum lam) * (1 - p U B j) ≤
          (1 / (q : ℚ)) * ((∑ j ∈ Finset.Icc 1 4, (freeAt j).card : ℕ) : ℚ) := by
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun j hj => ?_
        rw [hfree_eq j hj]
        have hcost_j := lam_step_cost_le hq hd hlam le_rfl (by omega) j hj
        simp only [show q - 1 + 1 = q by omega, show 1 + j - 1 = j by omega, Nat.choose_one_right] at hcost_j
        calc (lam j / lamSum lam) * (((freeAt j).card : ℚ) / ((q.choose j : ℕ) : ℚ))
            = ((lam j / lamSum lam) / ((q.choose j : ℕ) : ℚ)) * ((freeAt j).card : ℚ) := by ring
          _ ≤ (1 / (q : ℚ)) * ((freeAt j).card : ℚ) := mul_le_mul_of_nonneg_right hcost_j (Nat.cast_nonneg _)
      have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
      have hltQ : (1 : ℚ) < ((∑ j ∈ Finset.Icc 1 4, (freeAt j).card : ℕ) : ℚ) := by
        have h1 : 1 / (q : ℚ) < (1 / (q : ℚ)) * ((∑ j ∈ Finset.Icc 1 4, (freeAt j).card : ℕ) : ℚ) :=
          hfree_sum.trans_le hle
        nlinarith [show (0 : ℚ) < 1 / (q : ℚ) by positivity]
      exact_mod_cast hltQ
    let F := (Finset.Icc 1 4).biUnion freeAt
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 4 : Set ℕ) freeAt := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro A h1 h2
      have c1 := (mem_powersetCard.mp (mem_sdiff.mp h1).1).2
      have c2 := (mem_powersetCard.mp (mem_sdiff.mp h2).1).2
      exact hne (c1.symm.trans c2)
    have hFcard : 1 < F.card := by rwa [card_biUnion hdisj]
    obtain ⟨A₁, hA₁, A₂, hA₂, hne⟩ := Finset.one_lt_card.mp hFcard
    have hprop : ∀ A ∈ F, A ⊆ U ∧ 1 ≤ A.card ∧ A.card ≤ 4 ∧ A ∉ B := by
      intro A hA
      rcases mem_biUnion.mp hA with ⟨j, hj, hAj⟩
      simp only [mem_Icc] at hj
      rcases mem_sdiff.mp hAj with ⟨hp, hnB⟩
      rcases mem_powersetCard.mp hp with ⟨hsub, hc⟩
      exact ⟨hsub, by omega, by omega, hnB⟩
    have h1 := hprop A₁ hA₁
    have h2 := hprop A₂ hA₂
    refine ⟨{
      f := fun l => match l with
        | [] => ∅
        | [false] => A₁
        | [true] => A₂
        | _ => ∅
      root_empty := rfl
      subset_U := by
        intro l hl
        cases l with
        | nil => exact empty_subset U
        | cons b t =>
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst ht; cases b <;> [exact h1.1; exact h2.1]
      inj := by
        intro l₁ l₂ hl₁ hl₂ heq
        have hcase : ∀ l : List Bool, l.length ≤ 1 → l = [] ∨ l = [false] ∨ l = [true] := by
          intro l hl
          cases l with
          | nil => exact .inl rfl
          | cons b t =>
            have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
            subst ht; cases b <;> [exact .inr (.inl rfl); exact .inr (.inr rfl)]
        have hA1ne : A₁ ≠ ∅ := fun h => by rw [h, card_empty] at h1; omega
        have hA2ne : A₂ ≠ ∅ := fun h => by rw [h, card_empty] at h2; omega
        rcases hcase l₁ hl₁ with rfl | rfl | rfl <;> rcases hcase l₂ hl₂ with rfl | rfl | rfl
        · rfl
        · exact absurd heq.symm hA1ne
        · exact absurd heq.symm hA2ne
        · exact absurd heq hA1ne
        · rfl
        · exact absurd heq hne
        · exact absurd heq hA2ne
        · exact absurd heq.symm hne
        · rfl
      mono := by
        intro l b hl
        have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl0
        cases b
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, fun h => by dsimp only [List.nil_append] at h; rw [← h, card_empty] at h1; omega⟩
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, fun h => by dsimp only [List.nil_append] at h; rw [← h, card_empty] at h2; omega⟩
      avoid := by
        intro l hl hne0
        cases l with
        | nil => exact absurd rfl hne0
        | cons b t =>
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst ht; cases b <;> [exact h1.2.2.2; exact h2.2.2.2]
      rank_int := by
        intro l hl
        have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hl0; left; simp
      rank_leaf := by
        intro l hl
        cases l with
        | nil => simp at hl
        | cons b t =>
          have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
          subst ht; cases b <;> dsimp only <;> [exact ⟨h1.2.1, by omega⟩; exact ⟨h2.2.1, by omega⟩]
    }, ?_, ?_⟩
    · intro l hl; have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst hl0; simp
    · intro l hl
      cases l with
      | nil => simp at hl
      | cons b t =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        subst ht; cases b <;> [exact ⟨h1.2.1, h1.2.2.1⟩; exact ⟨h2.2.1, h2.2.2.1⟩]
  | succ t ht1 ih =>
    intro ht3 U B hU hcost
    have hUcard : U.card = q + t := by omega
    have hUpos : 0 < U.card := by omega
    have hst_pos : 0 < sVal q t := hs t (by omega)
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
        ∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p (U.erase x) (sliceIn x B') i
    have havg : ∀ B' : Finset (Finset α),
        (∑ x ∈ U, score B' x) / (U.card : ℚ) =
          ∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U B' i := by
      intro B'
      have hrew : ∀ x ∈ U, score B' x =
          ∑ j ∈ Finset.range (t + 4),
            (if j = 0 then sVal q t else wAux q lam t j) * p (U.erase x) (sliceIn x B') j := by
        intro x _
        dsimp only [score]
        rw [Finset.sum_range_succ']
        simp only [if_true, p_zero_sliceIn, add_comm]
        congr 1
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
        · intro j hj; simp only [mem_range] at hj
          exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
        · intro i hi; simp only [mem_Icc] at hi
          rw [show i - 1 + 1 = i by omega, if_neg (by omega)]
      rw [sum_congr rfl hrew, sum_comm, sum_div]
      have hterm : ∀ j ∈ Finset.range (t + 4),
          (∑ x ∈ U, (if j = 0 then sVal q t else wAux q lam t j) * p (U.erase x) (sliceIn x B') j) / (U.card : ℚ) =
            (if j = 0 then sVal q t else wAux q lam t j) * p U B' (j + 1) := by
        intro j hj
        rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U B' j (by simp only [mem_range] at hj; omega)]
      rw [sum_congr rfl hterm]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi; simp only [mem_Icc] at hi
        exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
      · intro j hj
        simp only [mem_range] at hj
        congr 1
        unfold wAux
        by_cases hj0 : j = 0
        · subst hj0; rw [if_pos rfl, if_pos (by omega)]; simp
        · rw [if_neg hj0]
          by_cases hjt : j < t
          · rw [if_pos hjt, if_pos (by omega), show t + 1 - (j + 1) = t - j by omega]
          · rw [if_neg hjt, if_pos (by omega : j ≤ t + 3), if_neg (by omega : ¬ j + 1 < t + 1), if_pos (by omega : j + 1 ≤ t + 1 + 3),
                show j + 1 + 1 - (t + 1) = j + 1 - t by omega]
    have pick_x : ∀ B' : Finset (Finset α),
        (∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U B' i) < sVal q t →
        ∃ x ∈ U, score B' x < sVal q t := by
      intro B' hlt
      rw [← havg B', div_lt_iff₀ (by exact_mod_cast hUpos : (0 : ℚ) < U.card)] at hlt
      by_contra! hall
      have hge : (U.card : ℚ) * sVal q t ≤ ∑ x ∈ U, score B' x := by
        calc (U.card : ℚ) * sVal q t = ∑ _x ∈ U, sVal q t := by simp
          _ ≤ ∑ x ∈ U, score B' x := sum_le_sum fun x hx => hall x hx
      linarith
    obtain ⟨x, hxU, hxscore⟩ := pick_x B (hcost.trans_le h_s_le)
    have hscore_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p (U.erase x) (sliceIn x B) i :=
      sum_nonneg fun i _ => mul_nonneg (hw_nn t i (by omega)) (p_nonneg _ _ _)
    have hxB : ({x} : Finset α) ∉ B := by
      intro hmem; simp only [score, if_pos hmem, mul_one] at hxscore; linarith
    have hx_sub : (∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p (U.erase x) (sliceIn x B) i) < sVal q t := by
      simp only [score, if_neg hxB, mul_zero, zero_add] at hxscore; exact hxscore
    obtain ⟨T₁, hT₁_int, hT₁_leaf⟩ := ih (by omega) (by rw [card_erase_of_mem hxU]; omega) hx_sub
    let L₁ := liftedLabels t x T₁.f
    let B' := B ∪ L₁
    have hx1 : ∀ l, l.length ≤ t → x ∉ T₁.f l := fun l hl h => (mem_erase.mp (T₁.subset_U l hl h)).1 rfl
    have hcntL_int : ∀ i ∈ Finset.Icc 1 t, cnt U L₁ i ≤ 2 ^ (i - 1) := by
      intro i hi; simp only [mem_Icc] at hi
      have hsub : L₁ ∩ U.powersetCard i ⊆ (wordsOfLen (i - 1)).image (fun l => insert x (T₁.f l)) := by
        intro A hA
        rcases mem_inter.mp hA with ⟨hAL, hAp⟩
        rcases mem_image.mp hAL with ⟨l, hl, rfl⟩
        have hlen := mem_allWords.mp hl
        have hcard : (insert x (T₁.f l)).card = i := (mem_powersetCard.mp hAp).2
        rw [card_insert_of_notMem (hx1 l hlen)] at hcard
        by_cases hlt : l.length < t
        · rw [hT₁_int l hlt] at hcard
          exact mem_image.mpr ⟨l, mem_wordsOfLen.mpr (by omega), rfl⟩
        · have heq : l.length = t := by omega
          have := hT₁_leaf l heq; omega
      calc cnt U L₁ i ≤ ((wordsOfLen (i - 1)).image (fun l => insert x (T₁.f l))).card := card_le_card hsub
        _ ≤ (wordsOfLen (i - 1)).card := card_image_le
        _ = 2 ^ (i - 1) := card_wordsOfLen (i - 1)
    have hcntL_leaf : ∑ i ∈ Finset.Icc (t + 1) (t + 4), cnt U L₁ i ≤ 2 ^ t := by
      have hdisj : Set.PairwiseDisjoint (Finset.Icc (t + 1) (t + 4) : Set ℕ) (fun i => L₁ ∩ U.powersetCard i) := by
        intro i₁ _ i₂ _ hne
        rw [Function.onFun, disjoint_left]
        intro A h1 h2
        have c1 := (mem_powersetCard.mp (mem_inter.mp h1).2).2
        have c2 := (mem_powersetCard.mp (mem_inter.mp h2).2).2
        exact hne (c1.symm.trans c2)
      have hsub : (Finset.Icc (t + 1) (t + 4)).biUnion (fun i => L₁ ∩ U.powersetCard i) ⊆
          (wordsOfLen t).image (fun l => insert x (T₁.f l)) := by
        intro A hA
        rcases mem_biUnion.mp hA with ⟨i, hi, hAi⟩
        simp only [mem_Icc] at hi
        rcases mem_inter.mp hAi with ⟨hAL, hAp⟩
        rcases mem_image.mp hAL with ⟨l, hl, rfl⟩
        have hlen := mem_allWords.mp hl
        have hcard : (insert x (T₁.f l)).card = i := (mem_powersetCard.mp hAp).2
        rw [card_insert_of_notMem (hx1 l hlen)] at hcard
        by_cases hlt : l.length < t
        · rw [hT₁_int l hlt] at hcard; omega
        · exact mem_image.mpr ⟨l, mem_wordsOfLen.mpr (by omega), rfl⟩
      calc ∑ i ∈ Finset.Icc (t + 1) (t + 4), cnt U L₁ i
          = ((Finset.Icc (t + 1) (t + 4)).biUnion (fun i => L₁ ∩ U.powersetCard i)).card :=
            (card_biUnion hdisj).symm
        _ ≤ ((wordsOfLen t).image (fun l => insert x (T₁.f l))).card := card_le_card hsub
        _ ≤ (wordsOfLen t).card := card_image_le
        _ = 2 ^ t := card_wordsOfLen t
    have hL_cost : ∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U L₁ i ≤
        ∑ i ∈ Finset.Icc 1 (t + 1),
          ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by
      have hsplit : Finset.Icc 1 (t + 1 + 3) = Finset.Icc 1 t ∪ Finset.Icc (t + 1) (t + 4) := by
        ext i; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 t) (Finset.Icc (t + 1) (t + 4)) := by
        rw [disjoint_left]; intro i h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hsplit2 : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_union hdisj, hsplit2, sum_insert (by simp only [mem_Icc]; omega)]
      rw [add_comm (((2 : ℚ) ^ (t + 1 - 1) * sVal q (t + 1 - (t + 1))) / (((q + t).choose (t + 1) : ℕ) : ℚ))]
      refine add_le_add ?_ ?_
      · refine sum_le_sum fun i hi => ?_
        simp only [mem_Icc] at hi
        have hw : wAux q lam (t + 1) i = sVal q (t + 1 - i) := by unfold wAux; rw [if_pos (by omega)]
        rw [hw]
        unfold p; rw [hUcard]
        have hs_nn := (hs (t + 1 - i) (by omega)).le
        calc sVal q (t + 1 - i) * ((cnt U L₁ i : ℚ) / (((q + t).choose i : ℕ) : ℚ))
            ≤ sVal q (t + 1 - i) * (((2 : ℚ) ^ (i - 1)) / (((q + t).choose i : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by exact_mod_cast hcntL_int i (mem_Icc.mpr hi)) (by positivity)) hs_nn
          _ = ((2 : ℚ) ^ (i - 1) * sVal q (t + 1 - i)) / (((q + t).choose i : ℕ) : ℚ) := by ring
      · calc ∑ i ∈ Finset.Icc (t + 1) (t + 4), wAux q lam (t + 1) i * p U L₁ i
            ≤ ∑ i ∈ Finset.Icc (t + 1) (t + 4),
                ((cnt U L₁ i : ℚ) / (((q + t).choose (t + 1) : ℕ) : ℚ)) := by
              refine sum_le_sum fun i hi => ?_
              simp only [mem_Icc] at hi
              have hw : wAux q lam (t + 1) i = lam (i - t) / lamSum lam := by
                unfold wAux
                rw [if_neg (by omega), if_pos (by omega), show i + 1 - (t + 1) = i - t by omega]
              rw [hw]
              unfold p; rw [hUcard]
              have hcl := lam_step_cost_le hq hd hlam (by omega : 1 ≤ t + 1) ht3 (i - t) (by simp only [mem_Icc]; omega)
              rw [show q - 1 + (t + 1) = q + t by omega, show t + 1 + (i - t) - 1 = i by omega] at hcl
              calc (lam (i - t) / lamSum lam) * ((cnt U L₁ i : ℚ) / (((q + t).choose i : ℕ) : ℚ))
                  = ((lam (i - t) / lamSum lam) / (((q + t).choose i : ℕ) : ℚ)) * (cnt U L₁ i : ℚ) := by ring
                _ ≤ (1 / (((q + t).choose (t + 1) : ℕ) : ℚ)) * (cnt U L₁ i : ℚ) :=
                    mul_le_mul_of_nonneg_right hcl (by positivity)
                _ = (cnt U L₁ i : ℚ) / (((q + t).choose (t + 1) : ℕ) : ℚ) := by ring
          _ = ((∑ i ∈ Finset.Icc (t + 1) (t + 4), cnt U L₁ i : ℕ) : ℚ) / (((q + t).choose (t + 1) : ℕ) : ℚ) := by
              rw [← sum_div, Nat.cast_sum]
          _ ≤ ((2 : ℚ) ^ t) / (((q + t).choose (t + 1) : ℕ) : ℚ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hcntL_leaf) (by positivity)
          _ = ((2 : ℚ) ^ (t + 1 - 1) * sVal q (t + 1 - (t + 1))) / (((q + t).choose (t + 1) : ℕ) : ℚ) := by
              simp [sVal_zero]
    have hcost' : (∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U B' i) < sVal q t := by
      have hdiff : ∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U B' i ≤
          (∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U B i) +
          ∑ i ∈ Finset.Icc 1 (t + 1 + 3), wAux q lam (t + 1) i * p U L₁ i := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have := mul_le_mul_of_nonneg_left (p_union_le U B L₁ i) (hw_nn (t + 1) i ht3)
        linarith
      rw [sVal_succ] at hcost
      linarith
    obtain ⟨y, hyU, hyscore⟩ := pick_x B' hcost'
    have hyscore_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p (U.erase y) (sliceIn y B') i :=
      sum_nonneg fun i _ => mul_nonneg (hw_nn t i (by omega)) (p_nonneg _ _ _)
    have hyB' : ({y} : Finset α) ∉ B' := by
      intro hmem; simp only [score, if_pos hmem, mul_one] at hyscore; linarith
    have hy_sub : (∑ i ∈ Finset.Icc 1 (t + 3), wAux q lam t i * p (U.erase y) (sliceIn y B') i) < sVal q t := by
      simp only [score, if_neg hyB', mul_zero, zero_add] at hyscore; exact hyscore
    obtain ⟨T₂, hT₂_int, hT₂_leaf⟩ := ih (by omega) (by rw [card_erase_of_mem hyU]; omega) hy_sub
    refine ⟨combineTreesG hxU hyU hxB T₁ hyB' T₂, ?_, ?_⟩
    · intro l hl
      cases l with
      | nil => simp [combineTreesG]
      | cons b s =>
        have hs' : s.length < t := by simpa using hl
        cases b
        · simp [combineTreesG, card_insert_of_notMem (hx1 s hs'.le), hT₁_int s hs']
        · have hy2 : y ∉ T₂.f s := fun h => (mem_erase.mp (T₂.subset_U s hs'.le h)).1 rfl
          simp [combineTreesG, card_insert_of_notMem hy2, hT₂_int s hs']
    · intro l hl
      cases l with
      | nil => simp at hl
      | cons b s =>
        have hs' : s.length = t := by simpa using hl
        cases b
        · simp only [combineTreesG, card_insert_of_notMem (hx1 s hs'.le)]
          have := hT₁_leaf s hs'; omega
        · have hy2 : y ∉ T₂.f s := fun h => (mem_erase.mp (T₂.subset_U s hs'.le h)).1 rfl
          simp only [combineTreesG, card_insert_of_notMem hy2]
          have := hT₂_leaf s hs'; omega

end GeneralTrees

/-! ### Generalized Recursion (Sections 2-5, J = 4, K ∈ {1, 2, 3}) -/

def uVal : ℕ → ℚ
  | 1 => 1
  | 2 => 4
  | 3 => 8
  | _ => 0

structure RowG where
  b : ℚ
  a : ℕ → ℚ
  w : ℕ → ℚ
  f : ℕ → ℚ

def UvalG (H : ℕ → RowG) (q r i : ℕ) : ℚ :=
  (2 : ℚ) ^ (i - 1) * (H r).w (i - 1) / (((q + r).choose (i - 1) : ℕ) : ℚ)

def VvalG (H : ℕ → RowG) (q r i : ℕ) : ℚ :=
  (2 : ℚ) ^ (i - 1) * (H r).w i / (((q + r).choose i : ℕ) : ℚ)

def CvalG (H : ℕ → RowG) (q r : ℕ) : ℚ :=
  ((q + r + 1 : ℚ)⁻¹) * ∑ i ∈ Finset.Icc 2 (r + 1),
    (((i - 1 : ℕ) : ℚ) * UvalG H q r i +
      (H r).f (r + 2 - i) * max ((i : ℚ) * VvalG H q r i - ((i - 1 : ℕ) : ℚ) * UvalG H q r i) 0)

def HbaseVal (H : ℕ → RowG) (r ℓ : ℕ) : ℚ :=
  if 1 ≤ ℓ ∧ ℓ ≤ 3 then ∑ v ∈ Finset.range r, (2 : ℚ) ^ v * (H v).f ℓ else 0

def HsumValG (H : ℕ → RowG) (r K ℓ : ℕ) : ℚ :=
  if 1 ≤ ℓ ∧ ℓ ≤ 3 then (if ℓ ≤ K then uVal K else 0) + HbaseVal H r ℓ else 0

def zValG (H : ℕ → RowG) (r K ℓ : ℕ) : ℚ :=
  ((2 : ℚ) ^ r)⁻¹ * HsumValG H r K ℓ

def TvalG (H : ℕ → RowG) (q r K : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 2 (r + 1),
    ((if K < r + 2 - i then 1 - ((2 : ℚ) ^ (i - 1))⁻¹ else 1) * UvalG H q r i +
      zValG H r K (r + 2 - i) * max (VvalG H q r i - UvalG H q r i) 0)

def aNextG (H : ℕ → RowG) (q : ℕ) (lam : ℕ → ℚ) (r K : ℕ) : ℚ :=
  if K = 1 then
    if r + 1 = 1 then lamSum lam
    else max 0 (min ((H r).a 1) ((H r).b - TvalG H q r 1))
  else if K = 2 then
    if r + 1 < 2 then 0
    else if r + 1 = 2 then sVal q 2 * min (lamSum lam) ((H 1).w 1 / sVal q 1)
    else max 0 (min ((H r).a 2) ((H r).b - TvalG H q r 2))
  else if K = 3 then
    if r + 1 < 3 then 0
    else if r + 1 = 3 then sVal q 3 * min (lamSum lam) (min ((H 2).w 1 / sVal q 2) ((H 2).w 2 / sVal q 1))
    else max 0 (min ((H r).a 3) ((H r).b - TvalG H q r 3))
  else 0

def histG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) : ℕ → ℕ → RowG
  | 0 => fun _ => { b := 1, a := fun _ => 0, w := fun i => if i = 0 then 1 else lam i, f := fun _ => 0 }
  | r + 1 =>
    let H := histG q lam pol r
    let an : ℕ → ℚ := fun K => aNextG H q lam r K
    let kReq := pol (r + 1)
    let kAct := if 1 ≤ kReq ∧ kReq ≤ 3 ∧ 4 ≤ r + 1 ∧ 0 < an kReq then kReq else 0
    let act : ℚ := if kAct = 0 then 0 else an kAct
    let bn : ℚ := ((q + r : ℚ) * (H r).b + act) / (q + r + 1 : ℚ) - CvalG H q r
    let wn : ℕ → ℚ := fun i =>
      if i = 0 then bn
      else if i < r + 1 then
        (H r).w (i - 1) +
          (if kAct = 0 then 0 else (H (r + 1 - i)).a kAct / ((q + (r + 1 - i) : ℕ) : ℚ))
      else (H r).w (i - 1)
    let fn : ℕ → ℚ := fun ℓ =>
      if 1 ≤ ℓ ∧ ℓ ≤ 3 ∧ kAct ≠ 0 then
        max ((H r).f ℓ) (((2 : ℚ) ^ (r + 1))⁻¹ *
          ((if ℓ ≤ kAct then uVal kAct else 0) + ∑ v ∈ Finset.range (r + 1), (2 : ℚ) ^ v * (H v).f ℓ))
      else (H r).f ℓ
    fun k => if k ≤ r then H k else { b := bn, a := an, w := wn, f := fn }

lemma histG_eq_of_le {q : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ} {r₁ r₂ k : ℕ}
    (h1 : k ≤ r₁) (h2 : k ≤ r₂) : histG q lam pol r₁ k = histG q lam pol r₂ k := by
  suffices ∀ n, k ≤ n → histG q lam pol n k = histG q lam pol k k by
    rw [this r₁ h1, this r₂ h2]
  intro n hn
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    rw [hk]
  | succ m ih =>
    by_cases hkm : k ≤ m
    · simp only [histG, if_pos hkm]; exact ih hkm
    · have hk : k = m + 1 := by omega
      rw [hk]

def rowG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) : RowG := histG q lam pol r r
def bbG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) : ℚ := (rowG q lam pol r).b
def aaG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K : ℕ) : ℚ := (rowG q lam pol r).a K
def wwG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r i : ℕ) : ℚ := (rowG q lam pol r).w i
def ffG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) : ℚ := (rowG q lam pol r).f ℓ
def UUG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r i : ℕ) : ℚ := UvalG (rowG q lam pol) q r i
def VVG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r i : ℕ) : ℚ := VvalG (rowG q lam pol) q r i
def CCG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) : ℚ := CvalG (rowG q lam pol) q r
def HbaseG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) : ℚ := HbaseVal (rowG q lam pol) r ℓ
def HsumG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K ℓ : ℕ) : ℚ := HsumValG (rowG q lam pol) r K ℓ
def zzG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K ℓ : ℕ) : ℚ := zValG (rowG q lam pol) r K ℓ
def TTG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K : ℕ) : ℚ := TvalG (rowG q lam pol) q r K
def kActG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) : ℕ :=
  let kReq := pol r
  if 1 ≤ kReq ∧ kReq ≤ 3 ∧ 4 ≤ r ∧ 0 < aaG q lam pol r kReq then kReq else 0

lemma histG_eq_rowG {q : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ} {r k : ℕ} (hk : k ≤ r) :
    histG q lam pol r k = rowG q lam pol k := histG_eq_of_le hk le_rfl

lemma UvalG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r i : ℕ) :
    UvalG (histG q lam pol r) q r i = UUG q lam pol r i := by
  unfold UUG UvalG; rw [histG_eq_rowG le_rfl]

lemma VvalG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r i : ℕ) :
    VvalG (histG q lam pol r) q r i = VVG q lam pol r i := by
  unfold VVG VvalG; rw [histG_eq_rowG le_rfl]

lemma CvalG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) :
    CvalG (histG q lam pol r) q r = CCG q lam pol r := by
  unfold CCG CvalG UvalG VvalG; rw [histG_eq_rowG le_rfl]

lemma HbaseVal_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) :
    HbaseVal (histG q lam pol r) r ℓ = HbaseG q lam pol r ℓ := by
  unfold HbaseG HbaseVal
  split_ifs
  · refine sum_congr rfl fun v hv => ?_
    rw [histG_eq_rowG (by simp only [mem_range] at hv; omega)]
  · rfl

lemma HsumValG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K ℓ : ℕ) :
    HsumValG (histG q lam pol r) r K ℓ = HsumG q lam pol r K ℓ := by
  unfold HsumG HsumValG; rw [HbaseVal_hist]; rfl

lemma zValG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K ℓ : ℕ) :
    zValG (histG q lam pol r) r K ℓ = zzG q lam pol r K ℓ := by
  unfold zzG zValG; rw [HsumValG_hist]; rfl

lemma TvalG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K : ℕ) :
    TvalG (histG q lam pol r) q r K = TTG q lam pol r K := by
  unfold TTG TvalG
  refine sum_congr rfl fun i _ => ?_
  rw [UvalG_hist, VvalG_hist, zValG_hist]; rfl

lemma aNextG_hist (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K : ℕ) :
    aNextG (histG q lam pol r) q lam r K = aNextG (rowG q lam pol) q lam r K := by
  unfold aNextG
  by_cases h1 : K = 1
  · simp only [h1, ↓reduceIte]
    split_ifs
    · rfl
    · rw [histG_eq_rowG le_rfl, TvalG_hist]; rfl
  · by_cases h2 : K = 2
    · simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte]
      split_ifs
      · rfl
      · rw [histG_eq_rowG (by omega : 1 ≤ r)]
      · rw [histG_eq_rowG le_rfl, TvalG_hist]; rfl
    · by_cases h3 : K = 3
      · simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        split_ifs
        · rfl
        · rw [histG_eq_rowG (by omega : 2 ≤ r)]
        · rw [histG_eq_rowG le_rfl, TvalG_hist]; rfl
      · simp only [h1, h2, h3, ↓reduceIte]

lemma bbG_zero (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) : bbG q lam pol 0 = 1 := rfl
lemma aaG_zero (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (K : ℕ) : aaG q lam pol 0 K = 0 := rfl
lemma wwG_zero (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (i : ℕ) :
    wwG q lam pol 0 i = if i = 0 then 1 else lam i := rfl
lemma ffG_zero (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (ℓ : ℕ) : ffG q lam pol 0 ℓ = 0 := rfl

lemma aaG_succ (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K : ℕ) :
    aaG q lam pol (r + 1) K = aNextG (rowG q lam pol) q lam r K := by
  unfold aaG rowG
  simp only [histG, show ¬ (r + 1 ≤ r) by omega, if_false]
  exact aNextG_hist q lam pol r K

lemma aaG_zero_K (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) : aaG q lam pol r 0 = 0 := by
  cases r with
  | zero => rfl
  | succ r => simp [aaG_succ, aNextG]

lemma bbG_succ (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) :
    bbG q lam pol (r + 1) =
      ((q + r : ℚ) * bbG q lam pol r +
        (if kActG q lam pol (r + 1) = 0 then 0 else aaG q lam pol (r + 1) (kActG q lam pol (r + 1)))) /
        (q + r + 1 : ℚ) - CCG q lam pol r := by
  unfold bbG rowG kActG
  simp only [histG, show ¬ (r + 1 ≤ r) by omega, if_false]
  simp_rw [histG_eq_rowG le_rfl, CvalG_hist, aNextG_hist, ← aaG_succ]

lemma wwG_zero_eq_bbG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) :
    wwG q lam pol r 0 = bbG q lam pol r := by
  cases r with
  | zero => rfl
  | succ r =>
    unfold wwG bbG rowG
    simp only [histG, show ¬ (r + 1 ≤ r) by omega, if_false, ite_true]

lemma wwG_succ_pos {q : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ} {r i : ℕ} (hi : 1 ≤ i) :
    wwG q lam pol (r + 1) i =
      if i < r + 1 then
        wwG q lam pol r (i - 1) +
          (if kActG q lam pol (r + 1) = 0 then 0
           else aaG q lam pol (r + 1 - i) (kActG q lam pol (r + 1)) / ((q + (r + 1 - i) : ℕ) : ℚ))
      else wwG q lam pol r (i - 1) := by
  unfold wwG rowG kActG
  simp only [histG, show ¬ (r + 1 ≤ r) by omega, if_false, show i ≠ 0 by omega]
  simp_rw [histG_eq_rowG le_rfl, aNextG_hist, ← aaG_succ]
  by_cases hir : i < r + 1
  · simp only [hir, ↓reduceIte]
    by_cases hcond : 1 ≤ pol (r + 1) ∧ pol (r + 1) ≤ 3 ∧ 4 ≤ r + 1 ∧ 0 < aaG q lam pol (r + 1) (pol (r + 1))
    · simp only [hcond, and_self, ↓reduceIte]
      rw [if_neg (by omega : pol (r + 1) ≠ 0), if_neg (by omega : pol (r + 1) ≠ 0)]
      rw [histG_eq_rowG (by omega : r + 1 - i ≤ r)]; rfl
    · simp only [hcond, ↓reduceIte]
  · simp only [hir, ↓reduceIte]

lemma ffG_succ (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) :
    ffG q lam pol (r + 1) ℓ =
      if 1 ≤ ℓ ∧ ℓ ≤ 3 ∧ kActG q lam pol (r + 1) ≠ 0 then
        max (ffG q lam pol r ℓ) (zzG q lam pol (r + 1) (kActG q lam pol (r + 1)) ℓ)
      else ffG q lam pol r ℓ := by
  unfold ffG rowG kActG
  simp only [histG, show ¬ (r + 1 ≤ r) by omega, if_false]
  simp_rw [histG_eq_rowG le_rfl, aNextG_hist, ← aaG_succ]
  have hsum : ∑ v ∈ Finset.range (r + 1), (2 : ℚ) ^ v * (histG q lam pol r v).f ℓ =
      ∑ v ∈ Finset.range (r + 1), (2 : ℚ) ^ v * ffG q lam pol v ℓ :=
    sum_congr rfl fun v hv => by rw [histG_eq_rowG (by simp only [mem_range] at hv; omega)]; rfl
  rw [hsum]
  by_cases hcond : 1 ≤ pol (r + 1) ∧ pol (r + 1) ≤ 3 ∧ 4 ≤ r + 1 ∧ 0 < aaG q lam pol (r + 1) (pol (r + 1))
  · simp only [hcond, and_self, ↓reduceIte]
    have hpne : pol (r + 1) ≠ 0 := by omega
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ 3
    · simp only [show (1 ≤ ℓ ∧ ℓ ≤ 3 ∧ pol (r + 1) ≠ 0) ↔ True from iff_true_intro ⟨hl.1, hl.2, hpne⟩, ↓reduceIte]
      unfold zzG zValG HsumValG HbaseVal
      simp only [show (1 ≤ ℓ ∧ ℓ ≤ 3) ↔ True from iff_true_intro hl, ↓reduceIte]; rfl
    · rw [if_neg (fun h => hl ⟨h.1, h.2.1⟩), if_neg (fun h => hl ⟨h.1, h.2.1⟩)]
  · simp only [hcond, ↓reduceIte, ne_eq, not_true_eq_false, and_false]

lemma ffG_eq_zero_of_le3 (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) {r : ℕ} (hr : r ≤ 3) (ℓ : ℕ) :
    ffG q lam pol r ℓ = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [ffG_succ]
    have hk0 : kActG q lam pol (r + 1) = 0 := by unfold kActG; rw [if_neg (by omega)]
    rw [if_neg (by omega), ih (by omega)]

lemma ffG_eq_zero_of_out (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) {r ℓ : ℕ} (h : ℓ = 0 ∨ 4 ≤ ℓ) :
    ffG q lam pol r ℓ = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [ffG_succ, if_neg (by omega), ih]

lemma ffG_nonneg (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) : 0 ≤ ffG q lam pol r ℓ := by
  induction r with
  | zero => simp [ffG_zero]
  | succ r ih =>
    rw [ffG_succ]
    split_ifs
    · exact le_max_of_le_left ih
    · exact ih

lemma ffG_mono (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r ℓ : ℕ) :
    ffG q lam pol r ℓ ≤ ffG q lam pol (r + 1) ℓ := by
  rw [ffG_succ]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma HbaseG_succ {q : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ} {r ℓ : ℕ} (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ 3) :
    HbaseG q lam pol (r + 1) ℓ = HbaseG q lam pol r ℓ + (2 : ℚ) ^ r * ffG q lam pol r ℓ := by
  unfold HbaseG HbaseVal
  rw [if_pos ⟨h1, h3⟩, if_pos ⟨h1, h3⟩, Finset.sum_range_succ]; rfl

lemma HsumG_succ {q : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ} {r K ℓ : ℕ} (h1 : 1 ≤ ℓ) (h3 : ℓ ≤ 3) :
    HsumG q lam pol (r + 1) K ℓ = HsumG q lam pol r K ℓ + (2 : ℚ) ^ r * ffG q lam pol r ℓ := by
  unfold HsumG HsumValG
  simp only [h1, h3, and_self, ↓reduceIte]
  change (if ℓ ≤ K then uVal K else 0) + HbaseG q lam pol (r + 1) ℓ =
    (if ℓ ≤ K then uVal K else 0) + HbaseG q lam pol r ℓ + (2 : ℚ) ^ r * ffG q lam pol r ℓ
  rw [HbaseG_succ h1 h3]; ring

lemma HbaseG_eq_zero_of_le3 (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) {r : ℕ} (hr : r ≤ 4) (ℓ : ℕ) :
    HbaseG q lam pol r ℓ = 0 := by
  unfold HbaseG HbaseVal
  split_ifs
  · refine sum_eq_zero fun v hv => ?_
    change (2 : ℚ) ^ v * ffG q lam pol v ℓ = 0
    rw [ffG_eq_zero_of_le3 q lam pol (by simp only [mem_range] at hv; omega), mul_zero]
  · rfl

lemma zzG_nonneg (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r K ℓ : ℕ) : 0 ≤ zzG q lam pol r K ℓ := by
  unfold zzG zValG HsumValG HbaseVal
  by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ 3
  · simp only [hl, and_self, ↓reduceIte]
    have hu : 0 ≤ (if ℓ ≤ K then uVal K else 0) := by
      split_ifs
      · unfold uVal; split <;> norm_num
      · exact le_rfl
    have hsum : 0 ≤ ∑ v ∈ Finset.range r, (2 : ℚ) ^ v * (rowG q lam pol v).f ℓ :=
      sum_nonneg fun v _ => mul_nonneg (by positivity) (ffG_nonneg q lam pol v ℓ)
    exact mul_nonneg (by positivity) (add_nonneg hu hsum)
  · simp only [hl, ↓reduceIte, mul_zero]; exact le_rfl

lemma zzG_eq_zero_of_out (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) {r K ℓ : ℕ} (h : ℓ = 0 ∨ 4 ≤ ℓ) :
    zzG q lam pol r K ℓ = 0 := by
  unfold zzG zValG HsumValG; rw [if_neg (by omega), mul_zero]

lemma wwG_tail_eq (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) :
    ∀ r j, wwG q lam pol r (r + j) = if j = 0 then 1 else lam j := by
  intro r
  induction r with
  | zero => intro j; simpa using wwG_zero q lam pol j
  | succ r ih =>
    intro j
    rw [wwG_succ_pos (by omega), if_neg (by omega)]
    simpa [show r + 1 + j - 1 = r + j by omega] using ih j

lemma nonneg_aaG_wwG {q d R : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) :
    ∀ k ≤ R, (∀ K, 0 ≤ aaG q lam pol k K) ∧ (∀ i, 0 ≤ wwG q lam pol k i) := by
  suffices ∀ m, ∀ k ≤ m, k ≤ R → (∀ K, 0 ≤ aaG q lam pol k K) ∧ (∀ i, 0 ≤ wwG q lam pol k i) by
    intro k hk; exact this k k le_rfl hk
  intro m
  induction m with
  | zero =>
    intro k hk _
    have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨fun K => by simp [aaG_zero], fun i => ?_⟩
    rw [wwG_zero]
    split_ifs
    · norm_num
    · exact hlam.nonneg i
  | succ m ih =>
    intro k hkm hkR
    by_cases hle : k ≤ m
    · exact ih k hle hkR
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      have ha : ∀ K, 0 ≤ aaG q lam pol (m + 1) K := by
        intro K
        rw [aaG_succ]; unfold aNextG
        by_cases h1 : K = 1
        · simp only [h1, ↓reduceIte]
          split_ifs
          · exact hlam.sum_pos.le
          · exact le_max_left _ _
        · by_cases h2 : K = 2
          · simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte]
            split_ifs
            · exact le_rfl
            · have hw1 := (ih 1 (by omega) (by omega)).2 1
              exact mul_nonneg (hs 2 (by omega)).le (le_min hlam.sum_pos.le (div_nonneg hw1 (hs 1 (by omega)).le))
            · exact le_max_left _ _
          · by_cases h3 : K = 3
            · simp only [h3, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
              split_ifs
              · exact le_rfl
              · have hw2 := (ih 2 (by omega) (by omega)).2
                exact mul_nonneg (hs 3 le_rfl).le (le_min hlam.sum_pos.le
                  (le_min (div_nonneg (hw2 1) (hs 2 (by omega)).le) (div_nonneg (hw2 2) (hs 1 (by omega)).le)))
              · exact le_max_left _ _
            · simp only [h1, h2, h3, ↓reduceIte]; exact le_rfl
      refine ⟨ha, fun i => ?_⟩
      cases i with
      | zero => rw [wwG_zero_eq_bbG]; exact hb (m + 1) hkR
      | succ i =>
        rw [wwG_succ_pos (by omega)]
        have hwm := (ih m le_rfl (by omega)).2 i
        split_ifs
        · simpa using hwm
        · have ha' := (ih (m + 1 - (i + 1)) (by omega) (by omega)).1 (kActG q lam pol (m + 1))
          exact add_nonneg hwm (div_nonneg ha' (by positivity))
        · exact hwm

lemma wwG_step_le {q d R r i : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hr : r + 1 ≤ R) (hi : 1 ≤ i) :
    wwG q lam pol r (i - 1) ≤ wwG q lam pol (r + 1) i := by
  rw [wwG_succ_pos hi]
  split_ifs
  · linarith
  · have ha := (nonneg_aaG_wwG hs hlam hb (r + 1 - i) (by omega)).1 (kActG q lam pol (r + 1))
    have hdiv : 0 ≤ aaG q lam pol (r + 1 - i) (kActG q lam pol (r + 1)) / ((q + (r + 1 - i) : ℕ) : ℚ) :=
      div_nonneg ha (by positivity)
    linarith
  · exact le_rfl

lemma CCG_nonneg {q d R r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hr : r ≤ R) : 0 ≤ CCG q lam pol r := by
  unfold CCG CvalG
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => ?_)
  have hw := (nonneg_aaG_wwG hs hlam hb r hr).2
  have hU : 0 ≤ UUG q lam pol r i := by
    unfold UUG UvalG; exact div_nonneg (mul_nonneg (by positivity) (hw (i - 1))) (by positivity)
  have hf : 0 ≤ ffG q lam pol r (r + 2 - i) := ffG_nonneg q lam pol r _
  exact add_nonneg (mul_nonneg (by positivity) hU) (mul_nonneg hf (le_max_right _ _))

lemma aaG_le_prev {q d R r K : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hrK : K ≤ r) (hrR : r ≤ R) :
    aaG q lam pol (r + 1) K ≤ aaG q lam pol r K := by
  have ha := (nonneg_aaG_wwG hs hlam hb r hrR).1 K
  rw [aaG_succ]; unfold aNextG
  interval_cases K
  · simp only [↓reduceIte, show ¬ (r + 1 = 1) by omega]; exact max_le ha (min_le_left _ _)
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte, show ¬ (r + 1 < 2) by omega, show ¬ (r + 1 = 2) by omega]
    exact max_le ha (min_le_left _ _)
  · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
      show ¬ (r + 1 < 3) by omega, show ¬ (r + 1 = 3) by omega]
    exact max_le ha (min_le_left _ _)

lemma aaG_add_TTG_le {q r K : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hK1 : 1 ≤ K) (hK3 : K ≤ 3) (hrK : K ≤ r) (hpos : 0 < aaG q lam pol (r + 1) K) :
    aaG q lam pol (r + 1) K + TTG q lam pol r K ≤ bbG q lam pol r := by
  have heq : aaG q lam pol (r + 1) K = max 0 (min (aaG q lam pol r K) (bbG q lam pol r - TTG q lam pol r K)) := by
    rw [aaG_succ]; unfold aNextG
    interval_cases K
    · simp only [↓reduceIte, show ¬ (r + 1 = 1) by omega]; rfl
    · simp only [OfNat.ofNat_ne_one, ↓reduceIte, show ¬ (r + 1 < 2) by omega, show ¬ (r + 1 = 2) by omega]; rfl
    · simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte,
        show ¬ (r + 1 < 3) by omega, show ¬ (r + 1 = 3) by omega]; rfl
  rw [heq] at hpos ⊢
  have hmax : max 0 (min (aaG q lam pol r K) (bbG q lam pol r - TTG q lam pol r K)) =
      min (aaG q lam pol r K) (bbG q lam pol r - TTG q lam pol r K) := by
    rcases le_total 0 (min (aaG q lam pol r K) (bbG q lam pol r - TTG q lam pol r K)) with h | h
    · exact max_eq_right h
    · rw [max_eq_left h] at hpos; exact absurd hpos (lt_irrefl 0)
  rw [hmax]
  linarith [min_le_right (aaG q lam pol r K) (bbG q lam pol r - TTG q lam pol r K)]

section GeneralCostsAndTrees

variable {α : Type*} [DecidableEq α]

def PvalG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) (U : Finset α) (B : Finset (Finset α)) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (r + 4), wwG q lam pol r i * p U B i

def RvalG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) (U : Finset α) (B : Finset (Finset α)) (x : α) : ℚ :=
  bbG q lam pol r * (if ({x} : Finset α) ∈ B then 1 else 0) + PvalG q lam pol r (U.erase x) (sliceIn x B)

def DvalG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (K : ℕ) : ℕ → Finset α → Finset (Finset α) → α → ℚ
  | 0, _, _, _ => 0
  | r + 1, U, B, x =>
    RvalG q lam pol r U B x + ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U.erase x) B i

lemma PvalG_nonneg {q d R r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) :
    0 ≤ PvalG q lam pol r U B :=
  sum_nonneg fun i _ => mul_nonneg ((nonneg_aaG_wwG hs hlam hb r hr).2 i) (p_nonneg _ _ _)

lemma RvalG_nonneg {q d R r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) (x : α) :
    0 ≤ RvalG q lam pol r U B x := by
  unfold RvalG
  have h1 : 0 ≤ bbG q lam pol r * (if ({x} : Finset α) ∈ B then 1 else 0) := by
    split_ifs <;> [simpa using hb r hr; simp]
  exact add_nonneg h1 (PvalG_nonneg hs hlam hb hr _ _)

lemma DvalG_nonneg {q d R r K : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hr : r ≤ R) (U : Finset α) (B : Finset (Finset α)) (x : α) :
    0 ≤ DvalG q lam pol K r U B x := by
  cases r with
  | zero => simp [DvalG]
  | succ r =>
    unfold DvalG
    refine add_nonneg (RvalG_nonneg hs hlam hb (by omega) _ _ _) (sum_nonneg fun i hi => ?_)
    have ha := (nonneg_aaG_wwG hs hlam hb (r + 1 - i) (by simp only [mem_Icc] at hi; omega)).1 K
    exact mul_nonneg ha (p_nonneg _ _ _)

lemma avg_RvalG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) (U : Finset α) (B : Finset (Finset α))
    (hU : r + 4 < U.card) :
    (∑ x ∈ U, RvalG q lam pol r U B x) / (U.card : ℚ) =
      ∑ i ∈ Finset.Icc 1 (r + 5), wwG q lam pol r (i - 1) * p U B i := by
  have hrew : ∀ x ∈ U, RvalG q lam pol r U B x =
      ∑ j ∈ Finset.range (r + 5), wwG q lam pol r j * p (U.erase x) (sliceIn x B) j := by
    intro x _
    unfold RvalG PvalG
    rw [Finset.sum_range_succ']
    simp only [p_zero_sliceIn, wwG_zero_eq_bbG, add_comm]
    congr 1
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
    · intro i hi; simp only [mem_Icc] at hi; rw [show i - 1 + 1 = i by omega]
  rw [sum_congr rfl hrew, sum_comm, sum_div]
  have hterm : ∀ j ∈ Finset.range (r + 5),
      (∑ x ∈ U, wwG q lam pol r j * p (U.erase x) (sliceIn x B) j) / (U.card : ℚ) =
        wwG q lam pol r j * p U B (j + 1) := by
    intro j hj
    rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U B j (by simp only [mem_range] at hj; omega)]
  rw [sum_congr rfl hterm]
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
  · intro j₁ _ j₂ _ h; omega
  · intro i hi; simp only [mem_Icc] at hi
    exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
  · intro j _; simp

lemma avg_DvalG_step {q d R r K : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hrR : r + 1 ≤ R)
    {U : Finset α} {B : Finset (Finset α)} {x : α} (hxU : x ∈ U) (hU : U.card = q + r + 2) :
    (∑ y ∈ U.erase x,
      (aaG q lam pol (r + 1) K * (if ({y} : Finset α) ∈ B then 1 else 0) +
        DvalG q lam pol K (r + 1) (U.erase y) (sliceIn y B) x)) / ((U.erase x).card : ℚ) ≤
      DvalG q lam pol K (r + 2) U B x := by
  let U' := U.erase x
  have hU'card : U'.card = q + r + 1 := by rw [card_erase_of_mem hxU]; omega
  have hsplit : ∀ y ∈ U',
      aaG q lam pol (r + 1) K * (if ({y} : Finset α) ∈ B then 1 else 0) +
        DvalG q lam pol K (r + 1) (U.erase y) (sliceIn y B) x =
      RvalG q lam pol r U' (sliceIn x B) y +
        (aaG q lam pol (r + 1) K * (if ({y} : Finset α) ∈ B then 1 else 0) +
          ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U'.erase y) (sliceIn y B) i) := by
    intro y hy
    have hxy : x ≠ y := (mem_erase.mp hy).1.symm
    have hsing : ({x} : Finset α) ∈ sliceIn y B ↔ ({y} : Finset α) ∈ sliceIn x B := by
      rw [mem_sliceIn (by simp [hxy.symm]), mem_sliceIn (by simp [hxy])]
      have : insert y ({x} : Finset α) = insert x ({y} : Finset α) := by ext z; simp; tauto
      rw [this]
    have hP : PvalG q lam pol r ((U.erase y).erase x) (sliceIn x (sliceIn y B)) =
        PvalG q lam pol r (U'.erase y) (sliceIn y (sliceIn x B)) := by
      unfold PvalG; refine sum_congr rfl fun i _ => ?_; rw [p_sliceIn_comm hxy B i]
    have hD : DvalG q lam pol K (r + 1) (U.erase y) (sliceIn y B) x =
        RvalG q lam pol r U' (sliceIn x B) y +
          ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U'.erase y) (sliceIn y B) i := by
      dsimp only [DvalG]; unfold RvalG; rw [hP]; simp only [hsing]
      congr 1; refine sum_congr rfl fun i _ => ?_; rw [erase_right_comm]
    linarith
  rw [sum_congr rfl hsplit, sum_add_distrib, add_div]
  have h1 : (∑ y ∈ U', RvalG q lam pol r U' (sliceIn x B) y) / (U'.card : ℚ) ≤ RvalG q lam pol (r + 1) U B x := by
    rw [avg_RvalG q lam pol r U' (sliceIn x B) (by omega)]
    unfold RvalG PvalG
    have hbb_nn : 0 ≤ bbG q lam pol (r + 1) * (if ({x} : Finset α) ∈ B then 1 else 0) := by
      split_ifs <;> [simpa using hb (r + 1) hrR; simp]
    have hle : ∑ i ∈ Finset.Icc 1 (r + 5), wwG q lam pol r (i - 1) * p U' (sliceIn x B) i ≤
        ∑ i ∈ Finset.Icc 1 (r + 5), wwG q lam pol (r + 1) i * p U' (sliceIn x B) i :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (wwG_step_le hs hlam hb hrR (mem_Icc.mp hi).1) (p_nonneg _ _ _)
    linarith
  have h2 : (∑ y ∈ U', (aaG q lam pol (r + 1) K * (if ({y} : Finset α) ∈ B then 1 else 0) +
        ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U'.erase y) (sliceIn y B) i)) / (U'.card : ℚ) =
      ∑ i ∈ Finset.Icc 1 (r + 1), aaG q lam pol (r + 2 - i) K * p U' B i := by
    have hrew : ∀ y ∈ U',
        aaG q lam pol (r + 1) K * (if ({y} : Finset α) ∈ B then 1 else 0) +
          ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U'.erase y) (sliceIn y B) i =
        ∑ j ∈ Finset.range (r + 1), aaG q lam pol (r + 1 - j) K * p (U'.erase y) (sliceIn y B) j := by
      intro y _
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, p_zero_sliceIn, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_Icc] at hi₁ hi₂; omega
      · intro j hj; simp only [mem_range] at hj
        exact ⟨j + 1, by simp only [mem_Icc]; omega, by omega⟩
      · intro i hi; simp only [mem_Icc] at hi; rw [show i - 1 + 1 = i by omega]
    rw [sum_congr rfl hrew, sum_comm, sum_div]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        (∑ y ∈ U', aaG q lam pol (r + 1 - j) K * p (U'.erase y) (sliceIn y B) j) / (U'.card : ℚ) =
          aaG q lam pol (r + 1 - j) K * p U' B (j + 1) := by
      intro j hj
      rw [← mul_sum, mul_div_assoc, avg_p_sliceIn U' B j (by simp only [mem_range] at hj; omega)]
    rw [sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range, mem_Icc] at hj ⊢; omega
    · intro j₁ _ j₂ _ h; omega
    · intro i hi; simp only [mem_Icc] at hi
      exact ⟨i - 1, by simp only [mem_range]; omega, by omega⟩
    · intro j _; congr 2; omega
  unfold DvalG
  linarith

/-! ### Charge increase lemmas for J = 4 -/

lemma leaf_charge_sum_le {q d r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) (hlam : ValidLam q d lam) :
    ∀ k ∈ Finset.Icc (r + 1) (r + 4),
      (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) ≤
        ((r + 1 : ℕ) : ℚ) * (wwG q lam pol r (r + 1) / (((q + r).choose (r + 1) : ℕ) : ℚ)) := by
  have hstep : ∀ j' ∈ Finset.Icc 1 3,
      ((r + j' + 1 : ℕ) : ℚ) * (wwG q lam pol r (r + j' + 1) / (((q + r).choose (r + j' + 1) : ℕ) : ℚ)) ≤
        ((r + j' : ℕ) : ℚ) * (wwG q lam pol r (r + j') / (((q + r).choose (r + j') : ℕ) : ℚ)) := by
    intro j' hj'
    simp only [mem_Icc] at hj'
    have hw1 : wwG q lam pol r (r + j') = lam j' := by
      have := wwG_tail_eq q lam pol r j'; rwa [if_neg (by omega)] at this
    have hw2 : wwG q lam pol r (r + j' + 1) = lam (j' + 1) := by
      have := wwG_tail_eq q lam pol r (j' + 1)
      rw [show r + (j' + 1) = r + j' + 1 by omega, if_neg (by omega)] at this; exact this
    rw [hw1, hw2]
    have hp1 : (0 : ℚ) < (((q + r).choose (r + j' + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : r + j' + 1 ≤ q + r)
    have hp2 : (0 : ℚ) < (((q + r).choose (r + j') : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : r + j' ≤ q + r)
    rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hp1 hp2]
    have hid : ((r + j' + 1 : ℕ) : ℚ) * (((q + r).choose (r + j' + 1) : ℕ) : ℚ) =
        ((q - j' : ℕ) : ℚ) * (((q + r).choose (r + j') : ℕ) : ℚ) := by
      have h := choose_succ_mul (q + r) (r + j')
      rw [show q + r - (r + j') = q - j' by omega] at h
      exact_mod_cast h
    have hmono_nat : (r + j' + 1) ^ 2 * (d + j' - 1) ≤ (d + j') ^ 2 * (r + j') := by
      set a := r + j'
      set c := (d + j' - 1) - a
      have ha1 : 1 ≤ a := by omega
      have hba : d + j' - 1 = a + c := by omega
      have hdj : d + j' = a + c + 1 := by omega
      rw [hba, hdj]
      have ha2 : 1 ≤ a * a := Nat.mul_le_mul ha1 ha1
      have hca : c ≤ a * a * c := by nlinarith
      nlinarith
    have hmonoQ : ((r + j' + 1 : ℕ) : ℚ) ^ 2 * ((d + j' - 1 : ℕ) : ℚ) ≤
        ((d + j' : ℕ) : ℚ) ^ 2 * ((r + j' : ℕ) : ℚ) := by exact_mod_cast hmono_nat
    have hrat := hlam.ratio j' (mem_Icc.mpr hj')
    have hlam_nn : 0 ≤ lam (j' + 1) := hlam.nonneg (j' + 1)
    have hdj_pos : (0 : ℚ) < ((d + j' - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d + j' - 1)
    have hkey : ((r + j' + 1 : ℕ) : ℚ) ^ 2 * lam (j' + 1) ≤
        ((r + j' : ℕ) : ℚ) * lam j' * ((q - j' : ℕ) : ℚ) := by
      have h1 : ((r + j' + 1 : ℕ) : ℚ) ^ 2 * lam (j' + 1) * ((d + j' - 1 : ℕ) : ℚ) ≤
          ((r + j' : ℕ) : ℚ) * lam j' * ((q - j' : ℕ) : ℚ) * ((d + j' - 1 : ℕ) : ℚ) := by
        calc ((r + j' + 1 : ℕ) : ℚ) ^ 2 * lam (j' + 1) * ((d + j' - 1 : ℕ) : ℚ)
            = lam (j' + 1) * (((r + j' + 1 : ℕ) : ℚ) ^ 2 * ((d + j' - 1 : ℕ) : ℚ)) := by ring
          _ ≤ lam (j' + 1) * (((d + j' : ℕ) : ℚ) ^ 2 * ((r + j' : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hmonoQ hlam_nn
          _ = ((r + j' : ℕ) : ℚ) * (lam (j' + 1) * ((d + j' : ℕ) : ℚ) ^ 2) := by ring
          _ ≤ ((r + j' : ℕ) : ℚ) * (lam j' * ((q - j' : ℕ) : ℚ) * ((d + j' - 1 : ℕ) : ℚ)) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
          _ = ((r + j' : ℕ) : ℚ) * lam j' * ((q - j' : ℕ) : ℚ) * ((d + j' - 1 : ℕ) : ℚ) := by ring
      exact le_of_mul_le_mul_right h1 hdj_pos
    have hpos_r : (0 : ℚ) < ((r + j' + 1 : ℕ) : ℚ) := by positivity
    have hmul : ((r + j' + 1 : ℕ) : ℚ) * (((r + j' + 1 : ℕ) : ℚ) * lam (j' + 1) * (((q + r).choose (r + j') : ℕ) : ℚ)) ≤
        ((r + j' + 1 : ℕ) : ℚ) * (((r + j' : ℕ) : ℚ) * lam j' * (((q + r).choose (r + j' + 1) : ℕ) : ℚ)) := by
      calc ((r + j' + 1 : ℕ) : ℚ) * (((r + j' + 1 : ℕ) : ℚ) * lam (j' + 1) * (((q + r).choose (r + j') : ℕ) : ℚ))
          = (((r + j' + 1 : ℕ) : ℚ) ^ 2 * lam (j' + 1)) * (((q + r).choose (r + j') : ℕ) : ℚ) := by ring
        _ ≤ (((r + j' : ℕ) : ℚ) * lam j' * ((q - j' : ℕ) : ℚ)) * (((q + r).choose (r + j') : ℕ) : ℚ) :=
            mul_le_mul_of_nonneg_right hkey hp2.le
        _ = ((r + j' : ℕ) : ℚ) * lam j' * (((q - j' : ℕ) : ℚ) * (((q + r).choose (r + j') : ℕ) : ℚ)) := by ring
        _ = ((r + j' : ℕ) : ℚ) * lam j' * (((r + j' + 1 : ℕ) : ℚ) * (((q + r).choose (r + j' + 1) : ℕ) : ℚ)) := by rw [← hid]
        _ = ((r + j' + 1 : ℕ) : ℚ) * (((r + j' : ℕ) : ℚ) * lam j' * (((q + r).choose (r + j' + 1) : ℕ) : ℚ)) := by ring
    exact le_of_mul_le_mul_left hmul hpos_r
  intro k hk
  simp only [mem_Icc] at hk
  have hdiff : k = r + 1 ∨ k = r + 2 ∨ k = r + 3 ∨ k = r + 4 := by omega
  rcases hdiff with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact hstep 1 (by decide)
  · exact (hstep 2 (by decide)).trans (hstep 1 (by decide))
  · exact (hstep 3 (by decide)).trans ((hstep 2 (by decide)).trans (hstep 1 (by decide)))

lemma leaf_charge_single_le {q d r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d) (hlam : ValidLam q d lam) :
    ∀ k ∈ Finset.Icc (r + 1) (r + 4),
      wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ) ≤
        wwG q lam pol r (r + 1) / (((q + r).choose (r + 1) : ℕ) : ℚ) := by
  intro k hk
  have hsum := leaf_charge_sum_le (pol := pol) hq hr1 hrd hlam k hk
  have hk_ge : ((r + 1 : ℕ) : ℚ) ≤ (k : ℚ) := by exact_mod_cast (mem_Icc.mp hk).1
  have hrpos : (0 : ℚ) < ((r + 1 : ℕ) : ℚ) := by positivity
  have hnn : 0 ≤ wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ) := by
    have hw : wwG q lam pol r k = lam (k - r) := by
      have hk' := mem_Icc.mp hk
      have := wwG_tail_eq q lam pol r (k - r)
      rw [show r + (k - r) = k by omega, if_neg (by omega)] at this; exact this
    rw [hw]; exact div_nonneg (hlam.nonneg _) (by positivity)
  have h1 : ((r + 1 : ℕ) : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) ≤
      (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_right hk_ge hnn
  exact le_of_mul_le_mul_left (h1.trans hsum) hrpos

lemma cnt_sliceIn_liftedG_le {r : ℕ} {U : Finset α} {B : Finset (Finset α)} {y x : α}
    (hxU : x ∈ U) (hxy : x ≠ y)
    (T : ValidTreeG r (U.erase y) (sliceIn y B)) {k : ℕ} (hk : 1 ≤ k) :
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
      subst hl0; rw [T.root_empty, card_empty] at hfc; omega
    refine mem_image.mpr ⟨l, ?_, rfl⟩
    exact mem_biUnion.mpr ⟨l.length, mem_Icc.mpr ⟨hpos, hlen⟩,
      mem_filter.mpr ⟨mem_wordsOfLen.mpr rfl, hxT, hfc⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ)
      (fun j => (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro l h1 h2
    exact hne ((mem_wordsOfLen.mp (mem_filter.mp h1).1).symm.trans (mem_wordsOfLen.mp (mem_filter.mp h2).1))
  calc ((liftedLabels r y T.f ∩ U.powersetCard (k + 1)).filter (x ∈ ·)).card
      ≤ (S.image (fun l => insert y (T.f l))).card := card_le_card hsub
    _ ≤ S.card := card_image_le
    _ = ∑ j ∈ Finset.Icc 1 r,
          ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card := card_biUnion hdisj

lemma RvalG_union_lifted_le {q d R r K : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hrR : r ≤ R) (hrd : r + 1 ≤ d)
    (_hK1 : 1 ≤ K) (_hK3 : K ≤ 3)
    {U : Finset α} {B : Finset (Finset α)} {x y : α}
    (hxU : x ∈ U) (hxy : x ≠ y) (hU : U.card = q + r + 1)
    (T : ValidTreeG r (U.erase y) (sliceIn y B))
    (havoid_x : ∀ j, 1 ≤ j → j + K ≤ r → ∃ l ∈ wordsOfLen j, x ∉ T.f l)
    (hshift : ∀ j, 1 ≤ j → j ≤ r → (shiftedAtG T.f j : ℚ) ≤ (2 : ℚ) ^ j * zzG q lam pol r K (r + 1 - j)) :
    RvalG q lam pol r U (B ∪ liftedLabels r y T.f) x ≤ RvalG q lam pol r U B x + TTG q lam pol r K := by
  let L := liftedLabels r y T.f
  have hxL : ({x} : Finset α) ∉ L := by
    intro h; rcases mem_image.mp h with ⟨l, _, heq⟩
    exact hxy (mem_singleton.mp (heq ▸ mem_insert_self y (T.f l))).symm
  have hsing : (if ({x} : Finset α) ∈ B ∪ L then (1 : ℚ) else 0) =
      if ({x} : Finset α) ∈ B then 1 else 0 := by simp [hxL]
  have hw := (nonneg_aaG_wwG hs hlam hb r hrR).2
  have hstep1 : RvalG q lam pol r U (B ∪ L) x ≤
      RvalG q lam pol r U B x + ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase x) (sliceIn x L) k := by
    unfold RvalG PvalG
    rw [hsing, add_assoc]
    gcongr
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [sliceIn_union]
    have := mul_le_mul_of_nonneg_left (p_union_le (U.erase x) (sliceIn x B) (sliceIn x L) k) (hw k)
    linarith
  have hUx : (U.erase x).card = q + r := by rw [card_erase_of_mem hxU]; omega
  have hstep2 : ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase x) (sliceIn x L) k ≤ TTG q lam pol r K := by
    have hle1 : ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase x) (sliceIn x L) k ≤
        ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      refine sum_le_sum fun k hk => ?_
      unfold p; rw [hUx, mul_div_assoc', mul_comm (wwG q lam pol r k), ← mul_div_assoc', mul_comm _ (wwG q lam pol r k / _)]
      have hcntQ : (cnt (U.erase x) (sliceIn x L) k : ℚ) ≤
          ∑ j ∈ Finset.Icc 1 r, (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
        exact_mod_cast cnt_sliceIn_liftedG_le hxU hxy T (mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_left hcntQ (div_nonneg (hw k) (by positivity))
    have hswap : ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
        ∑ j ∈ Finset.Icc 1 r,
          ∑ k ∈ Finset.Icc 1 (r + 4),
            (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      simp_rw [mul_sum]; exact sum_comm
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) ≤
        (if K < r + 2 - (j + 1) then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UUG q lam pol r (j + 1) +
          zzG q lam pol r K (r + 2 - (j + 1)) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0 := by
      intro j hj
      simp only [mem_Icc] at hj
      let S₀ := ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j)).card
      let S₁ := ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ j < (T.f l).card)).card
      have hbound_k : ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) ≤
          (wwG q lam pol r j / (((q + r).choose j : ℕ) : ℚ)) * (S₀ : ℚ) +
          (wwG q lam pol r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
        by_cases hjr : j < r
        · have hzero : ∀ k ∈ Finset.Icc 1 (r + 4), k ≠ j → k ≠ j + 1 →
              ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card = 0 := by
            intro k _ h1 h2
            rw [card_eq_zero, filter_eq_empty_iff]
            intro l hl hcond
            have hlen := mem_wordsOfLen.mp hl
            rcases T.rank_int l (by omega) with hc | hc <;> omega
          have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Icc 1 (r + 4) := by
            intro k hk; simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
          rw [← sum_subset hsub]
          · rw [sum_pair (by omega : j ≠ j + 1)]
            have hS1eq : ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j + 1)).card = S₁ := by
              congr 1; ext l; simp only [mem_filter]
              refine and_congr_right fun hlw => and_congr_right fun _ => ?_
              have hlen := mem_wordsOfLen.mp hlw
              rcases T.rank_int l (by omega) with hc | hc <;> omega
            rw [hS1eq]
          · intro k hk hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
            rw [hzero k hk hnot.1 hnot.2]; simp
        · have hjeq : j = r := by omega
          subst hjeq
          have hzero : ∀ k ∈ Finset.Icc 1 (j + 4), k < j →
              ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card = 0 := by
            intro k _ hlt
            rw [card_eq_zero, filter_eq_empty_iff]
            intro l hl hcond
            have hlen := mem_wordsOfLen.mp hl
            have := T.rank_leaf l hlen; omega
          have hsub : Finset.Icc j (j + 4) ⊆ Finset.Icc 1 (j + 4) := by
            intro k hk; simp only [mem_Icc] at hk ⊢; omega
          rw [← sum_subset hsub]
          · have hsplit : Finset.Icc j (j + 4) = insert j (Finset.Icc (j + 1) (j + 4)) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
            gcongr
            calc ∑ k ∈ Finset.Icc (j + 1) (j + 4),
                  (wwG q lam pol j k / (((q + j).choose k : ℕ) : ℚ)) *
                    (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ)
                ≤ ∑ k ∈ Finset.Icc (j + 1) (j + 4),
                    (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) *
                      (((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
                  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                    (leaf_charge_single_le hq hj.1 hrd hlam k hk) (by positivity)
              _ = (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) *
                    ((∑ k ∈ Finset.Icc (j + 1) (j + 4),
                      ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)).card : ℕ) : ℚ) := by
                  rw [← mul_sum, Nat.cast_sum]
              _ = (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
                  congr 2
                  have hdisj : Set.PairwiseDisjoint (Finset.Icc (j + 1) (j + 4) : Set ℕ)
                      (fun k => (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = k)) := by
                    intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro l h1 h2
                    have c1 := (mem_filter.mp h1).2.2; have c2 := (mem_filter.mp h2).2.2; omega
                  rw [← card_biUnion hdisj]
                  congr 1; ext l; simp only [mem_biUnion, mem_Icc, mem_filter]
                  constructor
                  · rintro ⟨k, ⟨hk1, _⟩, hlw, hxl, hc⟩; exact ⟨hlw, hxl, by omega⟩
                  · rintro ⟨hlw, hxl, hgt⟩
                    have := T.rank_leaf l (mem_wordsOfLen.mp hlw)
                    exact ⟨(T.f l).card, ⟨by omega, this.2⟩, hlw, hxl, rfl⟩
          · intro k hk hnot; simp only [mem_Icc] at hk hnot
            rw [hzero k (mem_Icc.mpr hk) (by omega)]; simp
      refine hbound_k.trans ?_
      have h2j_pos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      have hUeq : wwG q lam pol r j / (((q + r).choose j : ℕ) : ℚ) = UUG q lam pol r (j + 1) / (2 : ℚ) ^ j := by
        unfold UUG UvalG wwG; simp only [Nat.add_sub_cancel]; field_simp
      have hVeq : wwG q lam pol r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ) = VVG q lam pol r (j + 1) / (2 : ℚ) ^ j := by
        unfold VVG VvalG wwG; simp only [Nat.add_sub_cancel]; field_simp
      have hU_nn : 0 ≤ UUG q lam pol r (j + 1) := by
        unfold UUG UvalG; exact div_nonneg (mul_nonneg (by positivity) (hw _)) (by positivity)
      rw [hUeq, hVeq]
      have hS₁_le : S₁ ≤ shiftedAtG T.f j :=
        card_le_card fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.2⟩
      have hS_sum : S₀ + S₁ ≤ 2 ^ j := by
        have hdisj : Disjoint ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j))
            ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ j < (T.f l).card)) := by
          rw [disjoint_left]; intro l h1 h2
          have c1 := (mem_filter.mp h1).2.2; have c2 := (mem_filter.mp h2).2.2; omega
        rw [← card_union_of_disjoint hdisj, ← card_wordsOfLen j]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have hsub_eq : r + 2 - (j + 1) = r + 1 - j := by omega
      rw [hsub_eq]
      split_ifs with hgt
      · obtain ⟨l₀, hl₀, hxl₀⟩ := havoid_x j hj.1 (by omega)
        have hS_sum_av : S₀ + S₁ ≤ 2 ^ j - 1 := by
          have hdisj : Disjoint ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j))
              ((wordsOfLen j).filter (fun l => x ∈ T.f l ∧ j < (T.f l).card)) := by
            rw [disjoint_left]; intro l h1 h2
            have c1 := (mem_filter.mp h1).2.2; have c2 := (mem_filter.mp h2).2.2; omega
          have hss : (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ (T.f l).card = j) ∪
              (wordsOfLen j).filter (fun l => x ∈ T.f l ∧ j < (T.f l).card) ⊆
              (wordsOfLen j).erase l₀ := by
            intro l hl
            rcases mem_union.mp hl with h1 | h2
            · rcases mem_filter.mp h1 with ⟨hlw, hxl, _⟩
              exact mem_erase.mpr ⟨fun heq => hxl₀ (heq ▸ hxl), hlw⟩
            · rcases mem_filter.mp h2 with ⟨hlw, hxl, _⟩
              exact mem_erase.mpr ⟨fun heq => hxl₀ (heq ▸ hxl), hlw⟩
          have := card_le_card hss
          rw [card_union_of_disjoint hdisj, card_erase_of_mem hl₀, card_wordsOfLen j] at this
          exact this
        have hS₀Q : (S₀ : ℚ) ≤ (2 : ℚ) ^ j - 1 - (S₁ : ℚ) := by
          have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
          have h2 : ((S₀ + S₁ : ℕ) : ℚ) ≤ ((2 ^ j - 1 : ℕ) : ℚ) := by exact_mod_cast hS_sum_av
          rw [Nat.cast_add, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h2
          linarith
        have hS₁Q : (S₁ : ℚ) / (2 : ℚ) ^ j ≤ zzG q lam pol r K (r + 1 - j) := by
          rw [div_le_iff₀ h2j_pos]
          calc (S₁ : ℚ) ≤ (shiftedAtG T.f j : ℚ) := by exact_mod_cast hS₁_le
            _ ≤ (2 : ℚ) ^ j * zzG q lam pol r K (r + 1 - j) := hshift j hj.1 hj.2
            _ = zzG q lam pol r K (r + 1 - j) * (2 : ℚ) ^ j := mul_comm _ _
        have hS₁_div_nn : 0 ≤ (S₁ : ℚ) / (2 : ℚ) ^ j := by positivity
        calc UUG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₀ : ℚ) + VVG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ)
            ≤ UUG q lam pol r (j + 1) / (2 : ℚ) ^ j * ((2 : ℚ) ^ j - 1 - (S₁ : ℚ)) +
                VVG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ) := by gcongr
          _ = (1 - ((2 : ℚ) ^ j)⁻¹) * UUG q lam pol r (j + 1) +
                ((S₁ : ℚ) / (2 : ℚ) ^ j) * (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) := by
              field_simp; ring
          _ ≤ (1 - ((2 : ℚ) ^ j)⁻¹) * UUG q lam pol r (j + 1) +
                ((S₁ : ℚ) / (2 : ℚ) ^ j) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0 := by
              gcongr; exact le_max_left _ _
          _ ≤ (1 - ((2 : ℚ) ^ j)⁻¹) * UUG q lam pol r (j + 1) +
                zzG q lam pol r K (r + 1 - j) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0 := by
              gcongr
      · have hS₀Q : (S₀ : ℚ) ≤ (2 : ℚ) ^ j - (S₁ : ℚ) := by
          have : (S₀ : ℚ) + (S₁ : ℚ) ≤ (2 : ℚ) ^ j := by exact_mod_cast hS_sum
          linarith
        have hS₁Q : (S₁ : ℚ) / (2 : ℚ) ^ j ≤ zzG q lam pol r K (r + 1 - j) := by
          rw [div_le_iff₀ h2j_pos]
          calc (S₁ : ℚ) ≤ (shiftedAtG T.f j : ℚ) := by exact_mod_cast hS₁_le
            _ ≤ (2 : ℚ) ^ j * zzG q lam pol r K (r + 1 - j) := hshift j hj.1 hj.2
            _ = zzG q lam pol r K (r + 1 - j) * (2 : ℚ) ^ j := mul_comm _ _
        have hS₁_div_nn : 0 ≤ (S₁ : ℚ) / (2 : ℚ) ^ j := by positivity
        calc UUG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₀ : ℚ) + VVG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ)
            ≤ UUG q lam pol r (j + 1) / (2 : ℚ) ^ j * ((2 : ℚ) ^ j - (S₁ : ℚ)) +
                VVG q lam pol r (j + 1) / (2 : ℚ) ^ j * (S₁ : ℚ) := by gcongr
          _ = 1 * UUG q lam pol r (j + 1) + ((S₁ : ℚ) / (2 : ℚ) ^ j) * (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) := by
              field_simp; ring
          _ ≤ 1 * UUG q lam pol r (j + 1) + ((S₁ : ℚ) / (2 : ℚ) ^ j) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0 := by
              gcongr; exact le_max_left _ _
          _ ≤ 1 * UUG q lam pol r (j + 1) + zzG q lam pol r K (r + 1 - j) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0 := by
              gcongr
    calc ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase x) (sliceIn x L) k
        ≤ ∑ j ∈ Finset.Icc 1 r,
            ((if K < r + 2 - (j + 1) then 1 - ((2 : ℚ) ^ j)⁻¹ else 1) * UUG q lam pol r (j + 1) +
              zzG q lam pol r K (r + 2 - (j + 1)) * max (VVG q lam pol r (j + 1) - UUG q lam pol r (j + 1)) 0) :=
          hle1.trans (hswap ▸ sum_le_sum hterm)
      _ = TTG q lam pol r K := by
          unfold TTG TvalG
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro i hi; simp only [mem_Icc] at hi
            exact ⟨i - 1, by simp only [mem_Icc]; omega, by omega⟩
          · intro j _; simp [UUG, VVG, zzG]
  linarith

lemma sum_RvalG_union_lifted_le {q d R r : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ R, 0 ≤ bbG q lam pol k) (hrR : r ≤ R) (hrd : r + 1 ≤ d)
    {U : Finset α} {B : Finset (Finset α)} {x : α}
    (hU : U.card = q + r + 1)
    (T : ValidTreeG r (U.erase x) (sliceIn x B))
    (hshift : ∀ j, 1 ≤ j → j ≤ r → (shiftedAtG T.f j : ℚ) ≤ (2 : ℚ) ^ j * ffG q lam pol r (r + 1 - j)) :
    ∑ y ∈ U.erase x, RvalG q lam pol r U (B ∪ liftedLabels r x T.f) y ≤
      (∑ y ∈ U.erase x, RvalG q lam pol r U B y) + (q + r + 1 : ℚ) * CCG q lam pol r := by
  let L := liftedLabels r x T.f
  have hw := (nonneg_aaG_wwG hs hlam hb r hrR).2
  have hstep1 : ∑ y ∈ U.erase x, RvalG q lam pol r U (B ∪ L) y ≤
      (∑ y ∈ U.erase x, RvalG q lam pol r U B y) +
        ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase y) (sliceIn y L) k := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    have hyx : y ≠ x := (mem_erase.mp hy).1
    have hyL : ({y} : Finset α) ∉ L := by
      intro h; rcases mem_image.mp h with ⟨l, _, heq⟩
      exact hyx (mem_singleton.mp (heq ▸ mem_insert_self x (T.f l))).symm
    have hsing : (if ({y} : Finset α) ∈ B ∪ L then (1 : ℚ) else 0) =
        if ({y} : Finset α) ∈ B then 1 else 0 := by simp [hyL]
    unfold RvalG PvalG; rw [hsing, add_assoc]; gcongr
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [sliceIn_union]
    have := mul_le_mul_of_nonneg_left (p_union_le (U.erase y) (sliceIn y B) (sliceIn y L) k) (hw k)
    linarith
  have hstep2 : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase y) (sliceIn y L) k ≤
      (q + r + 1 : ℚ) * CCG q lam pol r := by
    have hle1 : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase y) (sliceIn y L) k ≤
        ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
      refine sum_le_sum fun y hy => sum_le_sum fun k hk => ?_
      have hyU : y ∈ U := (mem_erase.mp hy).2
      have hyx : y ≠ x := (mem_erase.mp hy).1
      have hUy : (U.erase y).card = q + r := by rw [card_erase_of_mem hyU]; omega
      unfold p; rw [hUy, mul_div_assoc', mul_comm (wwG q lam pol r k), ← mul_div_assoc', mul_comm _ (wwG q lam pol r k / _)]
      have hcntQ : (cnt (U.erase y) (sliceIn y L) k : ℚ) ≤
          ∑ j ∈ Finset.Icc 1 r, (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) := by
        exact_mod_cast cnt_sliceIn_liftedG_le hyU hyx T (mem_Icc.mp hk).1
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
          intro y _; rw [← card_filter, filter_filter]; congr 1; ext l; simp only [mem_filter]; tauto
        rw [sum_congr rfl h1, sum_comm]
        have h2 : ∀ l ∈ (wordsOfLen j).filter (fun l => (T.f l).card = k),
            ∑ y ∈ U.erase x, (if y ∈ T.f l then 1 else 0) = k := by
          intro l hl
          rcases mem_filter.mp hl with ⟨hlw, hcard⟩
          have hsub : T.f l ⊆ U.erase x := T.subset_U l (by rw [mem_wordsOfLen.mp hlw]; exact (mem_Icc.mp hj).2)
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, hcard]
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    have hswap : ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4),
          (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
        ∑ j ∈ Finset.Icc 1 r,
          ∑ k ∈ Finset.Icc 1 (r + 4),
            (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
      rw [sum_comm]
      have h1 : ∀ k ∈ Finset.Icc 1 (r + 4),
          ∑ y ∈ U.erase x, (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            ∑ j ∈ Finset.Icc 1 r,
              (((wordsOfLen j).filter (fun l => y ∈ T.f l ∧ (T.f l).card = k)).card : ℚ) =
          ∑ j ∈ Finset.Icc 1 r,
            (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
              (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
        intro k _; rw [← mul_sum, sum_comm, mul_sum]
        refine sum_congr rfl fun j hj => ?_; rw [hcount_y j hj k]; ring
      rw [sum_congr rfl h1, sum_comm]
    have hterm : ∀ j ∈ Finset.Icc 1 r,
        ∑ k ∈ Finset.Icc 1 (r + 4),
          (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) ≤
        (j : ℚ) * UUG q lam pol r (j + 1) +
          ffG q lam pol r (r + 2 - (j + 1)) *
            max (((j + 1 : ℕ) : ℚ) * VVG q lam pol r (j + 1) - (j : ℚ) * UUG q lam pol r (j + 1)) 0 := by
      intro j hj
      simp only [mem_Icc] at hj
      let S₀ := ((wordsOfLen j).filter (fun l => (T.f l).card = j)).card
      let S₁ := shiftedAtG T.f j
      have hbound_k : ∑ k ∈ Finset.Icc 1 (r + 4),
          (k : ℚ) * (wwG q lam pol r k / (((q + r).choose k : ℕ) : ℚ)) *
            (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) ≤
          (j : ℚ) * (wwG q lam pol r j / (((q + r).choose j : ℕ) : ℚ)) * (S₀ : ℚ) +
          ((j + 1 : ℕ) : ℚ) * (wwG q lam pol r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
        by_cases hjr : j < r
        · have hzero : ∀ k ∈ Finset.Icc 1 (r + 4), k ≠ j → k ≠ j + 1 →
              ((wordsOfLen j).filter (fun l => (T.f l).card = k)).card = 0 := by
            intro k _ h1 h2
            rw [card_eq_zero, filter_eq_empty_iff]
            intro l hl hc
            have hl_len : l.length = j := mem_wordsOfLen.mp hl
            rcases T.rank_int l (by omega) with h | h <;> omega
          have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.Icc 1 (r + 4) := by
            intro k hk; simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp only [mem_Icc] <;> omega
          rw [← sum_subset hsub]
          · rw [sum_pair (by omega : j ≠ j + 1)]
            have hS1eq : ((wordsOfLen j).filter (fun l => (T.f l).card = j + 1)).card = S₁ := by
              congr 1; ext l; simp only [mem_filter]
              refine and_congr_right fun hlw => ?_
              have hl_len : l.length = j := mem_wordsOfLen.mp hlw
              rcases T.rank_int l (by omega) with hc | hc <;> omega
            rw [hS1eq]
          · intro k hk hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
            rw [hzero k hk hnot.1 hnot.2]; simp
        · have hjeq : j = r := by omega
          subst hjeq
          have hzero : ∀ k ∈ Finset.Icc 1 (j + 4), k < j →
              ((wordsOfLen j).filter (fun l => (T.f l).card = k)).card = 0 := by
            intro k _ hlt
            rw [card_eq_zero, filter_eq_empty_iff]
            intro l hl hc
            have := T.rank_leaf l (mem_wordsOfLen.mp hl); omega
          have hsub : Finset.Icc j (j + 4) ⊆ Finset.Icc 1 (j + 4) := by
            intro k hk; simp only [mem_Icc] at hk ⊢; omega
          rw [← sum_subset hsub]
          · have hsplit : Finset.Icc j (j + 4) = insert j (Finset.Icc (j + 1) (j + 4)) := by
              ext k; simp only [mem_Icc, mem_insert]; omega
            rw [hsplit, sum_insert (by simp only [mem_Icc]; omega)]
            gcongr
            calc ∑ k ∈ Finset.Icc (j + 1) (j + 4),
                  (k : ℚ) * (wwG q lam pol j k / (((q + j).choose k : ℕ) : ℚ)) *
                    (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ)
                ≤ ∑ k ∈ Finset.Icc (j + 1) (j + 4),
                    ((j + 1 : ℕ) : ℚ) * (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) *
                      (((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℚ) := by
                  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                    (leaf_charge_sum_le hq hj.1 hrd hlam k hk) (by positivity)
              _ = ((j + 1 : ℕ) : ℚ) * (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) *
                    ((∑ k ∈ Finset.Icc (j + 1) (j + 4),
                      ((wordsOfLen j).filter (fun l => (T.f l).card = k)).card : ℕ) : ℚ) := by
                  rw [← mul_sum, Nat.cast_sum]
              _ = ((j + 1 : ℕ) : ℚ) * (wwG q lam pol j (j + 1) / (((q + j).choose (j + 1) : ℕ) : ℚ)) * (S₁ : ℚ) := by
                  congr 2
                  have hdisj : Set.PairwiseDisjoint (Finset.Icc (j + 1) (j + 4) : Set ℕ)
                      (fun k => (wordsOfLen j).filter (fun l => (T.f l).card = k)) := by
                    intro k₁ _ k₂ _ hne; rw [Function.onFun, disjoint_left]; intro l h1 h2
                    have c1 := (mem_filter.mp h1).2; have c2 := (mem_filter.mp h2).2; omega
                  rw [← card_biUnion hdisj]
                  congr 1; ext l; simp only [mem_biUnion, mem_Icc, mem_filter]
                  constructor
                  · rintro ⟨k, ⟨hk1, _⟩, hlw, hc⟩; exact ⟨hlw, by omega⟩
                  · rintro ⟨hlw, hgt⟩
                    have := T.rank_leaf l (mem_wordsOfLen.mp hlw)
                    exact ⟨(T.f l).card, ⟨by omega, this.2⟩, hlw, rfl⟩
          · intro k hk hnot; simp only [mem_Icc] at hk hnot
            rw [hzero k (mem_Icc.mpr hk) (by omega)]; simp
      refine hbound_k.trans ?_
      have h2j_pos : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
      have hUeq : wwG q lam pol r j / (((q + r).choose j : ℕ) : ℚ) = UUG q lam pol r (j + 1) / (2 : ℚ) ^ j := by
        unfold UUG UvalG wwG; simp only [Nat.add_sub_cancel]; field_simp
      have hVeq : wwG q lam pol r (j + 1) / (((q + r).choose (j + 1) : ℕ) : ℚ) = VVG q lam pol r (j + 1) / (2 : ℚ) ^ j := by
        unfold VVG VvalG wwG; simp only [Nat.add_sub_cancel]; field_simp
      rw [hUeq, hVeq]
      have hS_sum : S₀ + S₁ = 2 ^ j := by
        have hdisj : Disjoint ((wordsOfLen j).filter (fun l => (T.f l).card = j))
            ((wordsOfLen j).filter (fun l => j < (T.f l).card)) := by
          rw [disjoint_left]; intro l h1 h2
          have c1 := (mem_filter.mp h1).2; have c2 := (mem_filter.mp h2).2; omega
        have hunion : (wordsOfLen j).filter (fun l => (T.f l).card = j) ∪
            (wordsOfLen j).filter (fun l => j < (T.f l).card) = wordsOfLen j := by
          ext l; simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hl
            have hlen := mem_wordsOfLen.mp hl
            by_cases hjr : j < r
            · rcases T.rank_int l (by omega) with h | h
              · left; exact ⟨hl, by omega⟩
              · right; exact ⟨hl, by omega⟩
            · have := T.rank_leaf l (by omega)
              by_cases hc : (T.f l).card = j
              · left; exact ⟨hl, hc⟩
              · right; exact ⟨hl, by omega⟩
        change ((wordsOfLen j).filter (fun l => (T.f l).card = j)).card +
          ((wordsOfLen j).filter (fun l => j < (T.f l).card)).card = 2 ^ j
        rw [← card_union_of_disjoint hdisj, hunion, card_wordsOfLen]
      have hS₀Q : (S₀ : ℚ) = (2 : ℚ) ^ j - (S₁ : ℚ) := by
        have : (S₀ : ℚ) + (S₁ : ℚ) = (2 : ℚ) ^ j := by exact_mod_cast hS_sum
        linarith
      have hsub_eq : r + 2 - (j + 1) = r + 1 - j := by omega
      rw [hsub_eq]
      have hS₁Q : (S₁ : ℚ) / (2 : ℚ) ^ j ≤ ffG q lam pol r (r + 1 - j) := by
        rw [div_le_iff₀ h2j_pos]
        calc (S₁ : ℚ) ≤ (2 : ℚ) ^ j * ffG q lam pol r (r + 1 - j) := hshift j hj.1 hj.2
          _ = ffG q lam pol r (r + 1 - j) * (2 : ℚ) ^ j := mul_comm _ _
      have hS₁_div_nn : 0 ≤ (S₁ : ℚ) / (2 : ℚ) ^ j := by positivity
      calc (j : ℚ) * (UUG q lam pol r (j + 1) / (2 : ℚ) ^ j) * (S₀ : ℚ) +
            ((j + 1 : ℕ) : ℚ) * (VVG q lam pol r (j + 1) / (2 : ℚ) ^ j) * (S₁ : ℚ)
          = (j : ℚ) * UUG q lam pol r (j + 1) +
            ((S₁ : ℚ) / (2 : ℚ) ^ j) * (((j + 1 : ℕ) : ℚ) * VVG q lam pol r (j + 1) - (j : ℚ) * UUG q lam pol r (j + 1)) := by
            rw [hS₀Q]; field_simp; ring
        _ ≤ (j : ℚ) * UUG q lam pol r (j + 1) +
            ((S₁ : ℚ) / (2 : ℚ) ^ j) * max (((j + 1 : ℕ) : ℚ) * VVG q lam pol r (j + 1) - (j : ℚ) * UUG q lam pol r (j + 1)) 0 := by
            gcongr; exact le_max_left _ _
        _ ≤ (j : ℚ) * UUG q lam pol r (j + 1) +
            ffG q lam pol r (r + 1 - j) * max (((j + 1 : ℕ) : ℚ) * VVG q lam pol r (j + 1) - (j : ℚ) * UUG q lam pol r (j + 1)) 0 := by
            gcongr
    have hpos_n : (q + r + 1 : ℚ) ≠ 0 := by positivity
    calc ∑ y ∈ U.erase x, ∑ k ∈ Finset.Icc 1 (r + 4), wwG q lam pol r k * p (U.erase y) (sliceIn y L) k
        ≤ ∑ j ∈ Finset.Icc 1 r,
            ((j : ℚ) * UUG q lam pol r (j + 1) +
              ffG q lam pol r (r + 2 - (j + 1)) *
                max (((j + 1 : ℕ) : ℚ) * VVG q lam pol r (j + 1) - (j : ℚ) * UUG q lam pol r (j + 1)) 0) :=
          hle1.trans (hswap ▸ sum_le_sum hterm)
      _ = (q + r + 1 : ℚ) * CCG q lam pol r := by
          unfold CCG CvalG
          rw [← mul_assoc, mul_inv_cancel₀ hpos_n, one_mul]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_Icc] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro i hi; simp only [mem_Icc] at hi
            exact ⟨i - 1, by simp only [mem_Icc]; omega, by omega⟩
          · intro j _; simp [UUG, VVG, ffG]
  linarith

/-! ### Main General Induction (Section 5, J = 4, K ∈ {1, 2, 3}) -/

structure OrdTreeG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (r : ℕ) (U : Finset α) (B : Finset (Finset α))
    extends ValidTreeG r U B where
  shift_le : ∀ j, 1 ≤ j → j ≤ r → (shiftedAtG f j : ℚ) ≤ (2 : ℚ) ^ j * ffG q lam pol r (r + 1 - j)

structure ResTreeG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (K r : ℕ) (x : α) (U : Finset α) (B : Finset (Finset α))
    extends ValidTreeG r U B where
  avoid_x : ∀ j, 1 ≤ j → j + K ≤ r → ∃ l ∈ wordsOfLen j, x ∉ f l
  shift_le : ∀ j, 1 ≤ j → j ≤ r → (shiftedAtG f j : ℚ) ≤ (2 : ℚ) ^ j * zzG q lam pol r K (r + 1 - j)

lemma recursion_calls_G {q d : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hd : 3 ≤ d) (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ d, 0 < bbG q lam pol k) :
    ∀ r ≤ d,
      (∀ K, 1 ≤ K → K ≤ 3 → K ≤ r → ∀ (U : Finset α) (B : Finset (Finset α)) (x : α),
        U.card = q + r → x ∈ U → DvalG q lam pol K r U B x < aaG q lam pol r K →
        Nonempty (ResTreeG q lam pol K r x U B)) ∧
      (∀ (U : Finset α) (B : Finset (Finset α)),
        U.card = q + r → PvalG q lam pol r U B < bbG q lam pol r →
        Nonempty (OrdTreeG q lam pol r U B)) := by
  have hb0 : ∀ k ≤ d, 0 ≤ bbG q lam pol k := fun k hk => (hb k hk).le
  have hLpos : 0 < lamSum lam := hlam.sum_pos
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨fun K hK1 _ hK0 => by omega, fun U B _ _ => ?_⟩
    exact ⟨{
      f := fun _ => ∅
      root_empty := rfl
      subset_U := fun _ _ => empty_subset U
      inj := fun l₁ l₂ h₁ h₂ _ => by
        rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₁),
            List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h₂)]
      mono := fun _ _ hl => absurd hl (Nat.not_lt_zero _)
      avoid := fun l hl hne => absurd (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)) hne
      rank_int := fun _ hl => absurd hl (Nat.not_lt_zero _)
      rank_leaf := fun l hl => by simp
      shift_le := fun j h1 h2 => by omega
    }⟩
  | succ r ih =>
    intro hr
    obtain ⟨ihRes, ihOrd⟩ := ih (by omega)
    have stepRes : ∀ K, 1 ≤ K → K ≤ 3 → K ≤ r + 1 →
        ∀ (U : Finset α) (B : Finset (Finset α)) (x : α),
        U.card = q + (r + 1) → x ∈ U → DvalG q lam pol K (r + 1) U B x < aaG q lam pol (r + 1) K →
        Nonempty (ResTreeG q lam pol K (r + 1) x U B) := by
      intro K hK1 hK3 hKr U B x hU hxU hD
      have hD_nn : 0 ≤ DvalG q lam pol K (r + 1) U B x := DvalG_nonneg hs hlam hb0 hr U B x
      have ha_pos : 0 < aaG q lam pol (r + 1) K := hD_nn.trans_lt hD
      by_cases hbase : r + 1 = K
      · -- Terminal base case r + 1 = K ∈ {1, 2, 3}
        interval_cases K
        · -- K = 1, r + 1 = 1 (so r = 0)
          have hr0 : r = 0 := by omega
          subst hr0
          have ha1 : aaG q lam pol 1 1 = lamSum lam := by simp [aaG_succ, aNextG]
          rw [ha1] at hD
          unfold DvalG RvalG PvalG at hD
          simp only [bbG_zero, one_mul, Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), sum_empty, add_zero] at hD
          have hP_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 (0 + 4), wwG q lam pol 0 i * p (U.erase x) (sliceIn x B) i :=
            sum_nonneg fun i _ => mul_nonneg ((nonneg_aaG_wwG hs hlam hb0 0 (by omega)).2 i) (p_nonneg _ _ _)
          have hxB : ({x} : Finset α) ∉ B := by
            intro hmem; rw [if_pos hmem] at hD
            have hL1 : lamSum lam ≤ 1 := hlam.sum_le_one
            linarith
          rw [if_neg hxB, zero_add] at hD
          have hsum_lam : ∑ i ∈ Finset.Icc 1 4, lam i * p (U.erase x) (sliceIn x B) i < ∑ i ∈ Finset.Icc 1 4, lam i := by
            have hrew : ∑ i ∈ Finset.Icc 1 (0 + 4), wwG q lam pol 0 i * p (U.erase x) (sliceIn x B) i =
                ∑ i ∈ Finset.Icc 1 4, lam i * p (U.erase x) (sliceIn x B) i :=
              sum_congr rfl fun i hi => by rw [wwG_zero, if_neg (by simp only [mem_Icc] at hi; omega)]
            rw [← hrew]; exact hD
          have hex_j : ∃ j ∈ Finset.Icc 1 4, p (U.erase x) (sliceIn x B) j < 1 := by
            by_contra! hall
            have hge : ∑ i ∈ Finset.Icc 1 4, lam i ≤ ∑ i ∈ Finset.Icc 1 4, lam i * p (U.erase x) (sliceIn x B) i := by
              refine sum_le_sum fun i hi => ?_
              have h1 := hall i hi
              have h2 := hlam.nonneg i
              nlinarith
            linarith
          obtain ⟨j, hj, hp_lt⟩ := hex_j
          simp only [mem_Icc] at hj
          have hUx_card : (U.erase x).card = q := by rw [card_erase_of_mem hxU]; omega
          have hcnt_lt : cnt (U.erase x) (sliceIn x B) j < ((U.erase x).powersetCard j).card := by
            rw [card_powersetCard]
            unfold p at hp_lt
            have hpos : (0 : ℚ) < (((U.erase x).card.choose j : ℕ) : ℚ) := by
              rw [hUx_card]; exact_mod_cast Nat.choose_pos (by omega : j ≤ q)
            rw [div_lt_one hpos] at hp_lt
            exact_mod_cast hp_lt
          have hne_sdiff : ((U.erase x).powersetCard j \ sliceIn x B).Nonempty := by
            rw [← card_pos]
            have hadd := card_inter_add_card_sdiff ((U.erase x).powersetCard j) (sliceIn x B)
            unfold cnt at hcnt_lt
            rw [inter_comm] at hcnt_lt
            omega
          obtain ⟨S₀, hS₀⟩ := hne_sdiff
          rcases mem_sdiff.mp hS₀ with ⟨hS₀p, hS₀not⟩
          rcases mem_powersetCard.mp hS₀p with ⟨hS₀sub, hS₀card⟩
          have hxS₀ : x ∉ S₀ := fun h => (mem_erase.mp (hS₀sub h)).1 rfl
          have hS₀ne : S₀ ≠ ∅ := fun h => by rw [h, card_empty] at hS₀card; omega
          have hins_notB : insert x S₀ ∉ B := fun h => hS₀not ((mem_sliceIn hxS₀).mpr h)
          have hins_ne : insert x S₀ ≠ {x} := fun h => by
            have := congrArg Finset.card h
            rw [card_insert_of_notMem hxS₀, card_singleton, hS₀card] at this; omega
          refine ⟨{
            f := fun l => match l with
              | [] => ∅
              | [false] => {x}
              | [true] => insert x S₀
              | _ => ∅
            root_empty := rfl
            subset_U := by
              intro l hl; cases l with
              | nil => exact empty_subset U
              | cons b t =>
                have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                subst ht; cases b
                · exact singleton_subset_iff.mpr hxU
                · exact insert_subset hxU (hS₀sub.trans (erase_subset x U))
            inj := by
              intro l₁ l₂ hl₁ hl₂ heq
              have hcase : ∀ l : List Bool, l.length ≤ 1 → l = [] ∨ l = [false] ∨ l = [true] := by
                intro l hl; cases l with
                | nil => exact .inl rfl
                | cons b t =>
                  have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                  subst ht; cases b <;> [exact .inr (.inl rfl); exact .inr (.inr rfl)]
              rcases hcase l₁ hl₁ with rfl | rfl | rfl <;> rcases hcase l₂ hl₂ with rfl | rfl | rfl
              · rfl
              · exact absurd heq.symm (singleton_ne_empty x)
              · exact absurd heq.symm (insert_ne_empty x S₀)
              · exact absurd heq (singleton_ne_empty x)
              · rfl
              · exact absurd heq.symm hins_ne
              · exact absurd heq (insert_ne_empty x S₀)
              · exact absurd heq hins_ne
              · rfl
            mono := by
              intro l b hl
              have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hl0; cases b
              · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, (singleton_ne_empty x).symm⟩
              · exact Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset _, (insert_ne_empty x S₀).symm⟩
            avoid := by
              intro l hl hne0; cases l with
              | nil => exact absurd rfl hne0
              | cons b t =>
                have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                subst ht; cases b <;> [exact hxB; exact hins_notB]
            rank_int := by
              intro l hl
              have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hl0; left; simp
            rank_leaf := by
              intro l hl; cases l with
              | nil => simp at hl
              | cons b t =>
                have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
                subst ht; cases b
                · simp
                · rw [card_insert_of_notMem hxS₀, hS₀card]; omega
            avoid_x := fun j h1 h2 => by omega
            shift_le := fun j h1 h2 => by
              have hj1 : j = 1 := by omega
              subst hj1
              have hsh : shiftedAtG (fun l => match l with | [] => ∅ | [false] => {x} | [true] => insert x S₀ | _ => ∅) 1 = 1 := by
                unfold shiftedAtG
                have hw1 : wordsOfLen 1 = {[false], [true]} := by decide
                rw [hw1, filter_insert, filter_singleton]
                have hf1 : ¬ (1 < ({x} : Finset α).card) := by simp
                have hf2 : 1 < (insert x S₀).card := by rw [card_insert_of_notMem hxS₀, hS₀card]; omega
                rw [if_neg hf1, if_pos hf2, card_singleton]
              rw [hsh]
              have hzz : zzG q lam pol 1 1 1 = 1 / 2 := by
                unfold zzG zValG HsumValG
                rw [if_pos ⟨le_rfl, by norm_num⟩, if_pos le_rfl]
                change ((2 : ℚ) ^ 1)⁻¹ * (uVal 1 + HbaseG q lam pol 1 1) = 1 / 2
                rw [HbaseG_eq_zero_of_le3 q lam pol (by omega), uVal]; norm_num
              rw [show 0 + 1 + 1 - 1 = 1 by omega, hzz]; norm_num
          }⟩
        · -- K = 2, r + 1 = 2 (so r = 1)
          have hr1 : r = 1 := by omega
          subst hr1
          have hs2 := hs 2 (by omega); have hs1 := hs 1 (by omega)
          have ha2_eq : aaG q lam pol 2 2 = sVal q 2 * min (lamSum lam) (wwG q lam pol 1 1 / sVal q 1) := by
            simp [aaG_succ, aNextG, wwG]
          have hratio_pos : 0 < aaG q lam pol 2 2 / sVal q 2 := div_pos ha_pos hs2
          have hmul_le : ∀ i ∈ Finset.Icc 1 (2 + 3), (aaG q lam pol 2 2 / sVal q 2) * wAux q lam 2 i ≤ wwG q lam pol 1 i := by
            intro i hi
            have hmin : aaG q lam pol 2 2 / sVal q 2 = min (lamSum lam) (wwG q lam pol 1 1 / sVal q 1) := by
              rw [ha2_eq, mul_div_cancel_left₀ _ hs2.ne']
            simp only [mem_Icc] at hi
            by_cases hi1 : i = 1
            · subst hi1
              unfold wAux; rw [if_pos (by omega), show 2 - 1 = 1 by omega]
              have hle : aaG q lam pol 2 2 / sVal q 2 ≤ wwG q lam pol 1 1 / sVal q 1 := hmin ▸ min_le_right _ _
              exact (le_div_iff₀ hs1).mp hle
            · unfold wAux; rw [if_neg (by omega), if_pos (by omega)]
              have hle : aaG q lam pol 2 2 / sVal q 2 ≤ lamSum lam := hmin ▸ min_le_left _ _
              have hw_eq : wwG q lam pol 1 i = lam (i - 1) := by
                have := wwG_tail_eq q lam pol 1 (i - 1)
                rw [show 1 + (i - 1) = i by omega, if_neg (by omega)] at this; exact this
              rw [hw_eq, show i + 1 - 2 = i - 1 by omega]
              calc (aaG q lam pol 2 2 / sVal q 2) * (lam (i - 1) / lamSum lam)
                  ≤ lamSum lam * (lam (i - 1) / lamSum lam) :=
                    mul_le_mul_of_nonneg_right hle (div_nonneg (hlam.nonneg _) hLpos.le)
                _ = lam (i - 1) := mul_div_cancel₀ _ hLpos.ne'
          have hP_lt : PvalG q lam pol 1 (U.erase x) (sliceIn x B) < aaG q lam pol 2 2 := by
            unfold DvalG RvalG at hD
            have h1 : 0 ≤ bbG q lam pol 1 * (if ({x} : Finset α) ∈ B then 1 else 0) := by
              split_ifs <;> [simpa using hb0 1 (by omega); simp]
            have h2 : 0 ≤ ∑ i ∈ Finset.Icc 1 1, aaG q lam pol (1 + 1 - i) 2 * p (U.erase x) B i :=
              sum_nonneg fun i hi => mul_nonneg ((nonneg_aaG_wwG hs hlam hb0 _ (by simp only [mem_Icc] at hi; omega)).1 2) (p_nonneg _ _ _)
            linarith
          have haux_lt : (∑ i ∈ Finset.Icc 1 (2 + 3), wAux q lam 2 i * p (U.erase x) (sliceIn x B) i) < sVal q 2 := by
            have hscaled : (aaG q lam pol 2 2 / sVal q 2) *
                (∑ i ∈ Finset.Icc 1 (2 + 3), wAux q lam 2 i * p (U.erase x) (sliceIn x B) i) < aaG q lam pol 2 2 := by
              calc (aaG q lam pol 2 2 / sVal q 2) * ∑ i ∈ Finset.Icc 1 (2 + 3), wAux q lam 2 i * p (U.erase x) (sliceIn x B) i
                  = ∑ i ∈ Finset.Icc 1 (2 + 3), ((aaG q lam pol 2 2 / sVal q 2) * wAux q lam 2 i) * p (U.erase x) (sliceIn x B) i := by
                    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
                _ ≤ ∑ i ∈ Finset.Icc 1 (2 + 3), wwG q lam pol 1 i * p (U.erase x) (sliceIn x B) i :=
                    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmul_le i hi) (p_nonneg _ _ _)
                _ < aaG q lam pol 2 2 := hP_lt
            have hlt2 : (aaG q lam pol 2 2 / sVal q 2) *
                (∑ i ∈ Finset.Icc 1 (2 + 3), wAux q lam 2 i * p (U.erase x) (sliceIn x B) i) <
                (aaG q lam pol 2 2 / sVal q 2) * sVal q 2 := by rwa [div_mul_cancel₀ _ hs2.ne']
            exact lt_of_mul_lt_mul_left hlt2 hratio_pos.le
          obtain ⟨T', hT'_int, hT'_leaf⟩ := auxTreeG_exists hq hd hs hlam 2 (by omega) (by omega)
            (by rw [card_erase_of_mem hxU]; omega) haux_lt
          refine ⟨{
            toValidTreeG := adjoinNonrootG hxU T' hT'_int hT'_leaf
            avoid_x := fun j h1 h2 => by omega
            shift_le := fun j h1 h2 => by
              have hle : shiftedAtG (adjoinNonrootG hxU T' hT'_int hT'_leaf).f j ≤ 2 ^ j := by
                unfold shiftedAtG
                exact (card_filter_le _ _).trans (le_of_eq (card_wordsOfLen j))
              have hzz : zzG q lam pol 2 2 (3 - j) = 1 := by
                unfold zzG zValG HsumValG
                rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
                change ((2 : ℚ) ^ 2)⁻¹ * (uVal 2 + HbaseG q lam pol 2 (3 - j)) = 1
                rw [HbaseG_eq_zero_of_le3 q lam pol (by omega), uVal]; norm_num
              rw [show 1 + 1 + 1 - j = 3 - j by omega, hzz, mul_one]
              exact_mod_cast hle
          }⟩
        · -- K = 3, r + 1 = 3 (so r = 2)
          have hr2 : r = 2 := by omega
          subst hr2
          have hs3 := hs 3 le_rfl; have hs2 := hs 2 (by omega); have hs1 := hs 1 (by omega)
          have ha3_eq : aaG q lam pol 3 3 =
              sVal q 3 * min (lamSum lam) (min (wwG q lam pol 2 1 / sVal q 2) (wwG q lam pol 2 2 / sVal q 1)) := by
            simp [aaG_succ, aNextG, wwG]
          have hratio_pos : 0 < aaG q lam pol 3 3 / sVal q 3 := div_pos ha_pos hs3
          have hmul_le : ∀ i ∈ Finset.Icc 1 (3 + 3), (aaG q lam pol 3 3 / sVal q 3) * wAux q lam 3 i ≤ wwG q lam pol 2 i := by
            intro i hi
            have hmin : aaG q lam pol 3 3 / sVal q 3 =
                min (lamSum lam) (min (wwG q lam pol 2 1 / sVal q 2) (wwG q lam pol 2 2 / sVal q 1)) := by
              rw [ha3_eq, mul_div_cancel_left₀ _ hs3.ne']
            simp only [mem_Icc] at hi
            by_cases hi1 : i = 1
            · subst hi1; unfold wAux; rw [if_pos (by omega), show 3 - 1 = 2 by omega]
              have hle : aaG q lam pol 3 3 / sVal q 3 ≤ wwG q lam pol 2 1 / sVal q 2 :=
                hmin ▸ (min_le_right _ _).trans (min_le_left _ _)
              exact (le_div_iff₀ hs2).mp hle
            · by_cases hi2 : i = 2
              · subst hi2; unfold wAux; rw [if_pos (by omega), show 3 - 2 = 1 by omega]
                have hle : aaG q lam pol 3 3 / sVal q 3 ≤ wwG q lam pol 2 2 / sVal q 1 :=
                  hmin ▸ (min_le_right _ _).trans (min_le_right _ _)
                exact (le_div_iff₀ hs1).mp hle
              · unfold wAux; rw [if_neg (by omega), if_pos (by omega)]
                have hle : aaG q lam pol 3 3 / sVal q 3 ≤ lamSum lam := hmin ▸ min_le_left _ _
                have hw_eq : wwG q lam pol 2 i = lam (i - 2) := by
                  have := wwG_tail_eq q lam pol 2 (i - 2)
                  rw [show 2 + (i - 2) = i by omega, if_neg (by omega)] at this; exact this
                rw [hw_eq, show i + 1 - 3 = i - 2 by omega]
                calc (aaG q lam pol 3 3 / sVal q 3) * (lam (i - 2) / lamSum lam)
                    ≤ lamSum lam * (lam (i - 2) / lamSum lam) :=
                      mul_le_mul_of_nonneg_right hle (div_nonneg (hlam.nonneg _) hLpos.le)
                  _ = lam (i - 2) := mul_div_cancel₀ _ hLpos.ne'
          have hP_lt : PvalG q lam pol 2 (U.erase x) (sliceIn x B) < aaG q lam pol 3 3 := by
            unfold DvalG RvalG at hD
            have h1 : 0 ≤ bbG q lam pol 2 * (if ({x} : Finset α) ∈ B then 1 else 0) := by
              split_ifs <;> [simpa using hb0 2 (by omega); simp]
            have h2 : 0 ≤ ∑ i ∈ Finset.Icc 1 2, aaG q lam pol (2 + 1 - i) 3 * p (U.erase x) B i :=
              sum_nonneg fun i hi => mul_nonneg ((nonneg_aaG_wwG hs hlam hb0 _ (by simp only [mem_Icc] at hi; omega)).1 3) (p_nonneg _ _ _)
            linarith
          have haux_lt : (∑ i ∈ Finset.Icc 1 (3 + 3), wAux q lam 3 i * p (U.erase x) (sliceIn x B) i) < sVal q 3 := by
            have hscaled : (aaG q lam pol 3 3 / sVal q 3) *
                (∑ i ∈ Finset.Icc 1 (3 + 3), wAux q lam 3 i * p (U.erase x) (sliceIn x B) i) < aaG q lam pol 3 3 := by
              calc (aaG q lam pol 3 3 / sVal q 3) * ∑ i ∈ Finset.Icc 1 (3 + 3), wAux q lam 3 i * p (U.erase x) (sliceIn x B) i
                  = ∑ i ∈ Finset.Icc 1 (3 + 3), ((aaG q lam pol 3 3 / sVal q 3) * wAux q lam 3 i) * p (U.erase x) (sliceIn x B) i := by
                    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
                _ ≤ ∑ i ∈ Finset.Icc 1 (3 + 3), wwG q lam pol 2 i * p (U.erase x) (sliceIn x B) i :=
                    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmul_le i hi) (p_nonneg _ _ _)
                _ < aaG q lam pol 3 3 := hP_lt
            have hlt2 : (aaG q lam pol 3 3 / sVal q 3) *
                (∑ i ∈ Finset.Icc 1 (3 + 3), wAux q lam 3 i * p (U.erase x) (sliceIn x B) i) <
                (aaG q lam pol 3 3 / sVal q 3) * sVal q 3 := by rwa [div_mul_cancel₀ _ hs3.ne']
            exact lt_of_mul_lt_mul_left hlt2 hratio_pos.le
          obtain ⟨T', hT'_int, hT'_leaf⟩ := auxTreeG_exists hq hd hs hlam 3 (by omega) le_rfl
            (by rw [card_erase_of_mem hxU]; omega) haux_lt
          refine ⟨{
            toValidTreeG := adjoinNonrootG hxU T' hT'_int hT'_leaf
            avoid_x := fun j h1 h2 => by omega
            shift_le := fun j h1 h2 => by
              have hle : shiftedAtG (adjoinNonrootG hxU T' hT'_int hT'_leaf).f j ≤ 2 ^ j := by
                unfold shiftedAtG
                exact (card_filter_le _ _).trans (le_of_eq (card_wordsOfLen j))
              have hzz : zzG q lam pol 3 3 (4 - j) = 1 := by
                unfold zzG zValG HsumValG
                rw [if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
                change ((2 : ℚ) ^ 3)⁻¹ * (uVal 3 + HbaseG q lam pol 3 (4 - j)) = 1
                rw [HbaseG_eq_zero_of_le3 q lam pol (by omega), uVal]; norm_num
              rw [show 2 + 1 + 1 - j = 4 - j by omega, hzz, mul_one]
              exact_mod_cast hle
          }⟩
      · -- Inductive case r + 1 > K (so K ≤ r)
        have hKr' : K ≤ r := by omega
        have ha_le : aaG q lam pol (r + 1) K ≤ aaG q lam pol r K := aaG_le_prev hs hlam hb0 hK1 hK3 hKr' (by omega)
        have ha_r_pos : 0 < aaG q lam pol r K := ha_pos.trans_le ha_le
        have havg_le : (∑ y ∈ U.erase x,
            (aaG q lam pol r K * (if ({y} : Finset α) ∈ B then 1 else 0) +
              DvalG q lam pol K r (U.erase y) (sliceIn y B) x)) / ((U.erase x).card : ℚ) ≤
            DvalG q lam pol K (r + 1) U B x := by
          cases r with
          | zero => omega
          | succ m => exact avg_DvalG_step hq hs hlam hb0 (by omega) hxU (by omega)
        have hUx_pos : (0 : ℚ) < ((U.erase x).card : ℚ) := by
          have : (U.erase x).card = q + r := by rw [card_erase_of_mem hxU]; omega
          exact_mod_cast (by omega : 0 < (U.erase x).card)
        have hsum_lt : ∑ y ∈ U.erase x,
            (aaG q lam pol r K * (if ({y} : Finset α) ∈ B then 1 else 0) +
              DvalG q lam pol K r (U.erase y) (sliceIn y B) x) < ((U.erase x).card : ℚ) * aaG q lam pol r K := by
          have hlt := (havg_le.trans_lt hD).trans_le ha_le
          rwa [div_lt_iff₀ hUx_pos, mul_comm] at hlt
        have hex_y : ∃ y ∈ U.erase x,
            aaG q lam pol r K * (if ({y} : Finset α) ∈ B then 1 else 0) +
              DvalG q lam pol K r (U.erase y) (sliceIn y B) x < aaG q lam pol r K := by
          by_contra! hall
          have hge : ((U.erase x).card : ℚ) * aaG q lam pol r K ≤ ∑ y ∈ U.erase x,
              (aaG q lam pol r K * (if ({y} : Finset α) ∈ B then 1 else 0) +
                DvalG q lam pol K r (U.erase y) (sliceIn y B) x) := by
            calc ((U.erase x).card : ℚ) * aaG q lam pol r K = ∑ _y ∈ U.erase x, aaG q lam pol r K := by simp
              _ ≤ _ := sum_le_sum hall
          linarith
        obtain ⟨y, hyUx, hy_lt⟩ := hex_y
        have hyx : y ≠ x := (mem_erase.mp hyUx).1
        have hyU : y ∈ U := (mem_erase.mp hyUx).2
        have hDy_nn : 0 ≤ DvalG q lam pol K r (U.erase y) (sliceIn y B) x :=
          DvalG_nonneg hs hlam hb0 (by omega) _ _ _
        have hyB : ({y} : Finset α) ∉ B := by
          intro hmem; rw [if_pos hmem, mul_one] at hy_lt; linarith
        have hDy_lt : DvalG q lam pol K r (U.erase y) (sliceIn y B) x < aaG q lam pol r K := by
          rw [if_neg hyB, mul_zero, zero_add] at hy_lt; exact hy_lt
        obtain ⟨T_y⟩ := ihRes K hK1 hK3 hKr' (U.erase y) (sliceIn y B) x
          (by rw [card_erase_of_mem hyU]; omega) (mem_erase.mpr ⟨hyx.symm, hxU⟩) hDy_lt
        let B' := B ∪ liftedLabels r y T_y.f
        have hR_le : RvalG q lam pol r U B' x ≤ RvalG q lam pol r U B x + TTG q lam pol r K :=
          RvalG_union_lifted_le hq hs hlam hb0 (by omega) hr hK1 hK3 hxU hyx.symm (by omega)
            T_y.toValidTreeG T_y.avoid_x T_y.shift_le
        have hR_lt_D : RvalG q lam pol r U B x ≤ DvalG q lam pol K (r + 1) U B x := by
          unfold DvalG
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) K * p (U.erase x) B i :=
            sum_nonneg fun i hi => mul_nonneg ((nonneg_aaG_wwG hs hlam hb0 _ (by simp only [mem_Icc] at hi; omega)).1 K) (p_nonneg _ _ _)
          linarith
        have hR_lt_b : RvalG q lam pol r U B' x < bbG q lam pol r := by
          have haT := aaG_add_TTG_le (q := q) (lam := lam) (pol := pol) hK1 hK3 hKr' ha_pos
          linarith
        have hP_nn : 0 ≤ PvalG q lam pol r (U.erase x) (sliceIn x B') :=
          PvalG_nonneg hs hlam hb0 (by omega) _ _
        have hxB' : ({x} : Finset α) ∉ B' := by
          intro hmem; unfold RvalG at hR_lt_b; rw [if_pos hmem, mul_one] at hR_lt_b; linarith
        have hP_lt_b : PvalG q lam pol r (U.erase x) (sliceIn x B') < bbG q lam pol r := by
          unfold RvalG at hR_lt_b; rw [if_neg hxB', mul_zero, zero_add] at hR_lt_b; exact hR_lt_b
        obtain ⟨T_x⟩ := ihOrd (U.erase x) (sliceIn x B') (by rw [card_erase_of_mem hxU]; omega) hP_lt_b
        let T := combineTreesG hyU hxU hyB T_y.toValidTreeG hxB' T_x.toValidTreeG
        refine ⟨{
          toValidTreeG := T
          avoid_x := fun j hj1 hjK => by
            cases j with
            | zero => omega
            | succ j =>
              cases j with
              | zero =>
                refine ⟨[false], mem_wordsOfLen.mpr rfl, ?_⟩
                simp [T, combineTreesG, T_y.root_empty, hyx.symm]
              | succ j =>
                obtain ⟨l, hl, hxl⟩ := T_y.avoid_x (j + 1) (by omega) (by omega)
                refine ⟨false :: l, mem_wordsOfLen.mpr (by simp [mem_wordsOfLen.mp hl]), ?_⟩
                simp [T, combineTreesG, hyx.symm, hxl]
          shift_le := fun j hj1 hjr => by
            cases j with
            | zero => omega
            | succ j =>
              cases j with
              | zero =>
                rw [shiftedAtG_combine_one hyU hxU hyB T_y.toValidTreeG hxB' T_x.toValidTreeG]
                simp only [Nat.cast_zero]
                exact mul_nonneg (by positivity) (zzG_nonneg q lam pol (r + 1) K _)
              | succ j =>
                rw [shiftedAtG_combine_succ hyU hxU hyB T_y.toValidTreeG hxB' T_x.toValidTreeG (by omega)]
                push_cast
                have h1 := T_y.shift_le (j + 1) (by omega) (by omega)
                have h2 := T_x.shift_le (j + 1) (by omega) (by omega)
                have hsub : r + 1 - (j + 1) = r - j := by omega
                rw [hsub] at h1 h2
                by_cases hℓ : r - j ≤ 3
                · have hℓ1 : 1 ≤ r - j := by omega
                  have hH := HsumG_succ (q := q) (lam := lam) (pol := pol) (r := r) (K := K) hℓ1 hℓ
                  have hzz_eq : (2 : ℚ) ^ (j + 1) * zzG q lam pol r K (r - j) +
                      (2 : ℚ) ^ (j + 1) * ffG q lam pol r (r - j) =
                      (2 : ℚ) ^ (j + 1 + 1) * zzG q lam pol (r + 1) K (r - j) := by
                    unfold zzG zValG
                    change (2 : ℚ) ^ (j + 1) * (((2 : ℚ) ^ r)⁻¹ * HsumG q lam pol r K (r - j)) +
                      (2 : ℚ) ^ (j + 1) * ffG q lam pol r (r - j) =
                      (2 : ℚ) ^ (j + 1 + 1) * (((2 : ℚ) ^ (r + 1))⁻¹ * HsumG q lam pol (r + 1) K (r - j))
                    rw [hH]
                    have hpow : (2 : ℚ) ^ (r + 1) = 2 * (2 : ℚ) ^ r := by ring
                    have hpow2 : (2 : ℚ) ^ (j + 1 + 1) = 2 * (2 : ℚ) ^ (j + 1) := by ring
                    rw [hpow, hpow2]; field_simp
                  linarith
                · have hzz1 : zzG q lam pol r K (r - j) = 0 := zzG_eq_zero_of_out q lam pol (by omega)
                  have hzz2 : zzG q lam pol (r + 1) K (r - j) = 0 := zzG_eq_zero_of_out q lam pol (by omega)
                  have hff0 : ffG q lam pol r (r - j) = 0 := ffG_eq_zero_of_out q lam pol (by omega)
                  rw [hzz1, mul_zero] at h1; rw [hff0, mul_zero] at h2; rw [hzz2, mul_zero]
                  linarith
        }⟩
    -- Step 2: Ordinary call at r + 1
    refine ⟨stepRes, fun U B hU hP => ?_⟩
    set kA := kActG q lam pol (r + 1)
    by_cases huse : kA ≠ 0 ∧ ∃ x ∈ U, DvalG q lam pol kA (r + 1) U B x < aaG q lam pol (r + 1) kA
    · rcases huse with ⟨hkne, x, hxU, hDx⟩
      have hk_props : 1 ≤ kA ∧ kA ≤ 3 ∧ 4 ≤ r + 1 ∧ 0 < aaG q lam pol (r + 1) kA := by
        dsimp only [kA, kActG] at hkne ⊢
        split_ifs at hkne ⊢ with hc
        · exact hc
        · exact absurd rfl hkne
      obtain ⟨T⟩ := stepRes kA hk_props.1 hk_props.2.1 (by omega) U B x hU hxU hDx
      refine ⟨{
        toValidTreeG := T.toValidTreeG
        shift_le := fun j hj1 hjr => by
          have h1 := T.shift_le j hj1 hjr
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          by_cases hℓ : r + 1 + 1 - j ≤ 3
          · have hℓ1 : 1 ≤ r + 1 + 1 - j := by omega
            rw [ffG_succ, if_pos ⟨hℓ1, hℓ, hkne⟩]
            exact le_max_right _ _
          · rw [zzG_eq_zero_of_out q lam pol (by omega)]
            exact ffG_nonneg q lam pol (r + 1) _
      }⟩
    · let act : ℚ := if kA = 0 then 0 else aaG q lam pol (r + 1) kA
      have hUpos : (0 : ℚ) < (q + r + 1 : ℚ) := by positivity
      have hsumR_lt : ∀ x ∈ U,
          ∑ y ∈ U.erase x, RvalG q lam pol r U B y <
            (q + r : ℚ) * bbG q lam pol r - (q + r + 1 : ℚ) * CCG q lam pol r := by
        intro x hxU
        have havgR : ∑ y ∈ U, RvalG q lam pol r U B y =
            (q + r + 1 : ℚ) * ∑ i ∈ Finset.Icc 1 (r + 5), wwG q lam pol r (i - 1) * p U B i := by
          have := avg_RvalG q lam pol r U B (by omega)
          rw [hU] at this
          have hcast : ((q + (r + 1) : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
          rw [hcast, div_eq_iff hUpos.ne'] at this
          linarith
        have hsub_le : ∑ y ∈ U.erase x, RvalG q lam pol r U B y ≤
            (q + r + 1 : ℚ) * PvalG q lam pol (r + 1) U B - act := by
          have hsplitU : ∑ y ∈ U.erase x, RvalG q lam pol r U B y =
              (∑ y ∈ U, RvalG q lam pol r U B y) - RvalG q lam pol r U B x := by
            rw [← sum_erase_add _ _ hxU]; ring
          rw [hsplitU]
          by_cases hk0 : kA = 0
          · have hact_eq : act = 0 := if_pos hk0
            have hPeq : PvalG q lam pol (r + 1) U B =
                ∑ i ∈ Finset.Icc 1 (r + 5), wwG q lam pol r (i - 1) * p U B i := by
              unfold PvalG
              refine sum_congr rfl fun i hi => ?_
              rw [wwG_succ_pos (mem_Icc.mp hi).1]
              change (if i < r + 1 then wwG q lam pol r (i - 1) + (if kA = 0 then 0 else _) else wwG q lam pol r (i - 1)) * _ = _
              rw [if_pos hk0]; split_ifs <;> simp
            have hRx_nn := RvalG_nonneg (r := r) hs hlam hb0 (by omega) U B x
            rw [hact_eq, hPeq, havgR]; linarith
          · have hact_eq : act = aaG q lam pol (r + 1) kA := if_neg hk0
            have hDge : aaG q lam pol (r + 1) kA ≤ DvalG q lam pol kA (r + 1) U B x := by
              by_contra hlt; push Not at hlt; exact huse ⟨hk0, x, hxU, hlt⟩
            unfold DvalG at hDge
            have hRge : aaG q lam pol (r + 1) kA - ∑ i ∈ Finset.Icc 1 r,
                ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aaG q lam pol (r + 1 - i) kA * p U B i ≤
                RvalG q lam pol r U B x := by
              have htail : ∑ i ∈ Finset.Icc 1 r, aaG q lam pol (r + 1 - i) kA * p (U.erase x) B i ≤
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aaG q lam pol (r + 1 - i) kA * p U B i := by
                refine sum_le_sum fun i hi => ?_
                have ha_nn := (nonneg_aaG_wwG hs hlam hb0 (r + 1 - i) (by simp only [mem_Icc] at hi; omega)).1 kA
                have hp_le := p_erase_le (B := B) hxU (i := i) (by simp only [mem_Icc] at hi; omega)
                rw [hU] at hp_le
                have hcast1 : ((q + (r + 1) : ℕ) : ℚ) = (q + r + 1 : ℚ) := by push_cast; ring
                have hcast2 : q + (r + 1) - i = q + (r + 1 - i) := by simp only [mem_Icc] at hi; omega
                rw [hcast1, hcast2] at hp_le
                calc aaG q lam pol (r + 1 - i) kA * p (U.erase x) B i
                    ≤ aaG q lam pol (r + 1 - i) kA * (((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * p U B i) :=
                      mul_le_mul_of_nonneg_left hp_le ha_nn
                  _ = ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aaG q lam pol (r + 1 - i) kA * p U B i := by ring
              linarith
            have hPeq : (q + r + 1 : ℚ) * PvalG q lam pol (r + 1) U B =
                (∑ y ∈ U, RvalG q lam pol r U B y) +
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aaG q lam pol (r + 1 - i) kA * p U B i := by
              rw [havgR]; unfold PvalG; rw [mul_sum, mul_sum]
              have hsplitIcc : Finset.Icc 1 (r + 5) = Finset.Icc 1 r ∪ Finset.Icc (r + 1) (r + 5) := by
                ext i; simp only [mem_Icc, mem_union]; omega
              have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) (r + 5)) := by
                rw [disjoint_left]; intro i h1 h2; simp only [mem_Icc] at h1 h2; omega
              rw [hsplitIcc, sum_union hdisj, sum_union hdisj]
              have htail_eq : ∑ i ∈ Finset.Icc (r + 1) (r + 5), (q + r + 1 : ℚ) * (wwG q lam pol (r + 1) i * p U B i) =
                  ∑ i ∈ Finset.Icc (r + 1) (r + 5), (q + r + 1 : ℚ) * (wwG q lam pol r (i - 1) * p U B i) := by
                refine sum_congr rfl fun i hi => ?_
                simp only [mem_Icc] at hi
                rw [wwG_succ_pos (by omega), if_neg (by omega)]
              have hhead_eq : ∑ i ∈ Finset.Icc 1 r, (q + r + 1 : ℚ) * (wwG q lam pol (r + 1) i * p U B i) =
                  (∑ i ∈ Finset.Icc 1 r, (q + r + 1 : ℚ) * (wwG q lam pol r (i - 1) * p U B i)) +
                  ∑ i ∈ Finset.Icc 1 r,
                    ((q + r + 1 : ℚ) / ((q + (r + 1 - i) : ℕ) : ℚ)) * aaG q lam pol (r + 1 - i) kA * p U B i := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun i hi => ?_
                simp only [mem_Icc] at hi
                rw [wwG_succ_pos hi.1, if_pos (by omega)]
                change (q + r + 1 : ℚ) * ((wwG q lam pol r (i - 1) +
                  (if kA = 0 then 0 else aaG q lam pol (r + 1 - i) kA / ((q + (r + 1 - i) : ℕ) : ℚ))) * p U B i) = _
                rw [if_neg hk0]; ring
              rw [htail_eq, hhead_eq]; ring
            rw [hact_eq]; linarith
        have hP_scaled : (q + r + 1 : ℚ) * PvalG q lam pol (r + 1) U B < (q + r + 1 : ℚ) * bbG q lam pol (r + 1) :=
          mul_lt_mul_of_pos_left hP hUpos
        have hbb_eq : (q + r + 1 : ℚ) * bbG q lam pol (r + 1) =
            (q + r : ℚ) * bbG q lam pol r + act - (q + r + 1 : ℚ) * CCG q lam pol r := by
          rw [bbG_succ]; dsimp only [act, kA]; field_simp [hUpos.ne']
        linarith
      have hU_nonempty : U.Nonempty := card_pos.mp (by omega)
      obtain ⟨x₀, hx₀U⟩ := hU_nonempty
      have hC_nn : 0 ≤ CCG q lam pol r := CCG_nonneg hs hlam hb0 (by omega)
      have hsum_x₀ : ∑ y ∈ U.erase x₀, RvalG q lam pol r U B y < (q + r : ℚ) * bbG q lam pol r := by
        have := hsumR_lt x₀ hx₀U
        have : 0 ≤ (q + r + 1 : ℚ) * CCG q lam pol r := mul_nonneg hUpos.le hC_nn
        linarith
      have hex_x : ∃ x ∈ U.erase x₀, RvalG q lam pol r U B x < bbG q lam pol r := by
        by_contra! hall
        have hge : (q + r : ℚ) * bbG q lam pol r ≤ ∑ y ∈ U.erase x₀, RvalG q lam pol r U B y := by
          have hcard : ((U.erase x₀).card : ℚ) = (q + r : ℚ) := by rw [card_erase_of_mem hx₀U, hU]; simp
          calc (q + r : ℚ) * bbG q lam pol r = ∑ _y ∈ U.erase x₀, bbG q lam pol r := by rw [sum_const, nsmul_eq_mul, hcard]
            _ ≤ _ := sum_le_sum hall
        linarith
      obtain ⟨x, hx', hx_lt⟩ := hex_x
      have hxU : x ∈ U := (mem_erase.mp hx').2
      have hxB : ({x} : Finset α) ∉ B := by
        intro hmem; unfold RvalG at hx_lt; rw [if_pos hmem, mul_one] at hx_lt
        linarith [PvalG_nonneg (r := r) hs hlam hb0 (by omega) (U.erase x) (sliceIn x B)]
      have hPx_lt : PvalG q lam pol r (U.erase x) (sliceIn x B) < bbG q lam pol r := by
        unfold RvalG at hx_lt; rw [if_neg hxB, mul_zero, zero_add] at hx_lt; exact hx_lt
      obtain ⟨T_x⟩ := ihOrd (U.erase x) (sliceIn x B) (by rw [card_erase_of_mem hxU]; omega) hPx_lt
      let B' := B ∪ liftedLabels r x T_x.f
      have hsum_B' : ∑ y ∈ U.erase x, RvalG q lam pol r U B' y < (q + r : ℚ) * bbG q lam pol r := by
        have hinc := sum_RvalG_union_lifted_le hq hs hlam hb0 (by omega) hr (by omega)
          T_x.toValidTreeG T_x.shift_le
        have hinit := hsumR_lt x hxU
        linarith
      have hex_y : ∃ y ∈ U.erase x, RvalG q lam pol r U B' y < bbG q lam pol r := by
        by_contra! hall
        have hge : (q + r : ℚ) * bbG q lam pol r ≤ ∑ y ∈ U.erase x, RvalG q lam pol r U B' y := by
          have hcard : ((U.erase x).card : ℚ) = (q + r : ℚ) := by rw [card_erase_of_mem hxU, hU]; simp
          calc (q + r : ℚ) * bbG q lam pol r = ∑ _y ∈ U.erase x, bbG q lam pol r := by rw [sum_const, nsmul_eq_mul, hcard]
            _ ≤ _ := sum_le_sum hall
        linarith
      obtain ⟨y, hyUx, hy_lt⟩ := hex_y
      have hyU : y ∈ U := (mem_erase.mp hyUx).2
      have hyB' : ({y} : Finset α) ∉ B' := by
        intro hmem; unfold RvalG at hy_lt; rw [if_pos hmem, mul_one] at hy_lt
        linarith [PvalG_nonneg (r := r) hs hlam hb0 (by omega) (U.erase y) (sliceIn y B')]
      have hPy_lt : PvalG q lam pol r (U.erase y) (sliceIn y B') < bbG q lam pol r := by
        unfold RvalG at hy_lt; rw [if_neg hyB', mul_zero, zero_add] at hy_lt; exact hy_lt
      obtain ⟨T_y⟩ := ihOrd (U.erase y) (sliceIn y B') (by rw [card_erase_of_mem hyU]; omega) hPy_lt
      let T := combineTreesG hxU hyU hxB T_x.toValidTreeG hyB' T_y.toValidTreeG
      refine ⟨{
        toValidTreeG := T
        shift_le := fun j hj1 hjr => by
          cases j with
          | zero => omega
          | succ j =>
            cases j with
            | zero =>
              rw [shiftedAtG_combine_one hxU hyU hxB T_x.toValidTreeG hyB' T_y.toValidTreeG]
              simp only [Nat.cast_zero]
              exact mul_nonneg (by positivity) (ffG_nonneg q lam pol (r + 1) _)
            | succ j =>
              rw [shiftedAtG_combine_succ hxU hyU hxB T_x.toValidTreeG hyB' T_y.toValidTreeG (by omega)]
              push_cast
              have h1 := T_x.shift_le (j + 1) (by omega) (by omega)
              have h2 := T_y.shift_le (j + 1) (by omega) (by omega)
              have hsub : r + 1 - (j + 1) = r - j := by omega
              rw [hsub] at h1 h2
              have hmono := ffG_mono q lam pol r (r - j)
              have hpow : (2 : ℚ) ^ (j + 1 + 1) = (2 : ℚ) ^ (j + 1) + (2 : ℚ) ^ (j + 1) := by ring
              rw [hpow, add_mul]
              have hm1 := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (j + 1))
              linarith
      }⟩

theorem sufficiency_criterion_G {q d : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q) (hd : 3 ≤ d) (hs : ∀ t ≤ 3, 0 < sVal q t) (hlam : ValidLam q d lam)
    (hb : ∀ k ≤ d, 0 < bbG q lam pol k) : AdmitsMonotoneEmbedding d (d + q) := by
  have hP0 : PvalG q lam pol d (Finset.univ : Finset (Fin (d + q))) ∅ < bbG q lam pol d := by
    have hzero : PvalG q lam pol d (Finset.univ : Finset (Fin (d + q))) ∅ = 0 := by
      unfold PvalG p cnt; simp
    rw [hzero]; exact hb d le_rfl
  have hcard : (Finset.univ : Finset (Fin (d + q))).card = q + d := by simp [add_comm]
  obtain ⟨T⟩ := (recursion_calls_G hq hd hs hlam hb d le_rfl).2 Finset.univ ∅ hcard hP0
  refine ⟨⟨fun v => T.f v.val, fun u v h => Subtype.ext (T.inj u.val v.val u.2 v.2 h)⟩,
    fun v b hv => T.mono v.val b hv⟩

end GeneralCostsAndTrees


/-! ### Block 6B: Computable two-sided interval verifier for 15 ≤ q ≤ 23 -/

lemma S_pos : (0 : ℚ) < (S : ℚ) := by norm_num [S]

lemma ble_iff_le (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]

lemma ble_false_iff_lt (a b : ℕ) : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ble_iff_le]; omega

lemma beq_false_iff_ne (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]

def Encloses (p : ℕ × ℕ) (v : ℚ) : Prop :=
  (p.1 : ℚ) / (S : ℚ) ≤ v ∧ v ≤ (p.2 : ℚ) / (S : ℚ)

lemma Encloses.lo_le_hi {p : ℕ × ℕ} {v : ℚ} (h : Encloses p v) : p.1 ≤ p.2 := by
  have h1 : (p.1 : ℚ) / (S : ℚ) ≤ (p.2 : ℚ) / (S : ℚ) := h.1.trans h.2
  have h2 : (p.1 : ℚ) ≤ (p.2 : ℚ) := by
    have hS := S_pos
    exact (div_le_div_iff_of_pos_right hS).mp h1
  exact_mod_cast h2

lemma Encloses.nonneg {p : ℕ × ℕ} {v : ℚ} (h : Encloses p v) : 0 ≤ v :=
  le_trans (div_nonneg (Nat.cast_nonneg _) S_pos.le) h.1

lemma encloses_zero : Encloses (0, 0) 0 := by
  simp [Encloses]

lemma encloses_one : Encloses (S, S) 1 := by
  have hS : (S : ℚ) ≠ 0 := S_pos.ne'
  simp [Encloses, div_self hS]

lemma Encloses.add {a₁ b₁ a₂ b₂ : ℕ} {v₁ v₂ : ℚ}
    (h1 : Encloses (a₁, b₁) v₁) (h2 : Encloses (a₂, b₂) v₂) :
    Encloses (a₁ + a₂, b₁ + b₂) (v₁ + v₂) := by
  constructor
  · push_cast; rw [add_div]; exact add_le_add h1.1 h2.1
  · push_cast; rw [add_div]; exact add_le_add h1.2 h2.2

lemma Encloses.mul_nat {a b : ℕ} {v : ℚ} (k : ℕ) (h : Encloses (a, b) v) :
    Encloses (k * a, k * b) ((k : ℚ) * v) := by
  constructor
  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)
  · push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)

def pairQ (num den : ℕ) : ℕ × ℕ :=
  ((num * S) / den, ceilDiv (num * S) den)

lemma pairQ_encloses {num den : ℕ} (hden : 0 < den) :
    Encloses (pairQ num den) ((num : ℚ) / (den : ℚ)) := by
  have hS := S_pos
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  constructor
  · have h1 := div_nat_cast_le (num * S) den
    push_cast at h1
    calc (((num * S) / den : ℕ) : ℚ) / (S : ℚ)
        ≤ ((num : ℚ) * (S : ℚ) / (den : ℚ)) / (S : ℚ) := div_le_div_of_nonneg_right h1 hS.le
      _ = (num : ℚ) / (den : ℚ) := by field_simp [hS.ne', hdenQ.ne']
  · have h1 := le_ceilDiv_cast (a := num * S) hden
    push_cast at h1
    calc (num : ℚ) / (den : ℚ)
        = ((num : ℚ) * (S : ℚ) / (den : ℚ)) / (S : ℚ) := by field_simp [hS.ne', hdenQ.ne']
      _ ≤ ((ceilDiv (num * S) den : ℕ) : ℚ) / (S : ℚ) := div_le_div_of_nonneg_right h1 hS.le

lemma encloses_scale_div {a b : ℕ} {v : ℚ} {m c : ℕ} (hc : 0 < c) (h : Encloses (a, b) v) :
    Encloses ((a * m) / c, ceilDiv (b * m) c) ((m : ℚ) * v / (c : ℚ)) := by
  have hS := S_pos
  have hcQ : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  constructor
  · have h1 := div_nat_cast_le (a * m) c
    push_cast at h1
    calc (((a * m) / c : ℕ) : ℚ) / (S : ℚ)
        ≤ ((a : ℚ) * (m : ℚ) / (c : ℚ)) / (S : ℚ) := div_le_div_of_nonneg_right h1 hS.le
      _ = (m : ℚ) * ((a : ℚ) / (S : ℚ)) / (c : ℚ) := by ring
      _ ≤ (m : ℚ) * v / (c : ℚ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _)) hcQ.le
  · have h1 := le_ceilDiv_cast (a := b * m) hc
    push_cast at h1
    calc (m : ℚ) * v / (c : ℚ)
        ≤ (m : ℚ) * ((b : ℚ) / (S : ℚ)) / (c : ℚ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)) hcQ.le
      _ = ((b : ℚ) * (m : ℚ) / (c : ℚ)) / (S : ℚ) := by ring
      _ ≤ ((ceilDiv (b * m) c : ℕ) : ℚ) / (S : ℚ) := div_le_div_of_nonneg_right h1 hS.le

lemma encloses_div_nat {a b : ℕ} {v : ℚ} {c : ℕ} (hc : 0 < c) (h : Encloses (a, b) v) :
    Encloses (a / c, ceilDiv b c) (v / (c : ℚ)) := by
  have h1 := encloses_scale_div (m := 1) hc h
  simpa using h1

lemma encloses_mul_div_nat {a b : ℕ} {v : ℚ} {m D : ℕ} (hD : 0 < D) (h : Encloses (a, b) v) :
    Encloses ((m * a) / D, ceilDiv (m * b) D) (((m : ℚ) / (D : ℚ)) * v) := by
  have h1 := encloses_scale_div (m := m) hD h
  rw [mul_comm a m, mul_comm b m] at h1
  rwa [div_mul_eq_mul_div]

lemma encloses_nat_sub_max {a b c d : ℕ} {x y : ℚ}
    (hx : Encloses (a, b) x) (hy : Encloses (c, d) y) :
    Encloses (a - d, b - c) (max (x - y) 0) := by
  have hS := S_pos
  constructor
  · by_cases hda : d ≤ a
    · rw [Nat.cast_sub hda, sub_div]
      exact le_trans (sub_le_sub hx.1 hy.2) (le_max_left _ _)
    · rw [Nat.sub_eq_zero_of_le (by omega : a ≤ d)]; simp
  · by_cases hcb : c ≤ b
    · rw [Nat.cast_sub hcb, sub_div]
      refine max_le (sub_le_sub hx.2 hy.1) ?_
      rw [← sub_div]
      have hcbQ : (c : ℚ) ≤ (b : ℚ) := by exact_mod_cast hcb
      exact div_nonneg (by linarith) hS.le
    · rw [Nat.sub_eq_zero_of_le (by omega : b ≤ c)]
      have hbc : (b : ℚ) < (c : ℚ) := by exact_mod_cast (by omega : b < c)
      have hneg : x - y ≤ 0 := by
        have h1 : (b : ℚ) / (S : ℚ) < (c : ℚ) / (S : ℚ) := div_lt_div_of_pos_right hbc hS
        linarith [hx.2, hy.1]
      simp [max_eq_right hneg]

lemma encloses_min {p₁ p₂ : ℕ × ℕ} {v₁ v₂ : ℚ}
    (h1 : Encloses p₁ v₁) (h2 : Encloses p₂ v₂) :
    Encloses (nmin p₁.1 p₂.1, nmin p₁.2 p₂.2) (min v₁ v₂) := by
  rw [nmin_eq, nmin_eq]
  have hS := S_pos
  constructor
  · refine le_min ?_ ?_
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_left p₁.1 p₂.1) hS.le) h1.1
    · exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.min_le_right p₁.1 p₂.1) hS.le) h2.1
  · rcases le_total p₁.2 p₂.2 with hle | hle
    · rw [min_eq_left hle]; exact le_trans (min_le_left _ _) h1.2
    · rw [min_eq_right hle]; exact le_trans (min_le_right _ _) h2.2

lemma encloses_max_zero_min_sub {lo hi bl bh tl th dl dh : ℕ} {a b T : ℚ}
    (ha : Encloses (lo, hi) a) (hb : Encloses (bl, bh) b)
    (hT : Encloses (tl + dl, th + dh) T) :
    Encloses (nmin lo (bl - th - dh), nmin hi (bh - tl - dl)) (max 0 (min a (b - T))) := by
  have heq : max 0 (min a (b - T)) = min a (max (b - T) 0) := by
    have ha0 : 0 ≤ a := ha.nonneg
    rcases le_total (b - T) 0 with h | h
    · rw [min_eq_right (h.trans ha0), max_eq_left h, max_eq_right h, min_eq_right ha0]
    · rw [max_eq_left h, max_eq_right (le_min ha0 h)]
  rw [heq, Nat.sub_sub, Nat.sub_sub]
  exact encloses_min ha (encloses_nat_sub_max hb hT)

lemma encloses_one_sub_inv_mul {A B p2 : ℕ} {U : ℚ} (hp2 : 1 ≤ p2) (hU : Encloses (A, B) U) :
    Encloses (A - ceilDiv B p2, B - A / p2) ((1 - ((p2 : ℚ)⁻¹)) * U) := by
  have hp2pos : 0 < p2 := by omega
  have h1 : (1 - (p2 : ℚ)⁻¹) * U = max (U - U / (p2 : ℚ)) 0 := by
    have hnn : 0 ≤ U - U / (p2 : ℚ) := by
      have hU0 : 0 ≤ U := hU.nonneg
      have hp1 : (1 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2
      have hle : U / (p2 : ℚ) ≤ U := div_le_self hU0 hp1
      linarith
    rw [max_eq_left hnn]; ring
  rw [h1]
  exact encloses_nat_sub_max hU (encloses_div_nat hp2pos hU)

/-! ### Computable small-q checker functions -/

def zipUpdateW (n : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | wRest, [], _ => wRest
  | (x, y) :: ws, (lo, hi) :: as, i =>
    (x + lo / (n - i), y + ceilDiv hi (n - i)) :: zipUpdateW n ws as (i + 1)

def innerLoop (r n D F1 F2 F3 H1 H2 H3 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 0, _, _, _, _, cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3 =>
    (cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3)
  | rem + 1, j, p2, c, wlist, cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3 =>
    match wlist with
    | [] => (cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3)
    | (xj, yj) :: wtail =>
      let c' := c * (n - j) / j
      let A := (xj * p2) / c'
      let B := ceilDiv (yj * p2) c'
      let cl1 := cl + j * A
      let ch1 := ch + j * B
      let tl1 := tl + (A - ceilDiv B p2)
      let th1 := th + (B - A / p2)
      let l := r - j
      match Nat.ble l 3 with
      | false =>
        innerLoop r n D F1 F2 F3 H1 H2 H3 rem (j + 1) (p2 * 2) c' wtail
          cl1 ch1 tl1 th1 dl1 dh1 dl2 dh2 dl3 dh3
      | true =>
        let (xi, yi) := match wtail with | p :: _ => p | [] => (0, 0)
        let i := j + 1
        let e := c' * (n - i) / i
        let X := (xi * p2) / e
        let Y := ceilDiv (yi * p2) e
        let Fl := match Nat.beq l 1 with | true => F1 | false => match Nat.beq l 2 with | true => F2 | false => F3
        let Hl := match Nat.beq l 1 with | true => H1 | false => match Nat.beq l 2 with | true => H2 | false => H3
        let cl2 := cl1 + (Fl * (i * X - j * B)) / D
        let ch2 := ch1 + ceilDiv (Fl * (i * Y - j * A)) D
        let dXB := X - B
        let dYA := Y - A
        let Aj := A / p2
        let Bj := ceilDiv B p2
        let (dl1', dh1') := match Nat.beq l 1 with
          | true => (dl1 + (Hl + 1) * dXB / D + Aj, dh1 + ceilDiv ((Hl + 1) * dYA) D + Bj)
          | false => (dl1 + Hl * dXB / D, dh1 + ceilDiv (Hl * dYA) D)
        let (dl2', dh2') := match Nat.ble l 2 with
          | true => (dl2 + (Hl + 4) * dXB / D + Aj, dh2 + ceilDiv ((Hl + 4) * dYA) D + Bj)
          | false => (dl2 + Hl * dXB / D, dh2 + ceilDiv (Hl * dYA) D)
        let dl3' := dl3 + (Hl + 8) * dXB / D + Aj
        let dh3' := dh3 + ceilDiv ((Hl + 8) * dYA) D + Bj
        innerLoop r n D F1 F2 F3 H1 H2 H3 rem (j + 1) (p2 * 2) c' wtail
          cl2 ch2 tl1 th1 dl1' dh1' dl2' dh2' dl3' dh3'

def smallRows (q : ℕ) (isLt23 : Bool)
    (a1Init a2Init a3Init : ℕ × ℕ)
    (Ls1Num Ls1Den Ls2Num Ls2Den : ℕ) :
    ℕ → ℕ → ℕ →
    List (ℕ × ℕ) →
    List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | rem + 1, r, D, w, a1, a2, a3, F1, F2, F3, H1, H2, H3 =>
    let n := q + r
    match w with
    | [] => false
    | (bl, bh) :: wtail =>
      let (cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3) :=
        innerLoop r n D F1 F2 F3 H1 H2 H3 (r - 1) 1 2 1 wtail 0 0 0 0 0 0 0 0 0 0
      let p1 := match Nat.beq r 1 with
        | true => a1Init
        | false =>
          let (lo, hi) := match a1 with | p :: _ => p | [] => (0, 0)
          (nmin lo (bl - th - dh1), nmin hi (bh - tl - dl1))
      let ok2 := match Nat.beq r 2 with
        | true =>
          let w1lo := match wtail with | (x, _) :: _ => x | [] => 0
          Nat.ble (S * Ls1Num) (w1lo * Ls1Den)
        | false => true
      let p2v := match Nat.ble r 1 with
        | true => (0, 0)
        | false => match Nat.beq r 2 with
          | true => a2Init
          | false =>
            let (lo, hi) := match a2 with | p :: _ => p | [] => (0, 0)
            (nmin lo (bl - th - dh2), nmin hi (bh - tl - dl2))
      let ok3 := match Nat.beq r 3 with
        | true =>
          match wtail with
          | (w1lo, _) :: (w2lo, _) :: _ =>
            match Nat.ble (S * Ls2Num) (w1lo * Ls2Den) with
            | true => Nat.ble (S * Ls1Num) (w2lo * Ls1Den)
            | false => false
          | _ => false
        | false => true
      let p3 := match Nat.ble r 2 with
        | true => (0, 0)
        | false => match Nat.beq r 3 with
          | true => a3Init
          | false =>
            let (lo, hi) := match a3 with | p :: _ => p | [] => (0, 0)
            (nmin lo (bl - th - dh3), nmin hi (bh - tl - dl3))
      match ok2 with
      | false => false
      | true => match ok3 with
        | false => false
        | true =>
          let kReq := match isLt23 with
            | true => nmin (r / 4) 3
            | false => match Nat.ble 8 r with | true => 3 | false => 0
          let pReq := match Nat.beq kReq 1 with
            | true => p1
            | false => match Nat.beq kReq 2 with
              | true => p2v
              | false => match Nat.beq kReq 3 with | true => p3 | false => (0, 0)
          let okZero := match Nat.beq kReq 0 with
            | true => true
            | false => match Nat.beq pReq.1 0 with
              | true => Nat.beq pReq.2 0
              | false => true
          match okZero with
          | false => false
          | true =>
            let (kUse, pUse, aList) := match Nat.beq kReq 0 with
              | true => (0, (0, 0), [])
              | false => match Nat.beq pReq.1 0 with
                | true => (0, (0, 0), [])
                | false =>
                  let al := match Nat.beq kReq 1 with
                    | true => a1
                    | false => match Nat.beq kReq 2 with | true => a2 | false => a3
                  (kReq, pReq, al)
            let numLo := (n - 1) * bl + pUse.1
            let numHi := (n - 1) * bh + pUse.2
            match Nat.ble numLo ch with
            | true => false
            | false =>
              let bLo := (numLo - ch) / n
              match Nat.beq bLo 0 with
              | true => false
              | false =>
                match Nat.ble cl numHi with
                | false => false
                | true =>
                  let bHi := ceilDiv (numHi - cl) n
                  let wNew := (bLo, bHi) :: zipUpdateW n w aList 1
                  let H1' := H1 + F1
                  let H2' := H2 + F2
                  let H3' := H3 + F3
                  let (F1', F2', F3') := match Nat.beq kUse 0 with
                    | true => (2 * F1, 2 * F2, 2 * F3)
                    | false => match Nat.beq kUse 1 with
                      | true => (nmax (2 * F1) (H1' + 1), nmax (2 * F2) H2', nmax (2 * F3) H3')
                      | false => match Nat.beq kUse 2 with
                        | true => (nmax (2 * F1) (H1' + 4), nmax (2 * F2) (H2' + 4), nmax (2 * F3) H3')
                        | false => (nmax (2 * F1) (H1' + 8), nmax (2 * F2) (H2' + 8), nmax (2 * F3) (H3' + 8))
                  smallRows q isLt23 a1Init a2Init a3Init Ls1Num Ls1Den Ls2Num Ls2Den
                    rem (r + 1) (D * 2) wNew (p1 :: a1) (p2v :: a2) (p3 :: a3)
                    F1' F2' F3' H1' H2' H3'

def checkSmall (q d : ℕ) : Bool :=
  let isLt23 := Nat.ble q 22
  let (wInit, Lnum, Lden) := match isLt23 with
    | false => ([(S, S), (S, S), (0, 0), (0, 0), (0, 0)], 1, 1)
    | true =>
      let a1n := 5; let a1d := 8
      let a2n := a1n * (q - 1) * d; let a2d := a1d * (d + 1) * (d + 1)
      let a3n := a2n * (q - 2) * (d + 1); let a3d := a2d * (d + 2) * (d + 2)
      let a4n := a3n * (q - 3) * (d + 2); let a4d := a3d * (d + 3) * (d + 3)
      let m1 := (d + 1) * (d + 1) * (d + 2) * (d + 2) * (d + 3) * (d + 3)
      let m2 := (d + 2) * (d + 2) * (d + 3) * (d + 3)
      let m3 := (d + 3) * (d + 3)
      let Lnum := a1n * m1 + a2n * m2 + a3n * m3 + a4n
      let Lden := a4d
      let g := Nat.gcd Lnum Lden
      ([(S, S), pairQ a1n a1d, pairQ a2n a2d, pairQ a3n a3d, pairQ a4n a4d], Lnum / g, Lden / g)
  match Nat.ble Lnum Lden with
  | false => false
  | true =>
    let s1n := q - 1; let s1d := q
    let s2n := q * q - q - 4; let s2d := q * (q + 1)
    let s3n := q * q * q - 9 * q - 24; let s3d := q * (q + 1) * (q + 2)
    let a1Init := pairQ Lnum Lden
    let a2Init := pairQ (Lnum * s2n) (Lden * s2d)
    let a3Init := pairQ (Lnum * s3n) (Lden * s3d)
    smallRows q isLt23 a1Init a2Init a3Init (Lnum * s1n) (Lden * s1d) (Lnum * s2n) (Lden * s2d)
      d 1 1 wInit [] [] [] 0 0 0 0 0 0

/-! ### Mathematical parameters for 15 ≤ q ≤ 23 -/

def lamSmall (q d : ℕ) (j : ℕ) : ℚ :=
  if q ≤ 22 then
    if j = 1 then 5 / 8
    else if j = 2 then
      (5 * ((q - 1 : ℕ) : ℚ) * (d : ℚ)) / (8 * ((d + 1 : ℕ) : ℚ) ^ 2)
    else if j = 3 then
      (5 * ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) * (d : ℚ) * ((d + 1 : ℕ) : ℚ)) /
        (8 * ((d + 1 : ℕ) : ℚ) ^ 2 * ((d + 2 : ℕ) : ℚ) ^ 2)
    else if j = 4 then
      (5 * ((q - 1 : ℕ) : ℚ) * ((q - 2 : ℕ) : ℚ) * ((q - 3 : ℕ) : ℚ) *
        (d : ℚ) * ((d + 1 : ℕ) : ℚ) * ((d + 2 : ℕ) : ℚ)) /
        (8 * ((d + 1 : ℕ) : ℚ) ^ 2 * ((d + 2 : ℕ) : ℚ) ^ 2 * ((d + 3 : ℕ) : ℚ) ^ 2)
    else 0
  else
    if j = 1 then 1 else 0

def polSmall (isLt23 : Bool) (r : ℕ) : ℕ :=
  if isLt23 then min (r / 4) 3 else if 8 ≤ r then 3 else 0

/-! ### Soundness of zipUpdateW, innerLoop, smallRows, checkSmall -/

lemma zipUpdateW_length (n : ℕ) (w aList : List (ℕ × ℕ)) (i : ℕ) :
    (zipUpdateW n w aList i).length = w.length := by
  induction w generalizing aList i with
  | nil => simp [zipUpdateW]
  | cons p ws ih =>
    cases aList with
    | nil => simp [zipUpdateW]
    | cons q as => simp [zipUpdateW, ih]

lemma zipUpdateW_sound (n : ℕ) (w aList : List (ℕ × ℕ)) (i0 : ℕ)
    (fw fa : ℕ → ℚ)
    (hw : ∀ t (ht : t < w.length), Encloses (w[t]) (fw (i0 + t)))
    (ha : ∀ t (ht : t < aList.length), Encloses (aList[t]) (fa (i0 + t)))
    (hni : ∀ t, t < aList.length → i0 + t < n) :
    ∀ t (ht : t < (zipUpdateW n w aList i0).length),
      Encloses ((zipUpdateW n w aList i0)[t])
        (fw (i0 + t) + if t < aList.length then fa (i0 + t) / ((n - (i0 + t) : ℕ) : ℚ) else 0) := by
  induction w generalizing aList i0 with
  | nil => intro t ht; simp [zipUpdateW] at ht
  | cons p ws ih =>
    cases aList with
    | nil =>
      intro t ht
      simp only [zipUpdateW, List.length_nil, Nat.not_lt_zero, ↓reduceIte, add_zero]
      exact hw t (by simpa [zipUpdateW] using ht)
    | cons q as =>
      rcases p with ⟨x, y⟩
      rcases q with ⟨lo, hi⟩
      intro t ht
      cases t with
      | zero =>
        simp only [zipUpdateW, List.getElem_cons_zero, add_zero, List.length_cons,
          Nat.zero_lt_succ, ↓reduceIte]
        have hpos : 0 < n - i0 := by have := hni 0 (by simp); omega
        have hwx : Encloses (x, y) (fw (i0 + 0)) := hw 0 (by simp)
        have hax : Encloses (lo, hi) (fa (i0 + 0)) := ha 0 (by simp)
        simpa using hwx.add (encloses_div_nat hpos hax)
      | succ t' =>
        simp only [zipUpdateW, List.getElem_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
        have hstep := ih as (i0 + 1)
          (fun k hk => by
            have := hw (k + 1) (by simp; omega)
            simpa [show i0 + (k + 1) = (i0 + 1) + k by omega] using this)
          (fun k hk => by
            have := ha (k + 1) (by simp; omega)
            simpa [show i0 + (k + 1) = (i0 + 1) + k by omega] using this)
          (fun k hk => by
            have := hni (k + 1) (by simp; omega)
            omega)
          t' (by simpa [zipUpdateW] using ht)
        simpa [show (i0 + 1) + t' = i0 + (t' + 1) by omega] using hstep

def CtermG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (m i : ℕ) : ℚ :=
  ((i - 1 : ℕ) : ℚ) * UUG q lam pol m i +
    ffG q lam pol m (m + 2 - i) *
      max ((i : ℚ) * VVG q lam pol m i - ((i - 1 : ℕ) : ℚ) * UUG q lam pol m i) 0

def TbaseTermG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (m i : ℕ) : ℚ :=
  (1 - ((2 : ℚ) ^ (i - 1))⁻¹) * UUG q lam pol m i

def TdTermG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (m K i : ℕ) : ℚ :=
  (if m + 2 - i ≤ K then ((2 : ℚ) ^ (i - 1))⁻¹ * UUG q lam pol m i else 0) +
    zzG q lam pol m K (m + 2 - i) * max (VVG q lam pol m i - UUG q lam pol m i) 0

lemma CCG_eq_sum_CtermG (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (m : ℕ) :
    CCG q lam pol m = (∑ i ∈ Finset.Ico 2 (m + 2), CtermG q lam pol m i) / ((q + m + 1 : ℕ) : ℚ) := by
  unfold CCG CvalG CtermG UUG VVG ffG
  have hI : Finset.Icc 2 (m + 1) = Finset.Ico 2 (m + 2) := by
    ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, div_eq_inv_mul]; push_cast; ring

lemma TTG_eq_sum_Tbase_Td (q : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ) (m K : ℕ) :
    TTG q lam pol m K =
      (∑ i ∈ Finset.Ico 2 (m + 2), TbaseTermG q lam pol m i) +
      (∑ i ∈ Finset.Ico 2 (m + 2), TdTermG q lam pol m K i) := by
  unfold TTG TvalG TbaseTermG TdTermG UUG VVG zzG
  have hI : Finset.Icc 2 (m + 1) = Finset.Ico 2 (m + 2) := by
    ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [hI, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hK : K < m + 2 - i
  · rw [if_pos hK, if_neg (by omega)]; ring
  · rw [if_neg hK, if_pos (by omega)]; ring

def InnerOK (q m : ℕ) (lam : ℕ → ℚ) (pol : ℕ → ℕ)
    (res : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  Encloses (res.1, res.2.1) (∑ i ∈ Finset.Ico 2 (m + 2), CtermG q lam pol m i) ∧
  Encloses (res.2.2.1, res.2.2.2.1) (∑ i ∈ Finset.Ico 2 (m + 2), TbaseTermG q lam pol m i) ∧
  Encloses (res.2.2.2.2.1, res.2.2.2.2.2.1) (∑ i ∈ Finset.Ico 2 (m + 2), TdTermG q lam pol m 1 i) ∧
  Encloses (res.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.1) (∑ i ∈ Finset.Ico 2 (m + 2), TdTermG q lam pol m 2 i) ∧
  Encloses (res.2.2.2.2.2.2.2.2.1, res.2.2.2.2.2.2.2.2.2) (∑ i ∈ Finset.Ico 2 (m + 2), TdTermG q lam pol m 3 i)

lemma innerLoop_sound {q m F1 F2 F3 H1 H2 H3 : ℕ} {lam : ℕ → ℚ} {pol : ℕ → ℕ}
    (hq : 4 ≤ q)
    (hF1 : (F1 : ℚ) = (2 : ℚ) ^ m * ffG q lam pol m 1)
    (hF2 : (F2 : ℚ) = (2 : ℚ) ^ m * ffG q lam pol m 2)
    (hF3 : (F3 : ℚ) = (2 : ℚ) ^ m * ffG q lam pol m 3)
    (hH1 : (H1 : ℚ) = HbaseG q lam pol m 1)
    (hH2 : (H2 : ℚ) = HbaseG q lam pol m 2)
    (hH3 : (H3 : ℚ) = HbaseG q lam pol m 3) :
    ∀ (rem j p2 c : ℕ) (wlist : List (ℕ × ℕ)) (cl ch tl th dl1 dh1 dl2 dh2 dl3 dh3 : ℕ),
      1 ≤ j →
      rem + j = m + 1 →
      p2 = 2 ^ j →
      c = (q + m).choose (j - 1) →
      rem + 1 ≤ wlist.length →
      (∀ t (ht : t < wlist.length), Encloses (wlist[t]) (wwG q lam pol m (j + t))) →
      Encloses (cl, ch) (∑ i ∈ Finset.Ico 2 (j + 1), CtermG q lam pol m i) →
      Encloses (tl, th) (∑ i ∈ Finset.Ico 2 (j + 1), TbaseTermG q lam pol m i) →
      Encloses (dl1, dh1) (∑ i ∈ Finset.Ico 2 (j + 1), TdTermG q lam pol m 1 i) →
      Encloses (dl2, dh2) (∑ i ∈ Finset.Ico 2 (j + 1), TdTermG q lam pol m 2 i) →
      Encloses (dl3, dh3) (∑ i ∈ Finset.Ico 2 (j + 1), TdTermG q lam pol m 3 i) →
      InnerOK q m lam pol (innerLoop (m + 1) (q + (m + 1)) (2 ^ m) F1 F2 F3 H1 H2 H3
        rem j p2 c wlist cl ch tl th dl1 dh1 dl2 dh2 dl3 dh3) := by
  intro rem
  induction rem with
  | zero =>
    intro j p2 c wlist cl ch tl th dl1 dh1 dl2 dh2 dl3 dh3
      _ hjm _ _ _ _ hC hT hD1 hD2 hD3
    have hj : j + 1 = m + 2 := by omega
    rw [hj] at hC hT hD1 hD2 hD3
    simp only [innerLoop, InnerOK]
    exact ⟨hC, hT, hD1, hD2, hD3⟩
  | succ rem ih =>
    intro j p2 c wlist cl ch tl th dl1 dh1 dl2 dh2 dl3 dh3
      hj1 hjm hp2 hc hwlen hw hC hT hD1 hD2 hD3
    subst hp2
    cases wlist with
    | nil => simp at hwlen
    | cons p wtail =>
      rcases p with ⟨xj, yj⟩
      have hwtlen : rem + 1 ≤ wtail.length := by simp at hwlen; omega
      have hDpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
      have hc'_eq : c * (q + (m + 1) - j) / j = (q + m).choose j := by
        rw [hc, show q + (m + 1) - j = (q + m) - (j - 1) by omega]
        have hstep := choose_step_nat (q + m) (j - 1)
        simpa [show j - 1 + 1 = j by omega] using hstep
      have hc'_pos : 0 < (q + m).choose j := Nat.choose_pos (by omega)
      have hU : Encloses ((xj * 2 ^ j) / (q + m).choose j, ceilDiv (yj * 2 ^ j) ((q + m).choose j))
          (UUG q lam pol m (j + 1)) := by
        have hwj : Encloses (xj, yj) (wwG q lam pol m j) := by
          have := hw 0 (by simp)
          simpa only [List.getElem_cons_zero, add_zero] using this
        have hsc := encloses_scale_div (m := 2 ^ j) hc'_pos hwj
        simpa [UUG, UvalG, wwG, Nat.cast_pow] using hsc
      set A := (xj * 2 ^ j) / (q + m).choose j
      set B := ceilDiv (yj * 2 ^ j) ((q + m).choose j)
      have hp2_ge1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      have hTbase_step : Encloses (A - ceilDiv B (2 ^ j), B - A / 2 ^ j) (TbaseTermG q lam pol m (j + 1)) := by
        have h1 := encloses_one_sub_inv_mul hp2_ge1 hU
        simpa [TbaseTermG, Nat.cast_pow] using h1
      have hT_next : Encloses (tl + (A - ceilDiv B (2 ^ j)), th + (B - A / 2 ^ j))
          (∑ i ∈ Finset.Ico 2 (j + 2), TbaseTermG q lam pol m i) := by
        rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
        exact hT.add hTbase_step
      have hC_jU : Encloses (j * A, j * B) (((j + 1 - 1 : ℕ) : ℚ) * UUG q lam pol m (j + 1)) := by
        simpa using hU.mul_nat j
      have hwt_enc : ∀ t (ht : t < wtail.length), Encloses (wtail[t]) (wwG q lam pol m ((j + 1) + t)) := by
        intro t ht
        have := hw (t + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ, show j + (t + 1) = (j + 1) + t by omega] using this
      set l := m + 1 - j
      have hl_eq : m + 2 - (j + 1) = l := by omega
      have hstep_inner : innerLoop (m + 1) (q + (m + 1)) (2 ^ m) F1 F2 F3 H1 H2 H3
          (rem + 1) j (2 ^ j) c ((xj, yj) :: wtail) cl ch tl th dl1 dh1 dl2 dh2 dl3 dh3 =
          match Nat.ble l 3 with
          | false =>
            innerLoop (m + 1) (q + (m + 1)) (2 ^ m) F1 F2 F3 H1 H2 H3 rem (j + 1) (2 ^ j * 2) ((q + m).choose j) wtail
              (cl + j * A) (ch + j * B) (tl + (A - ceilDiv B (2 ^ j))) (th + (B - A / 2 ^ j))
              dl1 dh1 dl2 dh2 dl3 dh3
          | true =>
            let (xi, yi) := match wtail with | p :: _ => p | [] => (0, 0)
            let i := j + 1
            let e := (q + m).choose j * (q + (m + 1) - i) / i
            let X := (xi * 2 ^ j) / e
            let Y := ceilDiv (yi * 2 ^ j) e
            let Fl := match Nat.beq l 1 with | true => F1 | false => match Nat.beq l 2 with | true => F2 | false => F3
            let Hl := match Nat.beq l 1 with | true => H1 | false => match Nat.beq l 2 with | true => H2 | false => H3
            let cl2 := cl + j * A + (Fl * (i * X - j * B)) / 2 ^ m
            let ch2 := ch + j * B + ceilDiv (Fl * (i * Y - j * A)) (2 ^ m)
            let dXB := X - B
            let dYA := Y - A
            let Aj := A / 2 ^ j
            let Bj := ceilDiv B (2 ^ j)
            let (dl1', dh1') := match Nat.beq l 1 with
              | true => (dl1 + (Hl + 1) * dXB / 2 ^ m + Aj, dh1 + ceilDiv ((Hl + 1) * dYA) (2 ^ m) + Bj)
              | false => (dl1 + Hl * dXB / 2 ^ m, dh1 + ceilDiv (Hl * dYA) (2 ^ m))
            let (dl2', dh2') := match Nat.ble l 2 with
              | true => (dl2 + (Hl + 4) * dXB / 2 ^ m + Aj, dh2 + ceilDiv ((Hl + 4) * dYA) (2 ^ m) + Bj)
              | false => (dl2 + Hl * dXB / 2 ^ m, dh2 + ceilDiv (Hl * dYA) (2 ^ m))
            let dl3' := dl3 + (Hl + 8) * dXB / 2 ^ m + Aj
            let dh3' := dh3 + ceilDiv ((Hl + 8) * dYA) (2 ^ m) + Bj
            innerLoop (m + 1) (q + (m + 1)) (2 ^ m) F1 F2 F3 H1 H2 H3 rem (j + 1) (2 ^ j * 2) ((q + m).choose j) wtail
              cl2 ch2 (tl + (A - ceilDiv B (2 ^ j))) (th + (B - A / 2 ^ j))
              dl1' dh1' dl2' dh2' dl3' dh3' := by
        simp only [innerLoop, hc'_eq]; rfl
      rw [hstep_inner]; clear hstep_inner
      cases hble : Nat.ble l 3 with
      | false =>
        have hl4 : 4 ≤ l := by
          have := (ble_false_iff_lt l 3).mp hble; omega
        have hC_step : CtermG q lam pol m (j + 1) = ((j + 1 - 1 : ℕ) : ℚ) * UUG q lam pol m (j + 1) := by
          unfold CtermG
          rw [hl_eq, ffG_eq_zero_of_out q lam pol (Or.inr hl4), zero_mul, add_zero]
        have hC_next : Encloses (cl + j * A, ch + j * B)
            (∑ i ∈ Finset.Ico 2 (j + 2), CtermG q lam pol m i) := by
          rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega), hC_step]
          exact hC.add hC_jU
        have hTd_zero : ∀ K, K ≤ 3 → TdTermG q lam pol m K (j + 1) = 0 := by
          intro K hK
          unfold TdTermG
          rw [hl_eq, if_neg (by omega), zzG_eq_zero_of_out q lam pol (Or.inr hl4), zero_mul, add_zero]
        have hD1_next : Encloses (dl1, dh1) (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 1 i) := by
          rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega), hTd_zero 1 (by omega), add_zero]
          exact hD1
        have hD2_next : Encloses (dl2, dh2) (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 2 i) := by
          rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega), hTd_zero 2 (by omega), add_zero]
          exact hD2
        have hD3_next : Encloses (dl3, dh3) (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 3 i) := by
          rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega), hTd_zero 3 (by omega), add_zero]
          exact hD3
        exact ih (j + 1) (2 ^ j * 2) ((q + m).choose j) wtail
          (cl + j * A) (ch + j * B) (tl + (A - ceilDiv B (2 ^ j))) (th + (B - A / 2 ^ j))
          dl1 dh1 dl2 dh2 dl3 dh3
          (by omega) (by omega) (by rw [pow_succ]) (by simp) hwtlen hwt_enc
          hC_next hT_next hD1_next hD2_next hD3_next
      | true =>
        have hl3 : l ≤ 3 := (ble_iff_le l 3).mp hble
        have hl1 : 1 ≤ l := by omega
        cases wtail with
        | nil => simp at hwtlen
        | cons p2pair wtail2 =>
          rcases p2pair with ⟨xi, yi⟩
          have he_eq : (q + m).choose j * (q + (m + 1) - (j + 1)) / (j + 1) = (q + m).choose (j + 1) := by
            rw [show q + (m + 1) - (j + 1) = (q + m) - j by omega]
            exact choose_step_nat (q + m) j
          have he_pos : 0 < (q + m).choose (j + 1) := Nat.choose_pos (by omega)
          have hV : Encloses ((xi * 2 ^ j) / (q + m).choose (j + 1), ceilDiv (yi * 2 ^ j) ((q + m).choose (j + 1)))
              (VVG q lam pol m (j + 1)) := by
            have hwi : Encloses (xi, yi) (wwG q lam pol m (j + 1)) := by
              have := hwt_enc 0 (by simp)
              simpa only [List.getElem_cons_zero, add_zero] using this
            have hsc := encloses_scale_div (m := 2 ^ j) he_pos hwi
            simpa only [VVG, VvalG, wwG, Nat.cast_pow, Nat.cast_ofNat, Nat.add_sub_cancel] using hsc
          let X := (xi * 2 ^ j) / (q + m).choose (j + 1)
          let Y := ceilDiv (yi * 2 ^ j) ((q + m).choose (j + 1))
          let Fl := match Nat.beq l 1 with | true => F1 | false => match Nat.beq l 2 with | true => F2 | false => F3
          let Hl := match Nat.beq l 1 with | true => H1 | false => match Nat.beq l 2 with | true => H2 | false => H3
          have hFl_eq : ((Fl : ℚ) / ((2 ^ m : ℕ) : ℚ)) = ffG q lam pol m l := by
            have h2pos : ((2 : ℚ) ^ m) ≠ 0 := by positivity
            have hcase : (Fl : ℚ) = (2 : ℚ) ^ m * ffG q lam pol m l := by
              rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with hlv | hlv | hlv
              · dsimp only [Fl]; rw [hlv]; exact hF1
              · dsimp only [Fl]; rw [hlv]; exact hF2
              · dsimp only [Fl]; rw [hlv]; exact hF3
            rw [hcase, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ h2pos]
          have hHl_eq : (Hl : ℚ) = HbaseG q lam pol m l := by
            rcases (by omega : l = 1 ∨ l = 2 ∨ l = 3) with hlv | hlv | hlv
            · dsimp only [Hl]; rw [hlv]; exact hH1
            · dsimp only [Hl]; rw [hlv]; exact hH2
            · dsimp only [Hl]; rw [hlv]; exact hH3
          have hzz_eq : ∀ K, zzG q lam pol m K l =
              (((Hl + (if l ≤ K then (if K = 1 then 1 else if K = 2 then 4 else if K = 3 then 8 else 0) else 0) : ℕ) : ℚ) /
                ((2 ^ m : ℕ) : ℚ)) := by
            intro K
            unfold zzG zValG HsumValG
            rw [if_pos ⟨hl1, hl3⟩]
            change ((2 : ℚ) ^ m)⁻¹ * ((if l ≤ K then uVal K else 0) + HbaseG q lam pol m l) = _
            rw [← hHl_eq, Nat.cast_pow, div_eq_inv_mul]
            push_cast
            congr 1
            by_cases hlk : l ≤ K
            · rw [if_pos hlk, if_pos hlk]
              rcases K with _ | _ | _ | _ | K <;> simp [uVal] <;> ring
            · rw [if_neg hlk, if_neg hlk]; simp
          have hmaxC : Encloses ((j + 1) * X - j * B, (j + 1) * Y - j * A)
              (max (((j + 1 : ℕ) : ℚ) * VVG q lam pol m (j + 1) - ((j : ℕ) : ℚ) * UUG q lam pol m (j + 1)) 0) :=
            encloses_nat_sub_max (hV.mul_nat (j + 1)) (hU.mul_nat j)
          have hC_extra : Encloses ((Fl * ((j + 1) * X - j * B)) / 2 ^ m,
              ceilDiv (Fl * ((j + 1) * Y - j * A)) (2 ^ m))
              (ffG q lam pol m l *
                max (((j + 1 : ℕ) : ℚ) * VVG q lam pol m (j + 1) - ((j : ℕ) : ℚ) * UUG q lam pol m (j + 1)) 0) := by
            rw [← hFl_eq]
            exact encloses_mul_div_nat (m := Fl) hDpos hmaxC
          have hC_next : Encloses (cl + j * A + (Fl * ((j + 1) * X - j * B)) / 2 ^ m,
              ch + j * B + ceilDiv (Fl * ((j + 1) * Y - j * A)) (2 ^ m))
              (∑ i ∈ Finset.Ico 2 (j + 2), CtermG q lam pol m i) := by
            rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
            have hCt : CtermG q lam pol m (j + 1) =
                ((j + 1 - 1 : ℕ) : ℚ) * UUG q lam pol m (j + 1) +
                ffG q lam pol m l * max (((j + 1 : ℕ) : ℚ) * VVG q lam pol m (j + 1) - ((j : ℕ) : ℚ) * UUG q lam pol m (j + 1)) 0 := by
              unfold CtermG; rw [hl_eq]; rfl
            rw [hCt]
            have h1 := (hC.add hC_jU).add hC_extra
            simpa [add_assoc] using h1
          have hmaxT : Encloses (X - B, Y - A)
              (max (VVG q lam pol m (j + 1) - UUG q lam pol m (j + 1)) 0) :=
            encloses_nat_sub_max hV hU
          have hAjBj : Encloses (A / 2 ^ j, ceilDiv B (2 ^ j)) (((2 : ℚ) ^ j)⁻¹ * UUG q lam pol m (j + 1)) := by
            have h1 := encloses_div_nat (by omega : 0 < 2 ^ j) hU
            simpa [div_eq_inv_mul, Nat.cast_pow] using h1
          have hTd_build : ∀ K cNat,
              (cNat = if l ≤ K then (if K = 1 then 1 else if K = 2 then 4 else if K = 3 then 8 else 0) else 0) →
              Encloses
                ((Hl + cNat) * (X - B) / 2 ^ m + (if l ≤ K then A / 2 ^ j else 0),
                 ceilDiv ((Hl + cNat) * (Y - A)) (2 ^ m) + (if l ≤ K then ceilDiv B (2 ^ j) else 0))
                (TdTermG q lam pol m K (j + 1)) := by
            intro K cNat hcNat
            unfold TdTermG
            rw [hl_eq, hzz_eq K, ← hcNat]
            have hterm2 := encloses_mul_div_nat (m := Hl + cNat) hDpos hmaxT
            by_cases hlk : l ≤ K
            · rw [if_pos hlk, if_pos hlk, if_pos hlk]
              have hsum := hterm2.add hAjBj
              simpa [add_comm] using hsum
            · rw [if_neg hlk, if_neg hlk, if_neg hlk]
              simpa using hterm2
          let d1pair := match Nat.beq l 1 with
            | true => (dl1 + (Hl + 1) * (X - B) / 2 ^ m + A / 2 ^ j,
                       dh1 + ceilDiv ((Hl + 1) * (Y - A)) (2 ^ m) + ceilDiv B (2 ^ j))
            | false => (dl1 + Hl * (X - B) / 2 ^ m,
                        dh1 + ceilDiv (Hl * (Y - A)) (2 ^ m))
          have hD1_next : Encloses (d1pair.1, d1pair.2) (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 1 i) := by
            rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
            cases hbeq1 : Nat.beq l 1
            · have hlne1 : ¬ l ≤ 1 := by have := (beq_false_iff_ne l 1).mp hbeq1; omega
              have ht := hTd_build 1 0 (by simp [hlne1])
              simp only [hlne1, ↓reduceIte, add_zero] at ht
              simpa [d1pair, hbeq1] using hD1.add ht
            · have hleq1 : l ≤ 1 := by have := Nat.eq_of_beq_eq_true hbeq1; omega
              have ht := hTd_build 1 1 (by simp [hleq1])
              simp only [hleq1, ↓reduceIte] at ht
              simpa [d1pair, hbeq1, add_assoc] using hD1.add ht
          let d2pair := match Nat.ble l 2 with
            | true => (dl2 + (Hl + 4) * (X - B) / 2 ^ m + A / 2 ^ j,
                       dh2 + ceilDiv ((Hl + 4) * (Y - A)) (2 ^ m) + ceilDiv B (2 ^ j))
            | false => (dl2 + Hl * (X - B) / 2 ^ m,
                        dh2 + ceilDiv (Hl * (Y - A)) (2 ^ m))
          have hD2_next : Encloses (d2pair.1, d2pair.2) (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 2 i) := by
            rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
            cases hble2 : Nat.ble l 2
            · have hlgt2 : ¬ l ≤ 2 := by have := (ble_false_iff_lt l 2).mp hble2; omega
              have ht := hTd_build 2 0 (by simp [hlgt2])
              simp only [hlgt2, ↓reduceIte, add_zero] at ht
              simpa [d2pair, hble2] using hD2.add ht
            · have hle2 : l ≤ 2 := (ble_iff_le l 2).mp hble2
              have ht := hTd_build 2 4 (by simp [hle2])
              simp only [hle2, ↓reduceIte] at ht
              simpa [d2pair, hble2, add_assoc] using hD2.add ht
          have hD3_next :
              Encloses (dl3 + (Hl + 8) * (X - B) / 2 ^ m + A / 2 ^ j,
                        dh3 + ceilDiv ((Hl + 8) * (Y - A)) (2 ^ m) + ceilDiv B (2 ^ j))
                (∑ i ∈ Finset.Ico 2 (j + 2), TdTermG q lam pol m 3 i) := by
            rw [show j + 2 = (j + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
            have ht := hTd_build 3 8 (by simp [hl3])
            simp only [hl3, ↓reduceIte] at ht
            simpa [add_assoc] using hD3.add ht
          dsimp only
          rw [he_eq]
          exact ih (j + 1) (2 ^ j * 2) ((q + m).choose j) ((xi, yi) :: wtail2)
            (cl + j * A + (Fl * ((j + 1) * X - j * B)) / 2 ^ m)
            (ch + j * B + ceilDiv (Fl * ((j + 1) * Y - j * A)) (2 ^ m))
            (tl + (A - ceilDiv B (2 ^ j))) (th + (B - A / 2 ^ j))
            d1pair.1 d1pair.2 d2pair.1 d2pair.2
            (dl3 + (Hl + 8) * (X - B) / 2 ^ m + A / 2 ^ j)
            (dh3 + ceilDiv ((Hl + 8) * (Y - A)) (2 ^ m) + ceilDiv B (2 ^ j))
            (by omega) (by omega) (by rw [pow_succ]) (by simp) hwtlen hwt_enc
            hC_next hT_next hD1_next hD2_next hD3_next

set_option maxHeartbeats 800000 in
lemma smallRows_sound {q : ℕ} {isLt23 : Bool}
    {a1Init a2Init a3Init : ℕ × ℕ} {Ls1Num Ls1Den Ls2Num Ls2Den : ℕ}
    {lam : ℕ → ℚ}
    (hq : 15 ≤ q)
    (hs1 : (Ls1Num : ℚ) / (Ls1Den : ℚ) = lamSum lam * sVal q 1)
    (hs2 : (Ls2Num : ℚ) / (Ls2Den : ℚ) = lamSum lam * sVal q 2)
    (hLs1den : 0 < Ls1Den) (hLs2den : 0 < Ls2Den)
    (ha1Init : Encloses a1Init (lamSum lam))
    (ha2Init : Encloses a2Init (sVal q 2 * lamSum lam))
    (ha3Init : Encloses a3Init (sVal q 3 * lamSum lam)) :
    ∀ (rem m D : ℕ) (w a1 a2 a3 : List (ℕ × ℕ)) (F1 F2 F3 H1 H2 H3 : ℕ),
      D = 2 ^ m →
      w.length = m + 5 →
      (∀ t (ht : t < w.length), Encloses (w[t]) (wwG q lam (polSmall isLt23) m t)) →
      a1.length = m →
      (∀ t (ht : t < a1.length), Encloses (a1[t]) (aaG q lam (polSmall isLt23) (m - t) 1)) →
      a2.length = m →
      (∀ t (ht : t < a2.length), Encloses (a2[t]) (aaG q lam (polSmall isLt23) (m - t) 2)) →
      a3.length = m →
      (∀ t (ht : t < a3.length), Encloses (a3[t]) (aaG q lam (polSmall isLt23) (m - t) 3)) →
      (F1 : ℚ) = (2 : ℚ) ^ m * ffG q lam (polSmall isLt23) m 1 →
      (F2 : ℚ) = (2 : ℚ) ^ m * ffG q lam (polSmall isLt23) m 2 →
      (F3 : ℚ) = (2 : ℚ) ^ m * ffG q lam (polSmall isLt23) m 3 →
      (H1 : ℚ) = HbaseG q lam (polSmall isLt23) m 1 →
      (H2 : ℚ) = HbaseG q lam (polSmall isLt23) m 2 →
      (H3 : ℚ) = HbaseG q lam (polSmall isLt23) m 3 →
      (∀ k ≤ m, 0 < bbG q lam (polSmall isLt23) k) →
      smallRows q isLt23 a1Init a2Init a3Init Ls1Num Ls1Den Ls2Num Ls2Den
        rem (m + 1) D w a1 a2 a3 F1 F2 F3 H1 H2 H3 = true →
      ∀ k ≤ m + rem, 0 < bbG q lam (polSmall isLt23) k := by
  intro rem
  induction rem with
  | zero =>
    intro m D w a1 a2 a3 F1 F2 F3 H1 H2 H3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb _
    simpa using hb
  | succ rem ih =>
    intro m D w a1 a2 a3 F1 F2 F3 H1 H2 H3
      hD hwlen hw ha1len ha1 ha2len ha2 ha3len ha3 hF1 hF2 hF3 hH1 hH2 hH3 hb hrun
    subst hD
    cases w with
    | nil => simp at hwlen
    | cons bpair wtail =>
      rcases bpair with ⟨bl, bh⟩
      dsimp only [smallRows] at hrun
      have hblbh : Encloses (bl, bh) (bbG q lam (polSmall isLt23) m) := by
        have := hw 0 (by simp)
        simpa [wwG_zero_eq_bbG] using this
      have hwtlen : m + 1 ≤ wtail.length := by simp at hwlen; omega
      have hwt_enc : ∀ t (ht : t < wtail.length),
          Encloses (wtail[t]) (wwG q lam (polSmall isLt23) m (1 + t)) := by
        intro t ht
        have := hw (t + 1) (by simp; omega)
        simpa [add_comm] using this
      have hloop := innerLoop_sound (q := q) (m := m) (pol := polSmall isLt23)
        (by omega) hF1 hF2 hF3 hH1 hH2 hH3
        m 1 2 1 wtail 0 0 0 0 0 0 0 0 0 0
        le_rfl (by omega) (by norm_num) (by simp) hwtlen hwt_enc
        (by simp [encloses_zero]) (by simp [encloses_zero])
        (by simp [encloses_zero]) (by simp [encloses_zero]) (by simp [encloses_zero])
      -- Unpack innerLoop tuple cleanly
      rw [Nat.add_sub_cancel] at hrun
      generalize hres_eq :
        innerLoop (m + 1) (q + (m + 1)) (2 ^ m) F1 F2 F3 H1 H2 H3
          m 1 2 1 wtail 0 0 0 0 0 0 0 0 0 0 = res at hrun hloop
      rcases res with ⟨cl, ch, tl, th, dl1, dh1, dl2, dh2, dl3, dh3⟩
      dsimp only [InnerOK] at hloop
      rcases hloop with ⟨hCenc, hTenc, hD1enc, hD2enc, hD3enc⟩
      have hTT1 : Encloses (tl + dl1, th + dh1) (TTG q lam (polSmall isLt23) m 1) := by
        rw [TTG_eq_sum_Tbase_Td]; exact hTenc.add hD1enc
      have hTT2 : Encloses (tl + dl2, th + dh2) (TTG q lam (polSmall isLt23) m 2) := by
        rw [TTG_eq_sum_Tbase_Td]; exact hTenc.add hD2enc
      have hTT3 : Encloses (tl + dl3, th + dh3) (TTG q lam (polSmall isLt23) m 3) := by
        rw [TTG_eq_sum_Tbase_Td]; exact hTenc.add hD3enc
      -- Extract ok2, ok3 from hrun
      set p1 := match Nat.beq (m + 1) 1 with
        | true => a1Init
        | false =>
          let (lo, hi) := match a1 with | p :: _ => p | [] => (0, 0)
          (nmin lo (bl - th - dh1), nmin hi (bh - tl - dl1))
      set ok2 := match Nat.beq (m + 1) 2 with
        | true =>
          let w1lo := match wtail with | (x, _) :: _ => x | [] => 0
          Nat.ble (S * Ls1Num) (w1lo * Ls1Den)
        | false => true
      set p2v := match Nat.ble (m + 1) 1 with
        | true => (0, 0)
        | false => match Nat.beq (m + 1) 2 with
          | true => a2Init
          | false =>
            let (lo, hi) := match a2 with | p :: _ => p | [] => (0, 0)
            (nmin lo (bl - th - dh2), nmin hi (bh - tl - dl2))
      set ok3 := match Nat.beq (m + 1) 3 with
        | true =>
          match wtail with
          | (w1lo, _) :: (w2lo, _) :: _ =>
            match Nat.ble (S * Ls2Num) (w1lo * Ls2Den) with
            | true => Nat.ble (S * Ls1Num) (w2lo * Ls1Den)
            | false => false
          | _ => false
        | false => true
      set p3 := match Nat.ble (m + 1) 2 with
        | true => (0, 0)
        | false => match Nat.beq (m + 1) 3 with
          | true => a3Init
          | false =>
            let (lo, hi) := match a3 with | p :: _ => p | [] => (0, 0)
            (nmin lo (bl - th - dh3), nmin hi (bh - tl - dl3))
      have hok2 : ok2 = true := by
        cases h : ok2
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
        · rfl
      rw [hok2] at hrun
      have hok3 : ok3 = true := by
        cases h : ok3
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
        · rfl
      rw [hok3] at hrun
      -- Prove Encloses p1/p2v/p3 (aaG (m+1) 1/2/3)
      have hp1_enc : Encloses p1 (aaG q lam (polSmall isLt23) (m + 1) 1) := by
        rw [aaG_succ]; unfold aNextG
        simp only [↓reduceIte]
        by_cases hm0 : m = 0
        · subst hm0; simpa [p1] using ha1Init
        · have hne1 : Nat.beq (m + 1) 1 = false := (beq_false_iff_ne _ _).mpr (by omega)
          rw [if_neg (by omega)]
          cases a1 with
          | nil => simp at ha1len; omega
          | cons ap1 a1t =>
            have ha10 : Encloses ap1 (aaG q lam (polSmall isLt23) m 1) := ha1 0 (by simp)
            have h1 := encloses_max_zero_min_sub ha10 hblbh hTT1
            simpa [p1, hne1, aaG, bbG, TTG] using h1
      have hspos : ∀ t ≤ 3, 0 < sVal q t := (sVal_bounds hq).1
      have hp2_enc : Encloses p2v (aaG q lam (polSmall isLt23) (m + 1) 2) := by
        rw [aaG_succ]; unfold aNextG
        simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        by_cases hm0 : m = 0
        · subst hm0; simpa [p2v] using encloses_zero
        · by_cases hm1 : m = 1
          · subst hm1
            simp only [show ¬ (1 + 1 < 2) by omega, ↓reduceIte]
            have hmin : min (lamSum lam) ((rowG q lam (polSmall isLt23) 1).w 1 / sVal q 1) = lamSum lam := by
              refine min_eq_left ?_
              have hs1pos : 0 < sVal q 1 := hspos 1 (by omega)
              rw [le_div_iff₀ hs1pos]
              cases wtail with
              | nil => simp at hwtlen
              | cons w1p wtail' =>
                rcases w1p with ⟨w1lo, w1hi⟩
                have hble : S * Ls1Num ≤ w1lo * Ls1Den := by
                  have : Nat.ble (S * Ls1Num) (w1lo * Ls1Den) = true := by simpa [ok2] using hok2
                  exact Nat.le_of_ble_eq_true this
                have hw1 : Encloses (w1lo, w1hi) (wwG q lam (polSmall isLt23) 1 1) := hwt_enc 0 (by simp)
                have hq_ineq : (Ls1Num : ℚ) / (Ls1Den : ℚ) ≤ (w1lo : ℚ) / (S : ℚ) := by
                  rw [div_le_div_iff₀ (by exact_mod_cast hLs1den) S_pos]
                  have hnat : ((S * Ls1Num : ℕ) : ℚ) ≤ ((w1lo * Ls1Den : ℕ) : ℚ) := by exact_mod_cast hble
                  push_cast at hnat; linarith
                rw [← hs1]
                exact hq_ineq.trans hw1.1
            rw [hmin]
            simpa [p2v] using ha2Init
          · have hble1 : Nat.ble (m + 1) 1 = false := (ble_false_iff_lt _ _).mpr (by omega)
            have hbeq2 : Nat.beq (m + 1) 2 = false := (beq_false_iff_ne _ _).mpr (by omega)
            rw [if_neg (by omega), if_neg (by omega)]
            cases a2 with
            | nil => simp at ha2len; omega
            | cons ap2 a2t =>
              have ha20 : Encloses ap2 (aaG q lam (polSmall isLt23) m 2) := ha2 0 (by simp)
              have h2 := encloses_max_zero_min_sub ha20 hblbh hTT2
              simpa [p2v, hble1, hbeq2, aaG, bbG, TTG] using h2
      have hp3_enc : Encloses p3 (aaG q lam (polSmall isLt23) (m + 1) 3) := by
        rw [aaG_succ]; unfold aNextG
        simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
        by_cases hm1 : m ≤ 1
        · have hble2 : Nat.ble (m + 1) 2 = true := (ble_iff_le _ _).mpr (by omega)
          rw [if_pos (by omega)]
          simpa [p3, hble2] using encloses_zero
        · by_cases hm2 : m = 2
          · subst hm2
            simp only [show ¬ (2 + 1 < 3) by omega, ↓reduceIte]
            have hmin : min (lamSum lam)
                (min ((rowG q lam (polSmall isLt23) 2).w 1 / sVal q 2)
                     ((rowG q lam (polSmall isLt23) 2).w 2 / sVal q 1)) = lamSum lam := by
              cases wtail with
              | nil => simp at hwtlen
              | cons w1p wtail1 =>
                cases wtail1 with
                | nil => simp at hwtlen
                | cons w2p wtail2 =>
                  rcases w1p with ⟨w1lo, w1hi⟩
                  rcases w2p with ⟨w2lo, w2hi⟩
                  have hok3' : (match Nat.ble (S * Ls2Num) (w1lo * Ls2Den) with
                      | true => Nat.ble (S * Ls1Num) (w2lo * Ls1Den)
                      | false => false) = true := by simpa [ok3] using hok3
                  have hble_a : S * Ls2Num ≤ w1lo * Ls2Den := by
                    cases hb1 : Nat.ble (S * Ls2Num) (w1lo * Ls2Den)
                    · rw [hb1] at hok3'; exact absurd hok3' Bool.false_ne_true
                    · exact Nat.le_of_ble_eq_true hb1
                  have hble_b : S * Ls1Num ≤ w2lo * Ls1Den := by
                    have hb1 : Nat.ble (S * Ls2Num) (w1lo * Ls2Den) = true := (ble_iff_le _ _).mpr hble_a
                    rw [hb1] at hok3'
                    exact Nat.le_of_ble_eq_true hok3'
                  have hw1 : Encloses (w1lo, w1hi) (wwG q lam (polSmall isLt23) 2 1) := hwt_enc 0 (by simp)
                  have hw2 : Encloses (w2lo, w2hi) (wwG q lam (polSmall isLt23) 2 2) := hwt_enc 1 (by simp)
                  refine min_eq_left (le_min ?_ ?_)
                  · rw [le_div_iff₀ (hspos 2 (by omega)), ← hs2]
                    have hq_ineq : (Ls2Num : ℚ) / (Ls2Den : ℚ) ≤ (w1lo : ℚ) / (S : ℚ) := by
                      rw [div_le_div_iff₀ (by exact_mod_cast hLs2den) S_pos]
                      have hnat : ((S * Ls2Num : ℕ) : ℚ) ≤ ((w1lo * Ls2Den : ℕ) : ℚ) := by exact_mod_cast hble_a
                      push_cast at hnat; linarith
                    exact hq_ineq.trans hw1.1
                  · rw [le_div_iff₀ (hspos 1 (by omega)), ← hs1]
                    have hq_ineq : (Ls1Num : ℚ) / (Ls1Den : ℚ) ≤ (w2lo : ℚ) / (S : ℚ) := by
                      rw [div_le_div_iff₀ (by exact_mod_cast hLs1den) S_pos]
                      have hnat : ((S * Ls1Num : ℕ) : ℚ) ≤ ((w2lo * Ls1Den : ℕ) : ℚ) := by exact_mod_cast hble_b
                      push_cast at hnat; linarith
                    exact hq_ineq.trans hw2.1
            rw [hmin]
            simpa [p3] using ha3Init
          · have hble2 : Nat.ble (m + 1) 2 = false := (ble_false_iff_lt _ _).mpr (by omega)
            have hbeq3 : Nat.beq (m + 1) 3 = false := (beq_false_iff_ne _ _).mpr (by omega)
            rw [if_neg (by omega), if_neg (by omega)]
            cases a3 with
            | nil => simp at ha3len; omega
            | cons ap3 a3t =>
              have ha30 : Encloses ap3 (aaG q lam (polSmall isLt23) m 3) := ha3 0 (by simp)
              have h3 := encloses_max_zero_min_sub ha30 hblbh hTT3
              simpa [p3, hble2, hbeq3, aaG, bbG, TTG] using h3
      -- Extract kReq, pReq, okZero
      set kReq := match isLt23 with
        | true => nmin ((m + 1) / 4) 3
        | false => match Nat.ble 8 (m + 1) with | true => 3 | false => 0
      have hkReq_eq : kReq = polSmall isLt23 (m + 1) := by
        cases isLt23
        · simp only [kReq, polSmall, Bool.false_eq_true, ↓reduceIte]
          cases h8 : Nat.ble 8 (m + 1)
          · rw [if_neg (by have := (ble_false_iff_lt _ _).mp h8; omega)]
          · rw [if_pos (Nat.le_of_ble_eq_true h8)]
        · simp [kReq, polSmall, nmin_eq]
      have hkReq_le3 : kReq ≤ 3 := by
        rw [hkReq_eq]; cases isLt23
        · simp only [polSmall, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        · simp [polSmall]
      have hkReq_r4 : 1 ≤ kReq → 4 ≤ m + 1 := by
        rw [hkReq_eq]; cases isLt23
        · simp only [polSmall, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        · simp only [polSmall, ↓reduceIte, le_min_iff]; omega
      set pReq := match Nat.beq kReq 1 with
        | true => p1
        | false => match Nat.beq kReq 2 with
          | true => p2v
          | false => match Nat.beq kReq 3 with | true => p3 | false => (0, 0)
      have hpReq_enc : kReq ≠ 0 → Encloses pReq (aaG q lam (polSmall isLt23) (m + 1) kReq) := by
        intro hne
        rcases (by omega : kReq = 1 ∨ kReq = 2 ∨ kReq = 3) with h | h | h
        · have hp : pReq = p1 := by dsimp only [pReq]; rw [h]
          rw [hp, h]; exact hp1_enc
        · have hp : pReq = p2v := by dsimp only [pReq]; rw [h]
          rw [hp, h]; exact hp2_enc
        · have hp : pReq = p3 := by dsimp only [pReq]; rw [h]
          rw [hp, h]; exact hp3_enc
      set okZero := match Nat.beq kReq 0 with
        | true => true
        | false => match Nat.beq pReq.1 0 with
          | true => Nat.beq pReq.2 0
          | false => true
      have hokZero : okZero = true := by
        cases h : okZero
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
        · rfl
      rw [hokZero] at hrun
      set tup := match Nat.beq kReq 0 with
        | true => (0, (0, 0), ([] : List (ℕ × ℕ)))
        | false => match Nat.beq pReq.1 0 with
          | true => (0, (0, 0), [])
          | false =>
            let al := match Nat.beq kReq 1 with
              | true => a1
              | false => match Nat.beq kReq 2 with | true => a2 | false => a3
            (kReq, pReq, al)
      set kUse := tup.1
      set pUse := tup.2.1
      set aList := tup.2.2
      have hkUse_eq : kUse = kActG q lam (polSmall isLt23) (m + 1) := by
        unfold kActG
        rw [← hkReq_eq]
        by_cases hk0 : kReq = 0
        · simp [kUse, tup, hk0]
        · have hne0 : Nat.beq kReq 0 = false := (beq_false_iff_ne _ _).mpr hk0
          have hpE := hpReq_enc hk0
          by_cases hp10 : pReq.1 = 0
          · have hp20 : pReq.2 = 0 := by
              have h1 : Nat.beq pReq.2 0 = true := by simpa [okZero, hne0, hp10] using hokZero
              exact Nat.eq_of_beq_eq_true h1
            have hle0 : aaG q lam (polSmall isLt23) (m + 1) kReq ≤ 0 := by
              have := hpE.2; rw [hp20] at this; simpa using this
            rw [if_neg (by intro h; linarith [h.2.2.2])]
            simp [kUse, tup, hne0, hp10]
          · have hpos : 0 < aaG q lam (polSmall isLt23) (m + 1) kReq :=
              lt_of_lt_of_le (div_pos (by exact_mod_cast (by omega : 0 < pReq.1)) S_pos) hpE.1
            have hcond : 1 ≤ kReq ∧ kReq ≤ 3 ∧ 4 ≤ m + 1 ∧ 0 < aaG q lam (polSmall isLt23) (m + 1) kReq :=
              ⟨by omega, hkReq_le3, hkReq_r4 (by omega), hpos⟩
            rw [if_pos hcond]
            have hne_p1 : Nat.beq pReq.1 0 = false := (beq_false_iff_ne _ _).mpr hp10
            simp [kUse, tup, hne0, hne_p1]
      have hpUse_enc : Encloses pUse
          (if kActG q lam (polSmall isLt23) (m + 1) = 0 then 0
           else aaG q lam (polSmall isLt23) (m + 1) (kActG q lam (polSmall isLt23) (m + 1))) := by
        rw [← hkUse_eq]
        by_cases hk0 : kReq = 0
        · simp [kUse, pUse, tup, hk0, encloses_zero]
        · have hne0 : Nat.beq kReq 0 = false := (beq_false_iff_ne _ _).mpr hk0
          by_cases hp10 : pReq.1 = 0
          · simp [kUse, pUse, tup, hne0, hp10, encloses_zero]
          · have hne_p1 : Nat.beq pReq.1 0 = false := (beq_false_iff_ne _ _).mpr hp10
            simp only [kUse, pUse, tup, hne0, hne_p1, hk0, ↓reduceIte]
            exact hpReq_enc hk0
      -- Extract guards for bLo, bHi and next step hrun_next
      set n := q + (m + 1)
      set numLo := (n - 1) * bl + pUse.1
      set numHi := (n - 1) * bh + pUse.2
      have hch_lt : ch < numLo := by
        cases h : Nat.ble numLo ch
        · exact (ble_false_iff_lt _ _).mp h
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
      rw [show Nat.ble numLo ch = false from (ble_false_iff_lt _ _).mpr hch_lt] at hrun
      set bLo := (numLo - ch) / n
      have hbLo_ne : bLo ≠ 0 := by
        cases h : Nat.beq bLo 0
        · exact (beq_false_iff_ne _ _).mp h
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
      rw [show Nat.beq bLo 0 = false from (beq_false_iff_ne _ _).mpr hbLo_ne] at hrun
      have hcl_le : cl ≤ numHi := by
        cases h : Nat.ble cl numHi
        · rw [h] at hrun; exact absurd hrun Bool.false_ne_true
        · exact Nat.le_of_ble_eq_true h
      rw [show Nat.ble cl numHi = true from (ble_iff_le _ _).mpr hcl_le] at hrun
      set bHi := ceilDiv (numHi - cl) n
      -- Encloses (bLo, bHi) (bbG (m + 1)) and 0 < bbG (m + 1)
      have hb_enc : Encloses (bLo, bHi) (bbG q lam (polSmall isLt23) (m + 1)) := by
        rw [bbG_succ, CCG_eq_sum_CtermG]
        have hact : Encloses (pUse.1, pUse.2) _ := hpUse_enc
        have hnum_enc : Encloses (numLo, numHi)
            (((q + m : ℕ) : ℚ) * bbG q lam (polSmall isLt23) m +
              (if kActG q lam (polSmall isLt23) (m + 1) = 0 then 0
               else aaG q lam (polSmall isLt23) (m + 1) (kActG q lam (polSmall isLt23) (m + 1)))) := by
          have h1 := (hblbh.mul_nat (n - 1)).add hact
          simpa [numLo, numHi, n, show q + (m + 1) - 1 = q + m by omega] using h1
        have hdiff_enc : Encloses (numLo - ch, numHi - cl)
            ((((q + m : ℕ) : ℚ) * bbG q lam (polSmall isLt23) m +
              (if kActG q lam (polSmall isLt23) (m + 1) = 0 then 0
               else aaG q lam (polSmall isLt23) (m + 1) (kActG q lam (polSmall isLt23) (m + 1)))) -
              ∑ i ∈ Finset.Ico 2 (m + 2), CtermG q lam (polSmall isLt23) m i) := by
          constructor
          · rw [Nat.cast_sub (by omega : ch ≤ numLo), sub_div]
            exact sub_le_sub hnum_enc.1 hCenc.2
          · rw [Nat.cast_sub hcl_le, sub_div]
            exact sub_le_sub hnum_enc.2 hCenc.1
        have hdiv := encloses_div_nat (c := n) (by omega : 0 < n) hdiff_enc
        have hrhs :
            ((((q + m : ℕ) : ℚ) * bbG q lam (polSmall isLt23) m +
              (if kActG q lam (polSmall isLt23) (m + 1) = 0 then 0
               else aaG q lam (polSmall isLt23) (m + 1) (kActG q lam (polSmall isLt23) (m + 1)))) -
              ∑ i ∈ Finset.Ico 2 (m + 2), CtermG q lam (polSmall isLt23) m i) / (n : ℚ) =
            ((q + m : ℚ) * bbG q lam (polSmall isLt23) m +
              (if kActG q lam (polSmall isLt23) (m + 1) = 0 then 0
               else aaG q lam (polSmall isLt23) (m + 1) (kActG q lam (polSmall isLt23) (m + 1)))) /
              (q + m + 1 : ℚ) -
            (∑ i ∈ Finset.Ico 2 (m + 2), CtermG q lam (polSmall isLt23) m i) / ((q + m + 1 : ℕ) : ℚ) := by
          have hnQ : (n : ℚ) = (q + m + 1 : ℚ) := by simp [n]; ring
          have hqm : ((q + m : ℕ) : ℚ) = (q + m : ℚ) := by push_cast; rfl
          have hqm1 : ((q + m + 1 : ℕ) : ℚ) = (q + m + 1 : ℚ) := by push_cast; rfl
          rw [hnQ, hqm, hqm1, sub_div]
        rw [← hrhs]; exact hdiv
      have hb_pos_next : 0 < bbG q lam (polSmall isLt23) (m + 1) :=
        lt_of_lt_of_le (div_pos (by exact_mod_cast Nat.pos_of_ne_zero hbLo_ne) S_pos) hb_enc.1
      have hb_next : ∀ k ≤ m + 1, 0 < bbG q lam (polSmall isLt23) k := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hb_pos_next
        · exact hb k (by omega)
      -- Show wNew encloses wwG (m + 1)
      set wNew := (bLo, bHi) :: zipUpdateW n ((bl, bh) :: wtail) aList 1
      have hwNew_len : wNew.length = (m + 1) + 5 := by
        simp [wNew, zipUpdateW_length, hwlen]
      have haList_props :
          (kUse = 0 → aList = []) ∧
          (kUse ≠ 0 → aList.length = m ∧
            ∀ t (ht : t < aList.length), Encloses (aList[t]) (aaG q lam (polSmall isLt23) (m - t) kUse)) := by
        constructor
        · intro hk0
          by_cases hkr : kReq = 0
          · simp [aList, tup, hkr]
          · have hne0 : Nat.beq kReq 0 = false := (beq_false_iff_ne _ _).mpr hkr
            by_cases hp10 : pReq.1 = 0
            · simp [aList, tup, hne0, hp10]
            · have hne_p1 : Nat.beq pReq.1 0 = false := (beq_false_iff_ne _ _).mpr hp10
              have : kUse = kReq := by simp [kUse, tup, hne0, hne_p1]
              omega
        · intro hkne
          have hkr : kReq ≠ 0 := by intro h; simp [kUse, tup, h] at hkne
          have hne0 : Nat.beq kReq 0 = false := (beq_false_iff_ne _ _).mpr hkr
          have hp10 : pReq.1 ≠ 0 := by intro h; simp [kUse, tup, hne0, h] at hkne
          have hne_p1 : Nat.beq pReq.1 0 = false := (beq_false_iff_ne _ _).mpr hp10
          have hkueq : kUse = kReq := by simp [kUse, tup, hne0, hne_p1]
          rw [hkueq]
          rcases (by omega : kReq = 1 ∨ kReq = 2 ∨ kReq = 3) with h | h | h
          · have ha_eq : aList = a1 := by dsimp only [aList, tup]; rw [hne0, hne_p1, h]
            rw [ha_eq, h]; exact ⟨ha1len, ha1⟩
          · have ha_eq : aList = a2 := by dsimp only [aList, tup]; rw [hne0, hne_p1, h]
            rw [ha_eq, h]; exact ⟨ha2len, ha2⟩
          · have ha_eq : aList = a3 := by dsimp only [aList, tup]; rw [hne0, hne_p1, h]
            rw [ha_eq, h]; exact ⟨ha3len, ha3⟩
      have hwNew_enc : ∀ t (ht : t < wNew.length), Encloses (wNew[t]) (wwG q lam (polSmall isLt23) (m + 1) t) := by
        intro t ht
        cases t with
        | zero => simpa [wNew, wwG_zero_eq_bbG] using hb_enc
        | succ t' =>
          simp only [wNew, List.getElem_cons_succ]
          rw [wwG_succ_pos (by omega), ← hkUse_eq]
          have hzip := zipUpdateW_sound n ((bl, bh) :: wtail) aList 1
            (fun i => wwG q lam (polSmall isLt23) m (i - 1))
            (fun i => if kUse = 0 then 0 else aaG q lam (polSmall isLt23) (m + 1 - i) kUse)
            (fun k hk => by simpa using hw k hk)
            (fun k hk => by
              by_cases hku0 : kUse = 0
              · rw [haList_props.1 hku0] at hk; simp at hk
              · rw [if_neg hku0]
                have h := (haList_props.2 hku0).2 k hk
                simpa [show m + 1 - (1 + k) = m - k by omega] using h)
            (fun k hk => by
              by_cases hku0 : kUse = 0
              · rw [haList_props.1 hku0] at hk; simp at hk
              · have := (haList_props.2 hku0).1; omega)
            t' (by simpa [wNew] using ht)
          have hgoal_eq :
              (wwG q lam (polSmall isLt23) m (1 + t' - 1) +
                if t' < aList.length then
                  (if kUse = 0 then 0 else aaG q lam (polSmall isLt23) (m + 1 - (1 + t')) kUse) /
                    ((n - (1 + t') : ℕ) : ℚ)
                else 0) =
              (if t' + 1 < m + 1 then
                wwG q lam (polSmall isLt23) m (t' + 1 - 1) +
                  (if kUse = 0 then 0 else aaG q lam (polSmall isLt23) (m + 1 - (t' + 1)) kUse / ((q + (m + 1 - (t' + 1)) : ℕ) : ℚ))
              else wwG q lam (polSmall isLt23) m (t' + 1 - 1)) := by
            have hsub1 : 1 + t' - 1 = t' := by omega
            have hsub2 : t' + 1 - 1 = t' := by omega
            have hsub3 : m + 1 - (1 + t') = m + 1 - (t' + 1) := by omega
            by_cases hku0 : kUse = 0
            · rw [haList_props.1 hku0]; simp [hku0, hsub1, hsub2]
            · have hlen := (haList_props.2 hku0).1
              rw [hlen, if_neg hku0, if_neg hku0, hsub1, hsub2, hsub3]
              by_cases htm : t' < m
              · have hsub4 : n - (1 + t') = q + (m + 1 - (t' + 1)) := by dsimp only [n]; omega
                rw [if_pos htm, if_pos (by omega), hsub4]
              · rw [if_neg htm, if_neg (by omega), add_zero]
          rwa [hgoal_eq] at hzip
      -- Show H1', H2', H3', F1', F2', F3' equalities
      have hH_next : ∀ (ℓ Hval Fval : ℕ), 1 ≤ ℓ → ℓ ≤ 3 →
          (Hval : ℚ) = HbaseG q lam (polSmall isLt23) m ℓ →
          (Fval : ℚ) = (2 : ℚ) ^ m * ffG q lam (polSmall isLt23) m ℓ →
          ((Hval + Fval : ℕ) : ℚ) = HbaseG q lam (polSmall isLt23) (m + 1) ℓ := by
        intro ℓ Hval Fval h1 h3 hH hF
        rw [HbaseG_succ h1 h3, ← hH, ← hF]; push_cast; rfl
      have hH1' := hH_next 1 H1 F1 (by omega) (by omega) hH1 hF1
      have hH2' := hH_next 2 H2 F2 (by omega) (by omega) hH2 hF2
      have hH3' := hH_next 3 H3 F3 (by omega) (by omega) hH3 hF3
      have hF_step : ∀ (ℓ Fval Hval' cNat : ℕ), 1 ≤ ℓ → ℓ ≤ 3 →
          (Fval : ℚ) = (2 : ℚ) ^ m * ffG q lam (polSmall isLt23) m ℓ →
          (Hval' : ℚ) = HbaseG q lam (polSmall isLt23) (m + 1) ℓ →
          (kUse ≠ 0 → (cNat : ℚ) = if ℓ ≤ kUse then uVal kUse else 0) →
          (((if kUse = 0 then 2 * Fval else nmax (2 * Fval) (Hval' + cNat) : ℕ) : ℚ)) =
            (2 : ℚ) ^ (m + 1) * ffG q lam (polSmall isLt23) (m + 1) ℓ := by
        intro ℓ Fval Hval' cNat h1 h3 hF hH' hc
        rw [ffG_succ, ← hkUse_eq]
        by_cases hku0 : kUse = 0
        · rw [if_pos hku0, if_neg (by omega), pow_succ']
          push_cast; rw [hF]; ring
        · rw [if_neg hku0, if_pos ⟨h1, h3, hku0⟩, nmax_eq, Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
          congr 1
          · rw [pow_succ']; push_cast; rw [hF]; ring
          · unfold zzG zValG HsumValG
            rw [if_pos ⟨h1, h3⟩]
            change ((Hval' + cNat : ℕ) : ℚ) =
              (2 : ℚ) ^ (m + 1) * (((2 : ℚ) ^ (m + 1))⁻¹ *
                ((if ℓ ≤ kUse then uVal kUse else 0) + HbaseG q lam (polSmall isLt23) (m + 1) ℓ))
            have h2pos : ((2 : ℚ) ^ (m + 1)) ≠ 0 := by positivity
            rw [← mul_assoc, mul_inv_cancel₀ h2pos, one_mul, ← hH', ← hc hku0]
            push_cast; ring
      -- Match F1', F2', F3' tuple
      set H1' := H1 + F1
      set H2' := H2 + F2
      set H3' := H3 + F3
      set Ftup := match Nat.beq kUse 0 with
        | true => (2 * F1, 2 * F2, 2 * F3)
        | false => match Nat.beq kUse 1 with
          | true => (nmax (2 * F1) (H1' + 1), nmax (2 * F2) H2', nmax (2 * F3) H3')
          | false => match Nat.beq kUse 2 with
            | true => (nmax (2 * F1) (H1' + 4), nmax (2 * F2) (H2' + 4), nmax (2 * F3) H3')
            | false => (nmax (2 * F1) (H1' + 8), nmax (2 * F2) (H2' + 8), nmax (2 * F3) (H3' + 8))
      have hkUse_le3 : kUse ≤ 3 := by
        by_cases hkr : kReq = 0
        · simp [kUse, tup, hkr]
        · have hne0 : Nat.beq kReq 0 = false := (beq_false_iff_ne _ _).mpr hkr
          by_cases hp10 : pReq.1 = 0
          · simp [kUse, tup, hne0, hp10]
          · have hne_p1 : Nat.beq pReq.1 0 = false := (beq_false_iff_ne _ _).mpr hp10
            simpa [kUse, tup, hne0, hne_p1] using hkReq_le3
      have hF1' : (Ftup.1 : ℚ) = (2 : ℚ) ^ (m + 1) * ffG q lam (polSmall isLt23) (m + 1) 1 := by
        have hcase : kUse = 0 ∨ kUse = 1 ∨ kUse = 2 ∨ kUse = 3 := by omega
        rcases hcase with h | h | h | h
        · simpa [Ftup, h] using hF_step 1 F1 H1' 0 (by omega) (by omega) hF1 hH1' (by omega)
        · simpa [Ftup, h] using hF_step 1 F1 H1' 1 (by omega) (by omega) hF1 hH1' (by simp [h, uVal])
        · simpa [Ftup, h] using hF_step 1 F1 H1' 4 (by omega) (by omega) hF1 hH1' (by simp [h, uVal])
        · simpa [Ftup, h] using hF_step 1 F1 H1' 8 (by omega) (by omega) hF1 hH1' (by simp [h, uVal])
      have hF2' : (Ftup.2.1 : ℚ) = (2 : ℚ) ^ (m + 1) * ffG q lam (polSmall isLt23) (m + 1) 2 := by
        have hcase : kUse = 0 ∨ kUse = 1 ∨ kUse = 2 ∨ kUse = 3 := by omega
        rcases hcase with h | h | h | h
        · simpa [Ftup, h] using hF_step 2 F2 H2' 0 (by omega) (by omega) hF2 hH2' (by omega)
        · simpa [Ftup, h] using hF_step 2 F2 H2' 0 (by omega) (by omega) hF2 hH2' (by simp [h])
        · simpa [Ftup, h] using hF_step 2 F2 H2' 4 (by omega) (by omega) hF2 hH2' (by simp [h, uVal])
        · simpa [Ftup, h] using hF_step 2 F2 H2' 8 (by omega) (by omega) hF2 hH2' (by simp [h, uVal])
      have hF3' : (Ftup.2.2 : ℚ) = (2 : ℚ) ^ (m + 1) * ffG q lam (polSmall isLt23) (m + 1) 3 := by
        have hcase : kUse = 0 ∨ kUse = 1 ∨ kUse = 2 ∨ kUse = 3 := by omega
        rcases hcase with h | h | h | h
        · simpa [Ftup, h] using hF_step 3 F3 H3' 0 (by omega) (by omega) hF3 hH3' (by omega)
        · simpa [Ftup, h] using hF_step 3 F3 H3' 0 (by omega) (by omega) hF3 hH3' (by simp [h])
        · simpa [Ftup, h] using hF_step 3 F3 H3' 0 (by omega) (by omega) hF3 hH3' (by simp [h])
        · simpa [Ftup, h] using hF_step 3 F3 H3' 8 (by omega) (by omega) hF3 hH3' (by simp [h, uVal])
      -- Build ha1', ha2', ha3'
      have ha1' : ∀ t (ht : t < (p1 :: a1).length), Encloses ((p1 :: a1)[t]) (aaG q lam (polSmall isLt23) (m + 1 - t) 1) := by
        intro t ht; cases t with
        | zero => simpa using hp1_enc
        | succ t' => simpa [show m + 1 - (t' + 1) = m - t' by omega] using ha1 t' (by simpa using ht)
      have ha2' : ∀ t (ht : t < (p2v :: a2).length), Encloses ((p2v :: a2)[t]) (aaG q lam (polSmall isLt23) (m + 1 - t) 2) := by
        intro t ht; cases t with
        | zero => simpa using hp2_enc
        | succ t' => simpa [show m + 1 - (t' + 1) = m - t' by omega] using ha2 t' (by simpa using ht)
      have ha3' : ∀ t (ht : t < (p3 :: a3).length), Encloses ((p3 :: a3)[t]) (aaG q lam (polSmall isLt23) (m + 1 - t) 3) := by
        intro t ht; cases t with
        | zero => simpa using hp3_enc
        | succ t' => simpa [show m + 1 - (t' + 1) = m - t' by omega] using ha3 t' (by simpa using ht)
      have hrun_next : smallRows q isLt23 a1Init a2Init a3Init Ls1Num Ls1Den Ls2Num Ls2Den
          rem ((m + 1) + 1) (2 ^ m * 2) wNew (p1 :: a1) (p2v :: a2) (p3 :: a3)
          Ftup.1 Ftup.2.1 Ftup.2.2 H1' H2' H3' = true := hrun
      clear hrun
      have hfin := ih (m + 1) (2 ^ m * 2) wNew (p1 :: a1) (p2v :: a2) (p3 :: a3)
        Ftup.1 Ftup.2.1 Ftup.2.2 H1' H2' H3'
        (by rw [pow_succ]) hwNew_len hwNew_enc
        (by simp [ha1len]) ha1' (by simp [ha2len]) ha2' (by simp [ha3len]) ha3'
        hF1' hF2' hF3' hH1' hH2' hH3' hb_next hrun_next
      intro k hk
      exact hfin k (by omega)

lemma checkSmall_sound {q d : ℕ} (hq1 : 15 ≤ q) (hq2 : q ≤ 23) (hd : 3 ≤ d)
    (h : checkSmall q d = true) :
    ValidLam q d (lamSmall q d) ∧ ∀ k ≤ d, 0 < bbG q (lamSmall q d) (polSmall (Nat.ble q 22)) k := by
  dsimp only [checkSmall] at h
  have hIcc4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide
  have hs1ex := sVal_one_exact (by omega : 1 ≤ q)
  have hs2ex := sVal_two_exact (by omega : 4 ≤ q)
  have hs3ex := sVal_three_exact (by omega : 5 ≤ q)
  by_cases hq22 : q ≤ 22
  · have hble22 : Nat.ble q 22 = true := (ble_iff_le _ _).mpr hq22
    rw [hble22] at h ⊢
    dsimp only at h
    set a1n := 5; set a1d := 8
    set a2n := a1n * (q - 1) * d; set a2d := a1d * (d + 1) * (d + 1)
    set a3n := a2n * (q - 2) * (d + 1); set a3d := a2d * (d + 2) * (d + 2)
    set a4n := a3n * (q - 3) * (d + 2); set a4d := a3d * (d + 3) * (d + 3)
    set m1 := (d + 1) * (d + 1) * (d + 2) * (d + 2) * (d + 3) * (d + 3)
    set m2 := (d + 2) * (d + 2) * (d + 3) * (d + 3)
    set m3 := (d + 3) * (d + 3)
    set Lnum0 := a1n * m1 + a2n * m2 + a3n * m3 + a4n
    set Lden0 := a4d
    set g := Nat.gcd Lnum0 Lden0
    set Lnum := Lnum0 / g
    set Lden := Lden0 / g
    have hLble : Lnum ≤ Lden := by
      cases hle : Nat.ble Lnum Lden
      · rw [hle] at h; exact absurd h Bool.false_ne_true
      · exact Nat.le_of_ble_eq_true hle
    rw [show Nat.ble Lnum Lden = true from (ble_iff_le _ _).mpr hLble] at h
    have hLden0_pos : 0 < Lden0 := by positivity
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right Lnum0 hLden0_pos
    have hLden_pos : 0 < Lden := Nat.div_pos (Nat.le_of_dvd hLden0_pos (Nat.gcd_dvd_right _ _)) hg_pos
    have hLratio : (Lnum : ℚ) / (Lden : ℚ) = (Lnum0 : ℚ) / (Lden0 : ℚ) := by
      have h1 : Lnum * g = Lnum0 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have h2 : Lden * g = Lden0 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hgQ : (g : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hdQ : (Lden : ℚ) ≠ 0 := by exact_mod_cast hLden_pos.ne'
      have hd0Q : (Lden0 : ℚ) ≠ 0 := by exact_mod_cast hLden0_pos.ne'
      have h1Q : (Lnum : ℚ) * (g : ℚ) = (Lnum0 : ℚ) := by exact_mod_cast h1
      have h2Q : (Lden : ℚ) * (g : ℚ) = (Lden0 : ℚ) := by exact_mod_cast h2
      rw [div_eq_div_iff hdQ hd0Q, ← h1Q, ← h2Q]; ring
    have hlam1 : lamSmall q d 1 = (a1n : ℚ) / (a1d : ℚ) := by
      simp [lamSmall, hq22, a1n, a1d]
    have hlam2 : lamSmall q d 2 = (a2n : ℚ) / (a2d : ℚ) := by
      simp only [lamSmall, hq22, ↓reduceIte, OfNat.ofNat_ne_one]
      simp only [a2n, a2d, a1n, a1d]; push_cast; ring
    have hlam3 : lamSmall q d 3 = (a3n : ℚ) / (a3d : ℚ) := by
      simp only [lamSmall, hq22, ↓reduceIte, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      simp only [a3n, a3d, a2n, a2d, a1n, a1d]; push_cast; ring
    have hlam4 : lamSmall q d 4 = (a4n : ℚ) / (a4d : ℚ) := by
      simp only [lamSmall, hq22, ↓reduceIte, show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
        show (4 : ℕ) ≠ 3 by decide]
      simp only [a4n, a4d, a3n, a3d, a2n, a2d, a1n, a1d]; push_cast; ring
    have hlamSum_eq : lamSum (lamSmall q d) = (Lnum : ℚ) / (Lden : ℚ) := by
      rw [hLratio]
      unfold lamSum
      rw [hIcc4]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
      rw [hlam1, hlam2, hlam3, hlam4]
      have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd2 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hd3 : ((d + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [Lnum0, Lden0, m1, m2, m3, a4n, a4d, a3n, a3d, a2n, a2d, a1n, a1d]
      push_cast
      field_simp [hd1, hd2, hd3]
      ring
    have hvalid : ValidLam q d (lamSmall q d) := {
      zero_out := fun j hj => by
        unfold lamSmall; rw [if_pos hq22]
        rcases hj with rfl | h5
        · simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      nonneg := fun j => by
        unfold lamSmall; rw [if_pos hq22]
        split_ifs <;> positivity
      sum_pos := by
        change 0 < lamSum (lamSmall q d)
        rw [hlamSum_eq, hLratio]
        have hpos0 : 0 < Lnum0 := by
          have : 0 < a1n * m1 := by positivity
          omega
        exact div_pos (by exact_mod_cast hpos0) (by exact_mod_cast hLden0_pos)
      sum_le_one := by
        change lamSum (lamSmall q d) ≤ 1
        rw [hlamSum_eq, div_le_one (by exact_mod_cast hLden_pos)]
        exact_mod_cast hLble
      ratio := fun j hj => by
        rcases mem_Icc.mp hj with ⟨hj1, hj3⟩
        have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hd2 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        have hd3 : ((d + 3 : ℕ) : ℚ) ≠ 0 := by positivity
        interval_cases j
        · rw [hlam2, hlam1]
          simp only [a2n, a2d, a1n, a1d, show d + 1 - 1 = d by omega]
          push_cast; field_simp [hd1]; exact le_rfl
        · rw [hlam3, hlam2]
          simp only [a3n, a3d, a2n, a2d, a1n, a1d, show d + 2 - 1 = d + 1 by omega]
          push_cast; field_simp [hd1, hd2]; exact le_rfl
        · rw [hlam4, hlam3]
          simp only [a4n, a4d, a3n, a3d, a2n, a2d, a1n, a1d, show d + 3 - 1 = d + 2 by omega]
          push_cast; field_simp [hd1, hd2, hd3]; exact le_rfl
    }
    refine ⟨hvalid, ?_⟩
    have hLs1 : ((Lnum * (q - 1) : ℕ) : ℚ) / ((Lden * q : ℕ) : ℚ) = lamSum (lamSmall q d) * sVal q 1 := by
      rw [hlamSum_eq, hs1ex, div_mul_div_comm]; push_cast; rfl
    have hLs2 : ((Lnum * (q * q - q - 4) : ℕ) : ℚ) / ((Lden * (q * (q + 1)) : ℕ) : ℚ) =
        lamSum (lamSmall q d) * sVal q 2 := by
      rw [hlamSum_eq, hs2ex, div_mul_div_comm]; push_cast; rfl
    have hLs3 : ((Lnum * (q * q * q - 9 * q - 24) : ℕ) : ℚ) / ((Lden * (q * (q + 1) * (q + 2)) : ℕ) : ℚ) =
        sVal q 3 * lamSum (lamSmall q d) := by
      rw [mul_comm (sVal q 3), hlamSum_eq, hs3ex, div_mul_div_comm]; push_cast; rfl
    have hwInit : ∀ t (ht : t < ([(S, S), pairQ a1n a1d, pairQ a2n a2d, pairQ a3n a3d, pairQ a4n a4d]).length),
        Encloses (([(S, S), pairQ a1n a1d, pairQ a2n a2d, pairQ a3n a3d, pairQ a4n a4d])[t])
          (wwG q (lamSmall q d) (polSmall true) 0 t) := by
      intro t ht
      have ht5 : t < 5 := by simpa using ht
      interval_cases t
      · simpa [wwG_zero] using encloses_one
      · simpa [wwG_zero, hlam1] using pairQ_encloses (num := a1n) (by positivity : 0 < a1d)
      · simpa [wwG_zero, hlam2] using pairQ_encloses (num := a2n) (by positivity : 0 < a2d)
      · simpa [wwG_zero, hlam3] using pairQ_encloses (num := a3n) (by positivity : 0 < a3d)
      · simpa [wwG_zero, hlam4] using pairQ_encloses (num := a4n) (by positivity : 0 < a4d)
    have hrows := smallRows_sound (q := q) (isLt23 := true) (lam := lamSmall q d)
      (by omega) hLs1 hLs2 (by positivity) (by positivity)
      (by rw [hlamSum_eq]; exact pairQ_encloses hLden_pos)
      (by rw [mul_comm (sVal q 2), ← hLs2]; exact pairQ_encloses (by positivity))
      (by rw [← hLs3]; exact pairQ_encloses (by positivity))
      d 0 1 [(S, S), pairQ a1n a1d, pairQ a2n a2d, pairQ a3n a3d, pairQ a4n a4d]
      [] [] [] 0 0 0 0 0 0
      (by norm_num) (by simp) hwInit
      (by simp) (fun _ ht => by simp at ht)
      (by simp) (fun _ ht => by simp at ht)
      (by simp) (fun _ ht => by simp at ht)
      (by simp [ffG_zero]) (by simp [ffG_zero]) (by simp [ffG_zero])
      (by simp [HbaseG, HbaseVal]) (by simp [HbaseG, HbaseVal]) (by simp [HbaseG, HbaseVal])
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; simp [bbG_zero])
      h
    simpa using hrows
  · have hq23 : q = 23 := by omega
    have hble22 : Nat.ble q 22 = false := (ble_false_iff_lt _ _).mpr (by omega)
    rw [hble22] at h ⊢
    dsimp only at h
    have hlam_eq : ∀ j, lamSmall q d j = if j = 1 then 1 else 0 := by
      intro j; unfold lamSmall; rw [if_neg hq22]
    have hlamSum1 : lamSum (lamSmall q d) = 1 := by
      unfold lamSum; rw [hIcc4]
      simp [hlam_eq]
    have hvalid : ValidLam q d (lamSmall q d) := {
      zero_out := fun j hj => by
        rw [hlam_eq]
        rcases hj with rfl | h5
        · simp
        · simp [show j ≠ 1 by omega]
      nonneg := fun j => by rw [hlam_eq]; split_ifs <;> norm_num
      sum_pos := by change 0 < lamSum (lamSmall q d); rw [hlamSum1]; norm_num
      sum_le_one := by change lamSum (lamSmall q d) ≤ 1; rw [hlamSum1]
      ratio := fun j hj => by
        have hj' := mem_Icc.mp hj
        rw [hlam_eq (j + 1), if_neg (by omega), zero_mul, hlam_eq j]
        split_ifs <;> positivity
    }
    refine ⟨hvalid, ?_⟩
    have hLs1 : ((1 * (q - 1) : ℕ) : ℚ) / ((1 * q : ℕ) : ℚ) = lamSum (lamSmall q d) * sVal q 1 := by
      rw [hlamSum1, one_mul, hs1ex]; simp
    have hLs2 : ((1 * (q * q - q - 4) : ℕ) : ℚ) / ((1 * (q * (q + 1)) : ℕ) : ℚ) =
        lamSum (lamSmall q d) * sVal q 2 := by
      rw [hlamSum1, one_mul, hs2ex]; simp [Nat.cast_mul]
    have hLs3 : ((1 * (q * q * q - 9 * q - 24) : ℕ) : ℚ) / ((1 * (q * (q + 1) * (q + 2)) : ℕ) : ℚ) =
        sVal q 3 * lamSum (lamSmall q d) := by
      rw [hlamSum1, mul_one, hs3ex]; simp [Nat.cast_mul]
    have hwInit : ∀ t (ht : t < ([(S, S), (S, S), (0, 0), (0, 0), (0, 0)]).length),
        Encloses (([(S, S), (S, S), (0, 0), (0, 0), (0, 0)])[t])
          (wwG q (lamSmall q d) (polSmall false) 0 t) := by
      intro t ht
      have ht5 : t < 5 := by simpa using ht
      interval_cases t
      · simpa [wwG_zero] using encloses_one
      · simpa [wwG_zero, hlam_eq] using encloses_one
      · simpa [wwG_zero, hlam_eq] using encloses_zero
      · simpa [wwG_zero, hlam_eq] using encloses_zero
      · simpa [wwG_zero, hlam_eq] using encloses_zero
    have hrows := smallRows_sound (q := q) (isLt23 := false) (lam := lamSmall q d)
      (by omega) hLs1 hLs2 (by positivity) (by positivity)
      (by rw [hlamSum1]; simpa using pairQ_encloses (num := 1) (den := 1) (by omega))
      (by rw [mul_comm (sVal q 2), ← hLs2]; exact pairQ_encloses (by positivity))
      (by rw [← hLs3]; exact pairQ_encloses (by positivity))
      d 0 1 [(S, S), (S, S), (0, 0), (0, 0), (0, 0)]
      [] [] [] 0 0 0 0 0 0
      (by norm_num) (by simp) hwInit
      (by simp) (fun _ ht => by simp at ht)
      (by simp) (fun _ ht => by simp at ht)
      (by simp) (fun _ ht => by simp at ht)
      (by simp [ffG_zero]) (by simp [ffG_zero]) (by simp [ffG_zero])
      (by simp [HbaseG, HbaseVal]) (by simp [HbaseG, HbaseVal]) (by simp [HbaseG, HbaseVal])
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; simp [bbG_zero])
      h
    simpa using hrows

def smallPairs : List (ℕ × ℕ) :=
  [(15, 43), (16, 46), (17, 50), (18, 53), (19, 56), (20, 60), (21, 63), (22, 66), (23, 70)]

set_option maxRecDepth 20000 in
lemma small_leaf_ok : checkAll smallPairs checkLeafFail = true := by decide +kernel

set_option maxRecDepth 20000 in
lemma small_ok : checkAll smallPairs checkSmall = true := by decide +kernel

lemma smallPairs_complete : ∀ q, 15 ≤ q → q ≤ 23 → ∃ D, (q, D) ∈ smallPairs ∧ 3 ≤ D := by
  intro q h1 h2
  interval_cases q
  · exact ⟨43, by decide, by omega⟩
  · exact ⟨46, by decide, by omega⟩
  · exact ⟨50, by decide, by omega⟩
  · exact ⟨53, by decide, by omega⟩
  · exact ⟨56, by decide, by omega⟩
  · exact ⟨60, by decide, by omega⟩
  · exact ⟨63, by decide, by omega⟩
  · exact ⟨66, by decide, by omega⟩
  · exact ⟨70, by decide, by omega⟩

theorem case_15_23 {q d : ℕ} (hq1 : 15 ≤ q) (hq2 : q ≤ 23)
    (hleaf : SatisfiesLeafCount d (d + q - 1)) : AdmitsMonotoneEmbedding d (d + q) := by
  obtain ⟨D, hmem, hD3⟩ := smallPairs_complete q hq1 hq2
  have hfail := checkLeafFail_sound (checkAll_sound small_leaf_ok (q, D) hmem)
  have hdD : d ≤ D := d_le_of_leafFail (by omega) hleaf hfail
  obtain ⟨hlam, hpos⟩ := checkSmall_sound hq1 hq2 hD3 (checkAll_sound small_ok (q, D) hmem)
  have hsb := sVal_bounds hq1
  exact OMA.R_mo_168099_R2.shrink hdD (sufficiency_criterion_G (by omega) hD3 hsb.1 hlam hpos)

end OMA.P_mo_168099_R2_H2

theorem OMA.solution : OMA.R_mo_168099_R2.H2 := by
  intro q d hq15 _ hleaf _
  by_cases h23 : q ≤ 23
  · exact OMA.P_mo_168099_R2_H2.case_15_23 hq15 h23 hleaf
  · by_cases h103 : q ≤ 103
    · exact OMA.P_mo_168099_R2_H2.case_24_103 (by omega) h103 hleaf
    · exact OMA.P_mo_168099_R2_H2.case_ge_104 (by omega) hleaf
