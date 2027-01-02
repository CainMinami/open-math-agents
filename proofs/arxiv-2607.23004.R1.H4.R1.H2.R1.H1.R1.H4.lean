import OMAReductions.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1

-- Credit: @Qwert-ly

private def h4Five : List ℕ :=
  [31,62,124,248,341,496,682,992,1364,1984,2728,3968,4681,5456,7936]

private def h4Masks : List ℕ :=
  let G : List (ℕ × ℕ × ℕ) :=
    [(127,73,85),(254,146,170),(508,292,340),(1016,584,680),(2032,1168,1360),
    (2047,1057,1365),(4064,2336,2720),(4094,2114,2730),(5461,4161,4369),(8128,4672,5440),
    (8188,4228,5460)]
  let B : List ℕ := 0 :: (List.range 13).flatMap (fun j => (List.range j).map fun i => 2^j + 2^i)
  let N : List ℕ :=
    [1,2,4,8,16,32,64,128,256,512,1024,2048,4096,7,14,21,28,42,56,84,112,168,224,273,336,448,
    546,672,896,1092,1344,1792,2184,2688,3584,4368,5376,7168,15,30,60,120,240,480,585,
    960,1170,1920,2340,3840,4680,7680,63,126,252,504,1008,2016,4032,8064,255,510,1020,
    2040,4080,8160,4095,8190]
  B ++ N ++ G.flatMap (fun r => [r.1,r.2.1,r.2.2]) ++ h4Five ++
    [511,1022,2044,4088,8176,1023,2046,4092,8184,8191]

private def h4Upper (g : ℕ → ℚ) (q : ℕ) : ℚ :=
  ∑ t ∈ h4Masks.toFinset with q &&& t = q, g t

/- For a progression abcde the positive entries are the progression itself,
   bcd, ac and ce. The negative entries are abcd, bcde, ace and c.
   The key orders progressions by center, breaking ties by increasing step. -/
private structure H4Tile where
  center : ℕ
  key : ℕ
  mid : ℕ
  lhs : ℕ
  rhs : ℕ
  front : ℕ
  back : ℕ
  odd : ℕ
  single : ℕ

private def h4Tile (i : ℕ) : H4Tile :=
  if i = 31 then ⟨2, 9, 14, 5, 20, 15, 30, 21, 4⟩ else
  if i = 62 then ⟨3, 13, 28, 10, 40, 30, 60, 42, 8⟩ else
  if i = 124 then ⟨4, 17, 56, 20, 80, 60, 120, 84, 16⟩ else
  if i = 248 then ⟨5, 21, 112, 40, 160, 120, 240, 168, 32⟩ else
  if i = 341 then ⟨4, 18, 84, 17, 272, 85, 340, 273, 16⟩ else
  if i = 496 then ⟨6, 25, 224, 80, 320, 240, 480, 336, 64⟩ else
  if i = 682 then ⟨5, 22, 168, 34, 544, 170, 680, 546, 32⟩ else
  if i = 992 then ⟨7, 29, 448, 160, 640, 480, 960, 672, 128⟩ else
  if i = 1364 then ⟨6, 26, 336, 68, 1088, 340, 1360, 1092, 64⟩ else
  if i = 1984 then ⟨8, 33, 896, 320, 1280, 960, 1920, 1344, 256⟩ else
  if i = 2728 then ⟨7, 30, 672, 136, 2176, 680, 2720, 2184, 128⟩ else
  if i = 3968 then ⟨9, 37, 1792, 640, 2560, 1920, 3840, 2688, 512⟩ else
  if i = 4681 then ⟨6, 27, 584, 65, 4160, 585, 4680, 4161, 64⟩ else
  if i = 5456 then ⟨8, 34, 1344, 272, 4352, 1360, 5440, 4368, 256⟩ else
  if i = 7936 then ⟨10, 41, 3584, 1280, 5120, 3840, 7680, 5376, 1024⟩ else
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def h4Signed (i : ℕ) (f : ℕ → ℚ) : ℚ :=
  (f i + f (h4Tile i).mid + f (h4Tile i).lhs + f (h4Tile i).rhs) -
    (f (h4Tile i).front + f (h4Tile i).back + f (h4Tile i).odd + f (h4Tile i).single)

private def h4Unit (a t : ℕ) : ℚ := if a = t then 1 else 0

private def h4Vec (i t : ℕ) : ℚ := h4Signed i (fun a => h4Unit a t)

private def h4Bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

private theorem h4Bit_cast (p : Prop) [Decidable p] :
    (h4Bit p : ℚ) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [h4Bit, hp]

/- Compare two natural counts so the finite certificates use no rational arithmetic. -/
private def h4Count (i : ℕ) (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : Bool :=
  (h4Bit (p i) + h4Bit (p (h4Tile i).mid) + h4Bit (p (h4Tile i).lhs) +
    h4Bit (p (h4Tile i).rhs)) ==
  (n + (h4Bit (p (h4Tile i).front) + h4Bit (p (h4Tile i).back) +
    h4Bit (p (h4Tile i).odd) + h4Bit (p (h4Tile i).single)))

private theorem h4Count_spec (i : ℕ) (p : ℕ → Prop) [DecidablePred p] (n : ℕ)
    (h : h4Count i p n = true) :
    h4Signed i (fun a => if p a then 1 else 0) = (n : ℚ) := by
  unfold h4Count at h
  have e := congrArg (fun k : ℕ => (k : ℚ)) (eq_of_beq h)
  simp only [Nat.cast_add, h4Bit_cast] at e
  unfold h4Signed
  exact sub_eq_iff_eq_add.mpr e

private def h4At (i t n : ℕ) : Bool := h4Count i (fun a => a = t) n

private theorem h4At_zero {i t : ℕ} (h : h4At i t 0 = true) : h4Vec i t = 0 :=
  (h4Count_spec i (fun a => a = t) 0 h).trans Nat.cast_zero

private theorem h4At_one {i t : ℕ} (h : h4At i t 1 = true) : h4Vec i t = 1 :=
  (h4Count_spec i (fun a => a = t) 1 h).trans Nat.cast_one

private def h4Present (i : ℕ) : Bool :=
  h4Masks.contains i && (h4Masks.contains (h4Tile i).mid &&
  (h4Masks.contains (h4Tile i).lhs && (h4Masks.contains (h4Tile i).rhs &&
  (h4Masks.contains (h4Tile i).front && (h4Masks.contains (h4Tile i).back &&
  (h4Masks.contains (h4Tile i).odd && h4Masks.contains (h4Tile i).single))))))

private def h4Self (i : ℕ) : Bool :=
  h4At i i 1 && (h4At i (h4Tile i).mid 1 &&
    (h4At i (h4Tile i).lhs 1 && (h4At i (h4Tile i).rhs 1 &&
    decide ((h4Tile i).mid ≠ 0 ∧ i &&& (h4Tile i).mid = (h4Tile i).mid ∧
      (h4Tile i).lhs ≠ 0 ∧ i &&& (h4Tile i).lhs = (h4Tile i).lhs ∧
      (h4Tile i).rhs ≠ 0 ∧ i &&& (h4Tile i).rhs = (h4Tile i).rhs))))

/- A trace on the whole progression which meets all three smaller
   positive entries has to contain the center. -/
private def h4Test (i q : ℕ) : Bool :=
  h4Count i (fun a => q &&& a = q) (h4Bit (i = q)) &&
  decide (q &&& i = q → q &&& (h4Tile i).mid ≠ 0 → q &&& (h4Tile i).lhs ≠ 0 →
    q &&& (h4Tile i).rhs ≠ 0 → q.testBit (h4Tile i).center = true)

private def h4Pair (i j : ℕ) : Bool :=
  decide ((h4Tile i).center < (h4Tile j).center → (h4Tile i).lhs &&& (h4Tile j).rhs = 0) &&
  (decide (j ≠ i → (h4Tile i).key ≤ (h4Tile j).key →
    h4At j i 0 = true ∧ h4At j (h4Tile i).mid 0 = true ∧ h4At j (h4Tile i).lhs 0 = true) &&
  decide (j ≠ i → (h4Tile j).center ≤ (h4Tile i).center → h4At j (h4Tile i).rhs 0 = true))

private def h4Check (i : ℕ) : Bool :=
  h4Present i && (h4Self i && (h4Masks.all (h4Test i) && h4Five.all (h4Pair i)))

private theorem h4Check31 : h4Check 31 = true := by decide +kernel
private theorem h4Check62 : h4Check 62 = true := by decide +kernel
private theorem h4Check124 : h4Check 124 = true := by decide +kernel
private theorem h4Check248 : h4Check 248 = true := by decide +kernel
private theorem h4Check341 : h4Check 341 = true := by decide +kernel
private theorem h4Check496 : h4Check 496 = true := by decide +kernel
private theorem h4Check682 : h4Check 682 = true := by decide +kernel
private theorem h4Check992 : h4Check 992 = true := by decide +kernel
private theorem h4Check1364 : h4Check 1364 = true := by decide +kernel
private theorem h4Check1984 : h4Check 1984 = true := by decide +kernel
private theorem h4Check2728 : h4Check 2728 = true := by decide +kernel
private theorem h4Check3968 : h4Check 3968 = true := by decide +kernel
private theorem h4Check4681 : h4Check 4681 = true := by decide +kernel
private theorem h4Check5456 : h4Check 5456 = true := by decide +kernel
private theorem h4Check7936 : h4Check 7936 = true := by decide +kernel

private theorem h4Facts {i : ℕ} (hi : i ∈ h4Five) :
    h4Present i = true ∧ h4Self i = true ∧
    (∀ q ∈ h4Masks, h4Test i q = true) ∧ ∀ j ∈ h4Five, h4Pair i j = true := by
  have hc : h4Five.all h4Check = true := by
    simp only [h4Five, List.all_cons, List.all_nil, Bool.true_and,
      h4Check31, h4Check62, h4Check124, h4Check248, h4Check341,
      h4Check496, h4Check682, h4Check992, h4Check1364, h4Check1984,
      h4Check2728, h4Check3968, h4Check4681, h4Check5456, h4Check7936]
  have h := List.all_eq_true.mp hc i hi
  simpa only [h4Check, Bool.and_eq_true_iff, List.all_eq_true] using h

private theorem h4Entries {i : ℕ} (hi : i ∈ h4Five) :
    i ∈ h4Masks ∧ (h4Tile i).mid ∈ h4Masks ∧
    (h4Tile i).lhs ∈ h4Masks ∧ (h4Tile i).rhs ∈ h4Masks ∧
    (h4Tile i).front ∈ h4Masks ∧ (h4Tile i).back ∈ h4Masks ∧
    (h4Tile i).odd ∈ h4Masks ∧ (h4Tile i).single ∈ h4Masks := by
  simpa only [h4Present, Bool.and_eq_true_iff, List.contains_iff_mem] using (h4Facts hi).1

private theorem h4Positive {i : ℕ} (hi : i ∈ h4Five) :
    h4At i i 1 = true ∧ h4At i (h4Tile i).mid 1 = true ∧
    h4At i (h4Tile i).lhs 1 = true ∧ h4At i (h4Tile i).rhs 1 = true ∧
    (h4Tile i).mid ≠ 0 ∧ i &&& (h4Tile i).mid = (h4Tile i).mid ∧
    (h4Tile i).lhs ≠ 0 ∧ i &&& (h4Tile i).lhs = (h4Tile i).lhs ∧
    (h4Tile i).rhs ≠ 0 ∧ i &&& (h4Tile i).rhs = (h4Tile i).rhs := by
  simpa only [h4Self, Bool.and_eq_true_iff, decide_eq_true_iff] using (h4Facts hi).2.1

private theorem h4Unit_sum (q a : ℕ) (ha : a ∈ h4Masks) :
    (∑ t ∈ h4Masks.toFinset with q &&& t = q, h4Unit a t) =
      if q &&& a = q then 1 else 0 := by
  unfold h4Unit
  rw [Finset.sum_ite_eq _ a (fun _ => (1 : ℚ))]
  simp only [Finset.mem_filter, List.mem_toFinset, ha, true_and]

private theorem h4Delta {i q : ℕ} (hi : i ∈ h4Five) (hq : q ∈ h4Masks) :
    h4Upper (h4Vec i) q = if i = q then 1 else 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h4Entries hi
  have hc := (h4Facts hi).2.2.1 q hq
  unfold h4Test at hc
  have he := h4Count_spec i (fun a => q &&& a = q) (h4Bit (i = q))
    (Bool.and_eq_true_iff.mp hc).1
  rw [h4Bit_cast] at he
  unfold h4Upper h4Vec h4Signed
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h4Unit_sum q _ h₁, h4Unit_sum q _ h₂, h4Unit_sum q _ h₃, h4Unit_sum q _ h₄,
    h4Unit_sum q _ h₅, h4Unit_sum q _ h₆, h4Unit_sum q _ h₇, h4Unit_sum q _ h₈]
  exact he

/- A proper supermask is larger as a natural number. At the largest
   nonzero entry, the upper sum therefore consists of just that entry. -/
private theorem h4Unique (f : ℕ → ℚ) (hf : ∀ q ∈ h4Masks, h4Upper f q = 0) :
    ∀ t ∈ h4Masks, f t = 0 := by
  intro t ht
  by_contra hne
  let S := h4Masks.toFinset.filter fun x => f x ≠ 0
  have hS : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht, hne⟩⟩
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image S (fun x => x) hS
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hq
  have eq : h4Upper f q = f q := by
    unfold h4Upper
    refine Finset.sum_eq_single_of_mem q (Finset.mem_filter.mpr ⟨hm, Nat.and_self q⟩) ?_
    intro u hu hne'
    obtain ⟨hum, hqu⟩ := Finset.mem_filter.mp hu
    by_contra hfu
    have hle : q ≤ u := le_trans (le_of_eq hqu.symm) Nat.and_le_right
    exact hne' (le_antisymm (hmax u (Finset.mem_filter.mpr ⟨hum, hfu⟩)) hle)
  exact hn (eq.symm.trans (hf q (List.mem_toFinset.mp hm)))

private def h4Expand (g : ℕ → ℚ) (t : ℕ) : ℚ :=
  ∑ i ∈ h4Five.toFinset, h4Upper g i * h4Vec i t

private theorem h4Inversion (g : ℕ → ℚ)
    (hz : ∀ q ∈ h4Masks, q ∉ h4Five → h4Upper g q = 0) :
    ∀ t ∈ h4Masks, g t = h4Expand g t := by
  have same (q : ℕ) (hq : q ∈ h4Masks) : h4Upper (h4Expand g) q = h4Upper g q := by
    calc
      h4Upper (h4Expand g) q =
          ∑ i ∈ h4Five.toFinset, h4Upper g i * h4Upper (h4Vec i) q := by
        simp only [h4Upper, h4Expand]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
      _ = ∑ i ∈ h4Five.toFinset, if i = q then h4Upper g i else 0 := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [h4Delta (List.mem_toFinset.mp hi) hq, mul_ite, mul_one, mul_zero]
      _ = h4Upper g q := by
        rw [Finset.sum_ite_eq']
        by_cases h : q ∈ h4Five.toFinset
        · rw [if_pos h]
        · rw [if_neg h]
          exact (hz q hq (fun hq' => h (List.mem_toFinset.mpr hq'))).symm
  have zero (q : ℕ) (hq : q ∈ h4Masks) :
      h4Upper (fun t => g t - h4Expand g t) q = 0 := by
    unfold h4Upper
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (same q hq).symm
  intro t ht
  exact sub_eq_zero.mp (h4Unique _ zero t ht)

private def h4Live (g : ℕ → ℚ) : Finset ℕ :=
  h4Five.toFinset.filter fun i => h4Upper g i ≠ 0

private theorem h4Index {g : ℕ → ℚ} {i : ℕ} (hi : i ∈ h4Live g) : i ∈ h4Five :=
  List.mem_toFinset.mp (Finset.mem_filter.mp hi).1

/- A positive entry not shared with another live column must occur in V. -/
private theorem h4Force {V : Finset ℕ} {g : ℕ → ℚ}
    (hs : ∀ t : ℕ, g t ≠ 0 → t ∈ V)
    (he : ∀ t ∈ h4Masks, g t = h4Expand g t)
    {i t : ℕ} (hi : i ∈ h4Live g) (ht : t ∈ h4Masks) (hu : h4At i t 1 = true)
    (hoff : ∀ j ∈ h4Live g, j ≠ i → h4At j t 0 = true) : t ∈ V := by
  obtain ⟨him, hn⟩ := Finset.mem_filter.mp hi
  apply hs
  rw [he t ht, h4Expand]
  have aux (j : ℕ) (hj : j ∈ h4Five.toFinset) (hne : j ≠ i) :
      h4Upper g j * h4Vec j t = 0 := by
    by_cases h : h4Upper g j = 0
    · rw [h, zero_mul]
    · rw [h4At_zero (hoff j (Finset.mem_filter.mpr ⟨hj, h⟩) hne), mul_zero]
  rw [Finset.sum_eq_single_of_mem (f := fun j => h4Upper g j * h4Vec j t) i him aux,
    h4At_one hu, mul_one]
  exact hn

private theorem h4Compare {i j : ℕ} (hi : i ∈ h4Five) (hj : j ∈ h4Five) :
    ((h4Tile i).center < (h4Tile j).center → (h4Tile i).lhs &&& (h4Tile j).rhs = 0) ∧
    (j ≠ i → (h4Tile i).key ≤ (h4Tile j).key →
      h4At j i 0 = true ∧ h4At j (h4Tile i).mid 0 = true ∧ h4At j (h4Tile i).lhs 0 = true) ∧
    (j ≠ i → (h4Tile j).center ≤ (h4Tile i).center → h4At j (h4Tile i).rhs 0 = true) := by
  simpa only [h4Pair, Bool.and_eq_true_iff, decide_eq_true_iff] using
    (h4Facts hi).2.2.2 j hj

private def h4Meets (V : Finset ℕ) : Prop :=
  ∀ s ∈ V, ∀ t ∈ V, s ≠ t → s &&& t ∈ h4Masks ∧ s &&& t ≠ 0

private theorem h4Hit {V : Finset ℕ} (hm : h4Meets V) {s t : ℕ}
    (hs : s ∈ V) (ht : t ∈ V) (ht0 : t ≠ 0) : s &&& t ≠ 0 := by
  by_cases h : s = t
  · rw [h, Nat.and_self]
    exact ht0
  · exact (hm s hs t ht h).2

private theorem h4Star {V : Finset ℕ} (hm : h4Meets V) {i : ℕ} (hi : i ∈ h4Five)
    (hv : i ∈ V) (hmv : (h4Tile i).mid ∈ V)
    (hlv : (h4Tile i).lhs ∈ V) (hrv : (h4Tile i).rhs ∈ V) :
    ∀ s ∈ V, s.testBit (h4Tile i).center = true := by
  obtain ⟨_, _, _, _, hm0, em, hl0, el, hr0, er⟩ := h4Positive hi
  intro s hs
  have hq : s &&& i ∈ h4Masks := by
    by_cases h : s = i
    · rw [h, Nat.and_self]
      exact (h4Entries hi).1
    · exact (hm s hs i hv h).1
  have hc := (h4Facts hi).2.2.1 _ hq
  simp only [h4Test, Bool.and_eq_true_iff, decide_eq_true_iff] at hc
  have hb : (s &&& i).testBit (h4Tile i).center = true := by
    apply hc.2
    · rw [Nat.and_assoc, Nat.and_self]
    · rw [Nat.and_assoc, em]
      exact h4Hit hm hs hmv hm0
    · rw [Nat.and_assoc, el]
      exact h4Hit hm hs hlv hl0
    · rw [Nat.and_assoc, er]
      exact h4Hit hm hs hrv hr0
  rw [Nat.testBit_and] at hb
  exact (Bool.and_eq_true_iff.mp hb).1

/- The first key supplies a left pair and a middle triple. A last
   center supplies a right pair. The pairs must meet, so the first
   progression also has maximal center and supplies its own right pair. -/
private theorem h4Exclude {V : Finset ℕ} {g : ℕ → ℚ}
    (hm : h4Meets V) (hn : ∀ i : ℕ, ¬ ∀ s ∈ V, s.testBit i = true)
    (hs : ∀ t : ℕ, g t ≠ 0 → t ∈ V)
    (he : ∀ t ∈ h4Masks, g t = h4Expand g t) (hl : (h4Live g).Nonempty) : False := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (h4Live g) (fun i => (h4Tile i).key) hl
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (h4Live g) (fun i => (h4Tile i).center) hl
  have rightPair (i : ℕ) (hi : i ∈ h4Live g)
      (h : ∀ j ∈ h4Live g, (h4Tile j).center ≤ (h4Tile i).center) :
      (h4Tile i).rhs ∈ V := by
    have hp := h4Entries (h4Index hi)
    have hu := h4Positive (h4Index hi)
    refine h4Force hs he hi hp.2.2.2.1 hu.2.2.2.1 ?_
    intro j hj hne
    exact (h4Compare (h4Index hi) (h4Index hj)).2.2 hne (h j hj)
  have hfirst (j : ℕ) (hj : j ∈ h4Live g) (hne : j ≠ a) :=
    (h4Compare (h4Index ha) (h4Index hj)).2.1 hne (hmin j hj)
  have hp := h4Entries (h4Index ha)
  have hu := h4Positive (h4Index ha)
  have av := h4Force hs he ha hp.1 hu.1 (fun j hj hne => (hfirst j hj hne).1)
  have mv := h4Force hs he ha hp.2.1 hu.2.1 (fun j hj hne => (hfirst j hj hne).2.1)
  have lv := h4Force hs he ha hp.2.2.1 hu.2.2.1 (fun j hj hne => (hfirst j hj hne).2.2)
  have hba : (h4Tile b).center ≤ (h4Tile a).center := by
    apply le_of_not_gt
    intro hlt
    obtain ⟨_, _, _, _, _, _, _, _, hr0, _⟩ := h4Positive (h4Index hb)
    exact h4Hit hm lv (rightPair b hb hmax) hr0
      ((h4Compare (h4Index ha) (h4Index hb)).1 hlt)
  have rv := rightPair a ha fun j hj => le_trans (hmax j hj) hba
  exact hn (h4Tile a).center (h4Star hm (h4Index ha) av mv lv rv)

theorem OMA.solution : OMA.R_arxiv_2607_23004_R1_H4_R1_H2_R1_H1_R1.H4 := by
  change ∀ (V : Finset ℕ) (g : ℕ → ℚ), h4Meets V →
    (∀ i : ℕ, ¬ ∀ s ∈ V, s.testBit i = true) →
    (∀ t : ℕ, g t ≠ 0 → t ∈ V) →
    (∀ q ∈ h4Masks, q ∉ h4Five → h4Upper g q = 0) → ∀ t ∈ h4Masks, g t = 0
  intro V g hm hn hs hz
  apply h4Unique
  intro q hq
  by_cases h : q ∈ h4Five
  · by_contra hne
    exact h4Exclude hm hn hs (h4Inversion g hz)
      ⟨q, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h, hne⟩⟩
  · exact hz q hq h
