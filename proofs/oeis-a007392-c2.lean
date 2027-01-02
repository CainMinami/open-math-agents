import OMAStatements.S_oeis_a007392_c2

open OMA.S_oeis_a007392_c2 PowerSeries

namespace CycleGaps

noncomputable section

/-- 两端间距已知时，内部间距的总和为 n，超出每段两步的总量至少为 k。 -/
def paths (p q k n : ℕ) : Set (List ℕ) :=
  {ds | allowed p q ds ∧ ds.sum = n ∧ 2 * ds.length + k ≤ n}

def base (p q k n : ℕ) : Set (List ℕ) :=
  if k = 0 ∧ p + q ≤ 5 ∧ n = 0 then {[]} else ∅

def branch (d p q k n : ℕ) : Set (List ℕ) :=
  if p + d ≤ 5 ∧ d ≤ n then
    List.cons d '' paths d q (k - (d - 2)) (n - d)
  else ∅

lemma mem_branch (d p q k n : ℕ) (l : List ℕ) :
    l ∈ branch d p q k n ↔ p + d ≤ 5 ∧ d ≤ n ∧
      ∃ t ∈ paths d q (k - (d - 2)) (n - d), d :: t = l := by
  unfold branch
  split <;> simp_all only [Set.mem_image, Set.notMem_empty] <;> tauto

lemma min_sum {p q : ℕ} {l : List ℕ} (h : allowed p q l) :
    2 * l.length ≤ l.sum := by
  induction l generalizing p with
  | nil => simp
  | cons d t ih =>
    rw [allowed] at h
    have := ih h.2.2
    simp only [List.length_cons, List.sum_cons]
    omega

lemma decompose (p q k n : ℕ) :
    paths p q k n = base p q k n ∪ (branch 2 p q k n ∪ branch 3 p q k n) := by
  ext l
  cases l with
  | nil =>
    simp [mem_branch, paths, allowed, base, Set.mem_ite_empty_right]
    omega
  | cons d t =>
    simp [mem_branch, paths, allowed, base, Set.mem_ite_empty_right]
    by_cases h : d = 2
    · subst d
      grind
    by_cases h' : d = 3
    · subst d
      have lower := min_sum (p := 3) (q := q) (l := t)
      grind
    grind

lemma finite_base (p q k n : ℕ) : (base p q k n).Finite := by
  unfold base
  split <;> simp

lemma finite_paths (p q k n : ℕ) : (paths p q k n).Finite := by
  induction n using Nat.strong_induction_on generalizing p k with
  | h n ih =>
    have sub (d : ℕ) (hd : 0 < d) : (branch d p q k n).Finite := by
      unfold branch
      split
      · exact (ih (n - d) (by omega) d _).image _
      · exact Set.finite_empty
    rw [decompose]
    exact (finite_base ..).union ((sub 2 (by decide)).union (sub 3 (by decide)))

lemma finite_branch (d p q k n : ℕ) : (branch d p q k n).Finite := by
  unfold branch
  split
  · exact (finite_paths ..).image _
  · exact Set.finite_empty

lemma branch_size (d p q k n : ℕ) :
    (branch d p q k n).ncard =
      if p + d ≤ 5 ∧ d ≤ n then (paths d q (k - (d - 2)) (n - d)).ncard else 0 := by
  unfold branch
  split
  · exact Set.ncard_image_of_injective _ (by intro l t h; exact (List.cons.inj h).2)
  · simp

lemma split_size (p q k n : ℕ) :
    (paths p q k n).ncard = (base p q k n).ncard +
      ((branch 2 p q k n).ncard + (branch 3 p q k n).ncard) := by
  have h : Disjoint (base p q k n) (branch 2 p q k n ∪ branch 3 p q k n) := by
    rw [Set.disjoint_left]
    intro l hl
    unfold base at hl
    split at hl
    · obtain rfl := Set.mem_singleton_iff.mp hl
      simp [mem_branch]
    · exact absurd hl (Set.notMem_empty _)
  have h' : Disjoint (branch 2 p q k n) (branch 3 p q k n) := by
    rw [Set.disjoint_left]
    intro l hl hr
    obtain ⟨_, _, t, _, rfl⟩ := (mem_branch ..).mp hl
    simp [mem_branch] at hr
  rw [decompose, Set.ncard_union_eq h (finite_base ..)
    ((finite_branch ..).union (finite_branch ..)),
    Set.ncard_union_eq h' (finite_branch ..) (finite_branch ..)]

lemma vlength (i : ℕ) (l : List ℕ) : (vertices i l).length = l.length + 1 := by
  induction l generalizing i <;> simp [vertices, *]

lemma vmin {i x : ℕ} {l : List ℕ} (h : x ∈ vertices i l) : i ≤ x := by
  induction l generalizing i with
  | nil => simp [vertices] at h; omega
  | cons d t ih =>
    simp only [vertices, List.mem_cons] at h
    rcases h with rfl | h
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_add_right _ _) (ih h)

lemma vsorted {p q : ℕ} {l : List ℕ} (i : ℕ) (h : allowed p q l) :
    (vertices i l).Pairwise (· < ·) := by
  induction l generalizing p i with
  | nil => simp [vertices]
  | cons d t ih =>
    rw [allowed] at h
    rw [vertices, List.pairwise_cons]
    refine ⟨?_, ih _ h.2.2⟩
    intro x hx
    have := vmin hx
    omega

lemma vhead {i j : ℕ} {l t : List ℕ} (h : vertices i l = vertices j t) : i = j := by
  cases l <;> cases t <;> simp [vertices] at h <;> tauto

lemma vuniq {i j : ℕ} {l t : List ℕ} (h : vertices i l = vertices j t) :
    i = j ∧ l = t := by
  have e := vhead h
  subst j
  refine ⟨rfl, ?_⟩
  induction l generalizing i t with
  | nil =>
    have he := congrArg List.length h
    simp [vlength] at he
    exact he.symm
  | cons d l ih =>
    cases t with
    | nil =>
      have he := congrArg List.length h
      simp [vlength] at he
    | cons c t =>
      simp only [vertices, List.cons.injEq] at h
      have dc := Nat.add_left_cancel (vhead h.2)
      subst c
      rw [ih h.2]

def pack (x : ℕ × List ℕ) : Finset ℕ := (vertices x.1 x.2).toFinset

lemma unique_pack {x y : ℕ × List ℕ} {p q r s : ℕ}
    (hx : allowed p q x.2) (hy : allowed r s y.2) (he : pack x = pack y) : x = y := by
  have e := (vsorted x.1 hx).eq_of_mem_iff (vsorted y.1 hy) (by
    intro a
    unfold pack at he
    simpa only [List.mem_toFinset] using (show a ∈ (vertices x.1 x.2).toFinset ↔
      a ∈ (vertices y.1 y.2).toFinset by rw [he]))
  exact Prod.ext (vuniq e).1 (vuniq e).2

/-- 依跨越切口的间距分组。 -/
def groupSet (g n : ℕ) : Set (Finset ℕ) :=
  if g ≤ n then pack '' (Set.Iio g ×ˢ paths g g (4 - g) (n - g)) else ∅

lemma group_mem (g n : ℕ) (s : Finset ℕ) :
    s ∈ groupSet g n ↔ g ≤ n ∧ ∃ i l, i < g ∧ allowed g g l ∧
      l.sum = n - g ∧ 2 * l.length + (4 - g) ≤ n - g ∧
      s = (vertices i l).toFinset := by
  simp only [groupSet, Set.mem_ite_empty_right, Set.mem_image, Prod.exists,
    Set.mem_prod, Set.mem_Iio, paths, Set.mem_ofPred_eq, pack]
  grind

lemma group_iff {g n : ℕ} (hg : g = 2 ∨ g = 3) (s : Finset ℕ) :
    s ∈ groupSet g n ↔ s.card < n / 2 ∧
      ∃ i l, i < g ∧ g + l.sum = n ∧ allowed g g l ∧ s = (vertices i l).toFinset := by
  rw [group_mem]
  constructor
  · rintro ⟨hn, i, l, hi, ha, hs, hk, rfl⟩
    refine ⟨?_, i, l, hi, by omega, ha, rfl⟩
    rw [List.toFinset_card_of_nodup (vsorted i ha).nodup, vlength]
    omega
  · rintro ⟨hc, i, l, hi, hs, ha, rfl⟩
    rw [List.toFinset_card_of_nodup (vsorted i ha).nodup, vlength] at hc
    exact ⟨by omega, i, l, hi, ha, by omega, by omega, rfl⟩

lemma partition_sets (n : ℕ) :
    {s : Finset ℕ | strictThird n s} = groupSet 2 n ∪ groupSet 3 n := by
  ext s
  rw [Set.mem_union, group_iff (Or.inl rfl), group_iff (Or.inr rfl)]
  change strictThird n s ↔ _
  constructor
  · rintro ⟨hc, g, i, l, hg, h⟩
    rcases hg with rfl | rfl
    · exact Or.inl ⟨hc, i, l, h⟩
    · exact Or.inr ⟨hc, i, l, h⟩
  · rintro (⟨hc, i, l, h⟩ | ⟨hc, i, l, h⟩)
    · exact ⟨hc, 2, i, l, Or.inl rfl, h⟩
    · exact ⟨hc, 3, i, l, Or.inr rfl, h⟩

lemma group_disjoint (n : ℕ) : Disjoint (groupSet 2 n) (groupSet 3 n) := by
  rw [Set.disjoint_left]
  intro s h2 h3
  obtain ⟨_, i, l, _, hl, sl, _, rfl⟩ := (group_mem ..).mp h2
  obtain ⟨_, j, t, _, ht, st, _, he⟩ := (group_mem ..).mp h3
  have e := unique_pack (x := (i,l)) (y := (j,t)) hl ht he
  have : l = t := (Prod.mk.inj e).2
  subst t
  omega

lemma group_finite (g n : ℕ) : (groupSet g n).Finite := by
  unfold groupSet
  split
  · exact ((Set.finite_Iio g).prod (finite_paths ..)).image _
  · exact Set.finite_empty

lemma group_size (g n : ℕ) :
    (groupSet g n).ncard = if g ≤ n then g * (paths g g (4 - g) (n - g)).ncard else 0 := by
  unfold groupSet
  split
  · rw [Set.InjOn.ncard_image, Set.ncard_prod, Set.ncard_Iio_nat]
    intro x hx y hy he
    exact unique_pack hx.2.1 hy.2.1 he
  · simp

def F (p q k : ℕ) : ℤ⟦X⟧ := mk fun n => ((paths p q k n).ncard : ℤ)

lemma branch_coeff (d p q k n : ℕ) :
    ((branch d p q k n).ncard : ℤ) =
      coeff n (if p + d ≤ 5 then F d q (k - (d - 2)) * X ^ d else 0) := by
  rw [branch_size]
  by_cases h : p + d ≤ 5 <;> by_cases hd : d ≤ n <;>
    simp [h, hd, coeff_mul_X_pow', F]

lemma base_coeff (p q k n : ℕ) :
    ((base p q k n).ncard : ℤ) =
      coeff n (if k = 0 ∧ p + q ≤ 5 then (1 : ℤ⟦X⟧) else 0) := by
  by_cases h : k = 0 ∧ p + q ≤ 5
  · simp only [base, h.1, h.2, true_and]
    split <;> simp_all
  · rw [if_neg h]
    have hn : ¬ (k = 0 ∧ p + q ≤ 5 ∧ n = 0) := fun hs => h ⟨hs.1, hs.2.1⟩
    simp [base, hn]

lemma step (p q k : ℕ) :
    F p q k = (if k = 0 ∧ p + q ≤ 5 then 1 else 0) +
      ((if p + 2 ≤ 5 then F 2 q k * X ^ 2 else 0) +
       (if p + 3 ≤ 5 then F 3 q (k - 1) * X ^ 3 else 0)) := by
  ext n
  rw [show coeff n (F p q k) = ((paths p q k n).ncard : ℤ) from coeff_mk _ _,
    split_size, Nat.cast_add, Nat.cast_add, base_coeff, branch_coeff, branch_coeff,
    map_add, map_add]
  rfl

lemma group_coeff (g n : ℕ) :
    ((groupSet g n).ncard : ℤ) =
      g * coeff n (F g g (4 - g) * X ^ g) := by
  rw [group_size, coeff_mul_X_pow']
  split <;> simp [F]

lemma counting :
    mk a = 2 * (F 2 2 2 * X ^ 2) + 3 * (F 3 3 1 * X ^ 3) := by
  rw [show ∀ z : ℤ⟦X⟧, 2 * z = z + z from fun z => by ring,
      show ∀ z : ℤ⟦X⟧, 3 * z = z + z + z from fun z => by ring]
  ext n
  rw [coeff_mk, a, partition_sets, Set.ncard_union_eq (group_disjoint n)
    (group_finite ..) (group_finite ..), Nat.cast_add, group_coeff, group_coeff]
  simp only [map_add, Nat.reduceSub, Nat.cast_ofNat]
  ring

/-- 消去第一段为 2 的分支，保留左端间距为 3 的状态。 -/
lemma boundary (q k : ℕ) (hq : q = 2 ∨ q = 3) :
    F 3 q k * (1 - X ^ 2) =
      (if k = 0 ∧ 3 + q ≤ 5 then (1 : ℤ⟦X⟧) else 0) * (1 - X ^ 2) +
      (if k = 0 then (1 : ℤ⟦X⟧) else 0) * X ^ 2 +
      F 3 q (k - 1) * X ^ 5 := by
  have h2 := step 2 q k
  have h3 := step 3 q k
  have hq' : 2 + q ≤ 5 := by omega
  simp only [hq', and_true, show 2 + 2 ≤ 5 by decide, show 2 + 3 ≤ 5 by decide,
    show ¬3 + 3 ≤ 5 by decide, if_true, if_false, add_zero] at h2 h3
  linear_combination (1 - X ^ 2) * h3 + X ^ 2 * h2

lemma gf :
    mk a * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) =
      (X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧) := by
  have h20 := boundary 2 0 (Or.inl rfl)
  have h30 := boundary 3 0 (Or.inr rfl)
  have h21 := boundary 2 1 (Or.inl rfl)
  have h31 := boundary 3 1 (Or.inr rfl)
  have h22 := step 2 2 2
  norm_num at h20 h30 h21 h31 h22
  have e2 : F 3 2 1 * (1 - X ^ 2) * (1 - X ^ 2 - X ^ 5) = X ^ 5 := by
    linear_combination (1 - X ^ 2 - X ^ 5) * h21 + X ^ 5 * h20
  have e3 : F 3 3 1 * (1 - X ^ 2) * (1 - X ^ 2 - X ^ 5) = X ^ 7 := by
    linear_combination (1 - X ^ 2 - X ^ 5) * h31 + X ^ 5 * h30
  rw [counting]
  linear_combination
    -2 * X ^ 2 * (1 - X ^ 2) * (1 - X ^ 2 - X ^ 5) * h22 -
    2 * X ^ 5 * e2 - 3 * X ^ 3 * (1 - X ^ 2) * e3

/-- 展开分母后逐项取系数。次数大于 12 时，右边的两项都不贡献系数。 -/
lemma recurrence (n : ℕ) (hn : 13 ≤ n) :
    a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) -
      2 * a (n - 7) + a (n - 9) := by
  let A := mk a
  have eq : A * X ^ 2 + A * X ^ 2 + A * X ^ 2 -
      (A * X ^ 4 + A * X ^ 4 + A * X ^ 4) + A * X ^ 5 + A * X ^ 6 -
      (A * X ^ 7 + A * X ^ 7) + A * X ^ 9 - A =
      X ^ 12 + X ^ 12 + X ^ 12 - (X ^ 10 + X ^ 10 + X ^ 10 + X ^ 10 + X ^ 10) := by
    calc
      _ = A * ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2) := by ring
      _ = X ^ 10 * (-5 + 3 * X ^ 2) := gf
      _ = _ := by ring
  have h := congrArg (coeff n) eq
  simp only [A, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow,
    if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega),
    if_pos (show 7 ≤ n by omega), if_pos (show 9 ≤ n by omega),
    if_neg (show n ≠ 12 by omega), if_neg (show n ≠ 10 by omega)] at h
  linarith only [h]

end

end CycleGaps

theorem OMA.solution : type_of% @OMA.S_oeis_a007392_c2.main :=
  ⟨CycleGaps.recurrence, CycleGaps.gf⟩
