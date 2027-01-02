import OMAStatements.S_oeis_a002464

/-!
# A002464 (Hertzsprung's problem): Keith's formula

Inclusion-exclusion over the set `P` of positions forced to be successions gives
`a(n+1) = sum over P of (-1)^|P| N(n+1, P)`. Deleting the second position of the last forced
succession and relabelling the values gives `N(m+1, insert i Q) = c * N(m, Q)` with `c = 1`
when `i - 1` is also forced and `c = 2` otherwise, so `N(m, P) = 2^runs(P) * (m - |P|)!`.
Grouping the subsets by size gives sums `D n k` that satisfy the recurrence of `T`.
-/

namespace OMA.A002464
open Finset
open OMA.S_oeis_a002464 (T)

/-- Number of maximal runs of consecutive integers in a finite set. -/
def runs (P : Finset ℕ) : ℕ := #(P.filter fun i => i = 0 ∨ i - 1 ∉ P)

/-- Signed count of position sets: subsets of `range n` with `n - k` elements, weighted by
`(-1)^card * 2^runs`. -/
def D (n k : ℕ) : ℤ :=
  ∑ P ∈ (range n).powerset, if P.card + k = n then (-1 : ℤ) ^ P.card * 2 ^ runs P else 0

theorem sum_powerset_range_succ (f : Finset ℕ → ℤ) (m : ℕ) :
    ∑ P ∈ (range (m + 1)).powerset, f P =
      ∑ P ∈ (range m).powerset, f P + ∑ P ∈ (range m).powerset, f (insert m P) := by
  rw [range_add_one, sum_powerset_insert (by simp)]

theorem runs_insert {m : ℕ} {P : Finset ℕ} (hP : ∀ j ∈ P, j < m) :
    runs (insert m P) = runs P + (if m = 0 ∨ m - 1 ∉ P then 1 else 0) := by
  have hm : m ∉ P := fun h => lt_irrefl _ (hP m h)
  have hfilt : (P.filter fun i => i = 0 ∨ i - 1 ∉ insert m P) =
      P.filter fun i => i = 0 ∨ i - 1 ∉ P := by
    apply filter_congr
    intro i hi
    have := hP i hi
    simp [show i-1 ≠ m by omega]
  have he : (m = 0 ∨ m-1 ∉ insert m P) ↔ m = 0 ∨ m-1 ∉ P := by
    by_cases h : m = 0
    · simp [h]
    · simp [h, show m-1 ≠ m by omega]
  unfold runs
  rw [filter_insert, hfilt, if_congr he rfl rfl]
  split <;> simp [hm]

theorem D_split (m k : ℕ) :
    D (m + 1) k = ∑ P ∈ (range m).powerset,
      ((if P.card + k = m + 1 then (-1 : ℤ) ^ P.card * 2 ^ runs P else 0) +
       (if P.card + 1 + k = m + 1 then
          (-1 : ℤ) ^ (P.card + 1) * 2 ^ (runs P + (if m = 0 ∨ m - 1 ∉ P then 1 else 0))
        else 0)) := by
  unfold D
  rw [sum_powerset_range_succ, ← sum_add_distrib]
  apply sum_congr rfl
  intro P hP
  have hlt : ∀ j ∈ P, j < m := fun j hj => mem_range.1 (mem_powerset.1 hP hj)
  have hm : m ∉ P := fun h => lt_irrefl _ (hlt m h)
  rw [card_insert_of_notMem hm, runs_insert hlt]

theorem D_succ_succ (n k : ℕ) : D (n + 2) (k + 1) = D (n + 1) k - D (n + 1) (k + 1) - D n k := by
  rw [D_split (n + 1) (k + 1), sum_add_distrib]
  have h1 : (∑ P ∈ (range (n + 1)).powerset,
      if P.card + (k + 1) = n + 1 + 1 then (-1 : ℤ) ^ P.card * 2 ^ runs P else 0) = D (n + 1) k := by
    simp [D, ← Nat.add_assoc]
  rw [h1, sum_powerset_range_succ, D_split n (k + 1)]
  unfold D
  rw [← sub_eq_zero, show ∀ x y z w v : ℤ, x + (y + z) - (x - w - v) = y + z + w + v by
    intros; ring]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro Q hQ
  have hlt : ∀ j ∈ Q, j < n := fun j hj => mem_range.1 (mem_powerset.1 hQ hj)
  have hn : n ∉ Q := fun h => lt_irrefl _ (hlt n h)
  have hn1 : n ∉ insert n Q ↔ False := by simp
  rw [card_insert_of_notMem hn, runs_insert hlt]
  simp only [hn1, not_false_eq_true, or_true, add_eq_zero, one_ne_zero, and_false, false_or,
    Nat.add_sub_cancel, if_true, if_false, hn]
  split_ifs <;> first | omega | ring

theorem D_succ_zero (n : ℕ) : D (n + 2) 0 = - D (n + 1) 0 := by
  rw [D_split (n + 1) 0, D_split n 0, sum_powerset_range_succ, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro Q hQ
  have hlt : ∀ j ∈ Q, j < n := fun j hj => mem_range.1 (mem_powerset.1 hQ hj)
  have hn : n ∉ Q := fun h => lt_irrefl _ (hlt n h)
  have hn1 : n ∉ insert n Q ↔ False := by simp
  have hc : Q.card ≤ n := by simpa using card_le_card (mem_powerset.1 hQ)
  rw [card_insert_of_notMem hn, runs_insert hlt]
  simp only [hn1, not_false_eq_true, or_true, add_eq_zero, one_ne_zero, and_false, false_or,
    Nat.add_sub_cancel, if_true, if_false, hn]
  split_ifs <;> first | omega | ring

theorem D_zero_zero : D 0 0 = 1 := by simp [D, runs]

theorem D_zero_succ (k : ℕ) : D 0 (k + 1) = 0 := by simp [D]

theorem D_one_zero : D 1 0 = -2 := by
  rw [D_split 0 0]; simp [runs]

theorem D_one_one : D 1 1 = 1 := by
  rw [D_split 0 1]; simp [runs]

theorem D_one_succ_succ (k : ℕ) : D 1 (k + 2) = 0 := by
  rw [D_split 0 (k + 2)]; simp

theorem D_eq_T : ∀ n k, D n k = T n k
  | 0, 0 => by rw [D_zero_zero]; rfl
  | 0, k + 1 => by rw [D_zero_succ]; rfl
  | 1, 0 => by rw [D_one_zero]; rfl
  | 1, 1 => by rw [D_one_one]; rfl
  | 1, k + 2 => by rw [D_one_succ_succ]; rfl
  | n + 2, 0 => by rw [D_succ_zero, D_eq_T (n + 1) 0]; simp only [T]
  | n + 2, k + 1 => by
    rw [D_succ_succ, D_eq_T (n + 1) k, D_eq_T (n + 1) (k + 1), D_eq_T n k]; simp only [T]


theorem val_succAbove {m : ℕ} (u : Fin (m + 1)) (y : Fin m) :
    ((u.succAbove y : Fin (m + 1)) : ℕ) = if (y : ℕ) < u then (y : ℕ) else (y : ℕ) + 1 := by
  by_cases h : (y : ℕ) < u
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt u y (by simpa [Fin.lt_def] using h)]; simp
  · rw [if_neg h, Fin.succAbove_of_le_castSucc u y (by simp [Fin.le_def]; omega)]; simp

/-- The restriction of `σ` to the complement of `p`, onto the complement of `σ p`. -/
def restrictAt {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) :
    {x // x ≠ p} ≃ {y // y ≠ σ p} :=
  σ.subtypeEquiv (p := fun x => x ≠ p) (q := fun y => y ≠ σ p)
    (fun x => ⟨fun h h' => h (σ.injective h'), fun h h' => h (by rw [h'])⟩)

/-- Delete position `p` and its value, relabelling the remaining values in order. -/
def removeAt {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) :=
  (finSuccAboveEquiv p).trans ((restrictAt p σ).trans (finSuccAboveEquiv (σ p)).symm)

theorem removeAt_spec {m : ℕ} (p : Fin (m + 1)) (σ : Equiv.Perm (Fin (m + 1))) (z : Fin m) :
    σ (p.succAbove z) = (σ p).succAbove (removeAt p σ z) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (σ p)).apply_symm_apply
    ((restrictAt p σ) ((finSuccAboveEquiv p) z)))
  simp only [finSuccAboveEquiv_apply] at h
  simpa [removeAt, restrictAt, Equiv.subtypeEquiv_apply, finSuccAboveEquiv_apply] using h.symm

theorem removeAt_bijective {m : ℕ} (p : Fin (m + 1)) :
    Function.Bijective (fun σ : Equiv.Perm (Fin (m + 1)) => (σ p, removeAt p σ)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun σ₁ σ₂ h => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    ext x
    by_cases hx : x = p
    · rw [hx, h1]
    · obtain ⟨z, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [removeAt_spec, removeAt_spec, h1, h2]
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- Positions `i` and `i + 1` of `σ` hold consecutive values. -/
def Sc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : Prop :=
  ∃ h : i + 1 < n,
    (σ ⟨i + 1, h⟩ : ℕ) = σ ⟨i, by omega⟩ + 1 ∨ (σ ⟨i, by omega⟩ : ℕ) = σ ⟨i + 1, h⟩ + 1

open Classical in
/-- Number of permutations of `Fin n` with a succession at every position of `P`. -/
noncomputable def N (n : ℕ) (P : Finset ℕ) : ℕ :=
  #(univ.filter fun σ : Equiv.Perm (Fin n) => ∀ i ∈ P, Sc σ i)

theorem Sc_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {i : ℕ} (h : i + 1 < n) :
    Sc σ i ↔
      ((σ ⟨i + 1, h⟩ : ℕ) = σ ⟨i, by omega⟩ + 1 ∨ (σ ⟨i, by omega⟩ : ℕ) = σ ⟨i + 1, h⟩ + 1) :=
  ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩

/-- The position right after `i`. -/
abbrev pp {m i : ℕ} (hi : i < m) : Fin (m + 1) := ⟨i + 1, by omega⟩

theorem low_val {m i : ℕ} (hi : i < m) (σ : Equiv.Perm (Fin (m + 1))) (j : ℕ) (hj : j ≤ i) :
    (σ ⟨j, by omega⟩ : ℕ) =
      if ((removeAt (pp hi) σ ⟨j, by omega⟩ : Fin m) : ℕ) < σ (pp hi)
      then (removeAt (pp hi) σ ⟨j, by omega⟩ : ℕ)
      else (removeAt (pp hi) σ ⟨j, by omega⟩ : ℕ) + 1 := by
  have e : (pp hi).succAbove (⟨j, by omega⟩ : Fin m) = ⟨j, by omega⟩ := by
    rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
    rfl
  rw [← val_succAbove, ← removeAt_spec, e]

open Classical in
theorem card_transfer {m : ℕ} (p : Fin (m + 1)) (R : Fin (m + 1) → Equiv.Perm (Fin m) → Prop) :
    #(univ.filter fun σ : Equiv.Perm (Fin (m + 1)) => R (σ p) (removeAt p σ)) =
      ∑ τ : Equiv.Perm (Fin m), #(univ.filter fun u => R u τ) := by
  rw [card_filter]
  rw [Fintype.sum_bijective _ (removeAt_bijective p) _
    (fun x : Fin (m + 1) × Equiv.Perm (Fin m) => if R x.1 x.2 then 1 else 0) (fun σ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro τ _
  rw [card_filter]

theorem tau_ne {m : ℕ} (τ : Equiv.Perm (Fin m)) {a b : ℕ} (ha : a < m) (hb : b < m) (h : a ≠ b) :
    (τ ⟨a, ha⟩ : ℕ) ≠ τ ⟨b, hb⟩ := by
  intro e
  exact h (by simpa using τ.injective (Fin.ext e))

theorem Sc_at_i {m i : ℕ} (hi : i < m) (σ : Equiv.Perm (Fin (m + 1))) :
    Sc σ i ↔ ((σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ ∨
              (σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ + 1) := by
  rw [Sc_iff σ (show i + 1 < m + 1 by omega), low_val hi σ i le_rfl]
  change ((σ (pp hi) : ℕ) = _ + 1 ∨ _ = (σ (pp hi) : ℕ) + 1) ↔ _
  split_ifs <;> omega

theorem Sc_low {m i : ℕ} (hi : i < m) (σ : Equiv.Perm (Fin (m + 1))) (j : ℕ) (hj : j + 1 < i)
    (hu : (σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ ∨
          (σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ + 1) :
    Sc σ j ↔ Sc (removeAt (pp hi) σ) j := by
  have h1 := tau_ne (removeAt (pp hi) σ) (show j < m by omega) hi (show j ≠ i by omega)
  have h2 := tau_ne (removeAt (pp hi) σ) (show j + 1 < m by omega) hi (show j + 1 ≠ i by omega)
  have h3 := tau_ne (removeAt (pp hi) σ) (show j < m by omega) (show j + 1 < m by omega)
    (by omega)
  rw [Sc_iff σ (show j + 1 < m + 1 by omega), Sc_iff _ (show j + 1 < m by omega),
    low_val hi σ j (by omega), low_val hi σ (j + 1) (by omega)]
  split_ifs <;> omega

theorem Sc_edge {m i : ℕ} (hi : i < m) (h0 : 0 < i) (σ : Equiv.Perm (Fin (m + 1)))
    (hu : (σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ ∨
          (σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ + 1) :
    Sc σ (i - 1) ↔
      ((σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ ∧
          (removeAt (pp hi) σ ⟨i - 1, by omega⟩ : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ + 1) ∨
      ((σ (pp hi) : ℕ) = removeAt (pp hi) σ ⟨i, hi⟩ + 1 ∧
          (removeAt (pp hi) σ ⟨i - 1, by omega⟩ : ℕ) + 1 = removeAt (pp hi) σ ⟨i, hi⟩) := by
  have h1 := tau_ne (removeAt (pp hi) σ) (show i - 1 < m by omega) hi (show i - 1 ≠ i by omega)
  have e : (⟨i - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
  rw [Sc_iff σ (show i - 1 + 1 < m + 1 by omega), e, low_val hi σ (i - 1) (by omega),
    low_val hi σ i le_rfl]
  split_ifs <;> omega

/-- The condition on the deleted value `u` and the remaining permutation `τ`. -/
def Rc {m i : ℕ} (hi : i < m) (Q : Finset ℕ) (u : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Prop :=
  ((u : ℕ) = τ ⟨i, hi⟩ ∨ (u : ℕ) = τ ⟨i, hi⟩ + 1) ∧ (∀ j ∈ Q, j + 1 < i → Sc τ j) ∧
  (∀ h0 : 0 < i, i - 1 ∈ Q →
    ((u : ℕ) = τ ⟨i, hi⟩ ∧ (τ ⟨i - 1, by omega⟩ : ℕ) = τ ⟨i, hi⟩ + 1) ∨
    ((u : ℕ) = τ ⟨i, hi⟩ + 1 ∧ (τ ⟨i - 1, by omega⟩ : ℕ) + 1 = τ ⟨i, hi⟩))

theorem trans_iff {m i : ℕ} (hi : i < m) (Q : Finset ℕ) (hQ : ∀ j ∈ Q, j < i)
    (σ : Equiv.Perm (Fin (m + 1))) :
    (∀ j ∈ insert i Q, Sc σ j) ↔ Rc hi Q (σ (pp hi)) (removeAt (pp hi) σ) := by
  constructor
  · intro h
    have hu := (Sc_at_i hi σ).1 (h i (mem_insert_self i Q))
    refine ⟨hu, fun j hj hj' => (Sc_low hi σ j hj' hu).1 (h j (mem_insert_of_mem hj)),
      fun h0 hq => ?_⟩
    exact (Sc_edge hi h0 σ hu).1 (h (i - 1) (mem_insert_of_mem hq))
  · rintro ⟨hu, hlow, hedge⟩ j hj
    rcases mem_insert.1 hj with rfl | hj
    · exact (Sc_at_i hi σ).2 hu
    · have := hQ j hj
      by_cases hj' : j + 1 < i
      · exact (Sc_low hi σ j hj' hu).2 (hlow j hj hj')
      · have h0 : 0 < i := by omega
        obtain rfl : j = i - 1 := by omega
        exact (Sc_edge hi h0 σ hu).2 (hedge h0 hj)

theorem card_eq_val {m : ℕ} (a : ℕ) (ha : a < m + 1) :
    #(univ.filter fun u : Fin (m + 1) => (u : ℕ) = a) = 1 := by
  rw [card_eq_one]
  exact ⟨⟨a, ha⟩, by ext u; simp [Fin.ext_iff]⟩

theorem card_eq_val2 {m : ℕ} (a : ℕ) (ha : a < m) :
    #(univ.filter fun u : Fin (m + 1) => (u : ℕ) = a ∨ (u : ℕ) = a + 1) = 2 := by
  rw [card_eq_two]
  exact ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, by simp [Fin.ext_iff], by ext u; simp [Fin.ext_iff]⟩

open Classical in
theorem count_u {m i : ℕ} (hi : i < m) (Q : Finset ℕ) (hQ : ∀ j ∈ Q, j < i)
    (τ : Equiv.Perm (Fin m)) :
    #(univ.filter fun u => Rc hi Q u τ) =
      (if 0 < i ∧ i - 1 ∈ Q then 1 else 2) * (if ∀ j ∈ Q, Sc τ j then 1 else 0) := by
  by_cases h : ∀ j ∈ Q, Sc τ j
  · rw [if_pos h, mul_one]
    have low : ∀ j ∈ Q, j + 1 < i → Sc τ j := fun j hj _ => h j hj
    by_cases hc : 0 < i ∧ i - 1 ∈ Q
    · rw [if_pos hc]
      obtain ⟨h0, hq⟩ := hc
      have hedge := (Sc_iff τ (by omega : i-1+1 < m)).mp (h _ hq)
      rw [show (⟨i-1+1, by omega⟩ : Fin m) = ⟨i,hi⟩ from Fin.ext (by simp; omega)] at hedge
      -- A forced left neighbor fixes the orientation of the inserted pair.
      let a := (τ ⟨i,hi⟩ : ℕ)
      let b := (τ ⟨i-1,by omega⟩ : ℕ)
      refine Eq.trans ?_ (card_eq_val (m:=m) (if a < b then a else a+1) (by unfold a; split <;> omega))
      congr 1
      apply filter_congr
      intro u _
      unfold a b
      constructor
      · rintro ⟨_, _, he⟩
        have := he h0 hq
        split <;> omega
      · intro hu
        refine ⟨?_, low, fun _ _ => ?_⟩ <;> split at hu <;> omega
    · rw [if_neg hc]
      refine Eq.trans ?_ (card_eq_val2 (m:=m) (τ ⟨i,hi⟩ : ℕ) (τ ⟨i,hi⟩).isLt)
      congr 1
      apply filter_congr
      exact fun _ _ => ⟨fun h => h.1, fun hu => ⟨hu, low, fun h0 hq => absurd ⟨h0,hq⟩ hc⟩⟩
  · rw [if_neg h, mul_zero, card_eq_zero, filter_eq_empty_iff]
    rintro u _ ⟨_,low,edge⟩
    apply h
    intro j hj
    have := hQ j hj
    by_cases lt : j+1 < i
    · exact low j hj lt
    obtain rfl : j = i-1 := by omega
    rw [Sc_iff τ (show i-1+1 < m by omega),
      show (⟨i-1+1, by omega⟩ : Fin m) = ⟨i,hi⟩ from Fin.ext (by simp; omega)]
    rcases edge (by omega) hj with h|h <;> omega

theorem N_insert {m i : ℕ} (hi : i < m) (Q : Finset ℕ) (hQ : ∀ j ∈ Q, j < i) :
    N (m + 1) (insert i Q) = (if 0 < i ∧ i - 1 ∈ Q then 1 else 2) * N m Q := by
  classical
  unfold N
  rw [filter_congr (fun σ _ => trans_iff hi Q hQ σ)]
  convert card_transfer (pp hi) (Rc hi Q) using 1
  rw [card_filter, mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [count_u hi Q hQ τ]

theorem N_empty (n : ℕ) : N n ∅ = n.factorial := by
  classical
  unfold N
  simp [Fintype.card_perm]

theorem N_formula (P : Finset ℕ) : ∀ m : ℕ, (∀ j ∈ P, j + 1 < m) →
    N m P = 2 ^ runs P * (m - P.card).factorial := by
  induction P using Finset.induction_on_max with
  | empty => intro m _; simp [N_empty, runs]
  | insert a s hs ih =>
    intro m hm
    have ha := hm a (mem_insert_self a s)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hlt : a < m' := by omega
    rw [N_insert hlt s hs, ih m' (fun j hj => by have := hs j hj; omega), runs_insert hs,
      card_insert_of_notMem (fun h => lt_irrefl _ (hs a h))]
    rw [Nat.add_sub_add_right]
    have eq : (a = 0 ∨ a - 1 ∉ s) ↔ ¬ (0 < a ∧ a-1 ∈ s) := by
      by_cases h : a = 0 <;> simp [h, Nat.pos_iff_ne_zero]
    rw [if_congr eq rfl rfl, ite_not]
    split <;> ring

theorem a_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (∀ i j : Fin (n + 1), (j : ℕ) = i + 1 → (σ j : ℕ) ≠ σ i + 1 ∧ (σ i : ℕ) ≠ σ j + 1) ↔
      ∀ i ∈ range n, ¬ Sc σ i := by
  constructor
  · intro h i hi hS
    obtain ⟨hlt, hS⟩ := hS
    have := h ⟨i, by omega⟩ ⟨i + 1, hlt⟩ rfl
    omega
  · intro h i j hij
    have hi : (i : ℕ) < n := by omega
    have hj : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hij
    have := h i (mem_range.2 hi)
    rw [Sc_iff σ (show (i : ℕ) + 1 < n + 1 by omega)] at this
    simp only [Fin.eta] at this
    rw [hj]
    constructor <;> intro e <;> exact this (by omega)

theorem a_incl_excl (n : ℕ) :
    (OMA.S_oeis_a002464.a (n + 1) : ℤ) =
      ∑ P ∈ (range n).powerset, (-1 : ℤ) ^ P.card * (N (n + 1) P : ℤ) := by
  classical
  let S (i : ℕ) := univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => Sc σ i)
  have lhs : OMA.S_oeis_a002464.a (n+1) = #((range n).inf fun i => (S i)ᶜ) := by
    unfold OMA.S_oeis_a002464.a
    congr 1
    ext σ
    simp [Finset.mem_inf, S, a_iff]
  rw [lhs, inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun P _ => ?_
  have h : P.inf S = univ.filter (fun σ : Equiv.Perm (Fin (n+1)) => ∀ i ∈ P, Sc σ i) := by
    ext σ; simp [Finset.mem_inf, S]
  rw [h, N]

theorem a_closed (n : ℕ) :
    (OMA.S_oeis_a002464.a (n + 1) : ℤ) =
      ∑ P ∈ (range n).powerset, (-1 : ℤ) ^ P.card * 2 ^ runs P * ((n + 1 - P.card).factorial : ℤ) := by
  rw [a_incl_excl]
  apply sum_congr rfl
  intro P hP
  rw [N_formula P (n + 1) (fun j hj => by have := mem_range.1 (mem_powerset.1 hP hj); omega)]
  push_cast
  ring

theorem regroup (n : ℕ) :
    ∑ P ∈ (range n).powerset, (-1 : ℤ) ^ P.card * 2 ^ runs P * ((n + 1 - P.card).factorial : ℤ) =
      ∑ k ∈ range (n + 1), ((k + 1).factorial : ℤ) * D n k := by
  unfold D
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro P hP
  have hc : P.card ≤ n := by simpa using card_le_card (mem_powerset.1 hP)
  rw [sum_eq_single (n - P.card)]
  · rw [if_pos (by omega), show n - P.card + 1 = n + 1 - P.card by omega]; ring
  · intro k _ hk; rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h

theorem main_eq : ∀ n : ℕ, 0 < n →
    (OMA.S_oeis_a002464.a n : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (k.factorial : ℤ) * OMA.S_oeis_a002464.T (n - 1) (k - 1) := by
  intro n hn
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [a_closed, regroup, show n + 1 - 1 = n by omega]
  rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) by rfl, sum_Ico_eq_sum_range,
    show n + 2 - 1 = n + 1 by omega]
  apply sum_congr rfl
  intro k _
  rw [D_eq_T, show 1 + k = k + 1 by omega, show k + 1 - 1 = k by omega]

end OMA.A002464

theorem OMA.solution : type_of% @OMA.S_oeis_a002464.main := OMA.A002464.main_eq
