import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1
import Mathlib

-- Step H2 of reduction Erdos875.erdos_875.variants.deshouillers_freiman.R1.H1.R1 (Erdos Problem 875):
-- the fill lemma for sums of s terms of a dense increasing sequence.
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Claim: b_0 < ... < b_(n-1) with g missing integers, g + 1 <= s, s + g + 1 <= n. Then every v
-- with (sum of the s smallest) + 2 (g+1)^2 <= v <= (sum of the s largest) - 2 (g+1)^2 is a sum
-- of s distinct terms.
-- Proof sketch (the middle phase of the proof of step H3 of the parent reduction, in pointwise
-- form). Index sets I of size s; a move replaces an index p by a free index p + 1; D(I) is the
-- set of possible moves. If |D(I)| >= g + 1, a move leaves no hole (fill), and some move keeps
-- |D| >= g + 1 unless I is the terminal set Q (good_move, terminal_form). The start set P (a
-- bottom run and g single elements) has |D(P)| >= g + 1, its sum is at most the least sum plus
-- 2 (g+1)^2, and the sum of Q is at least the largest sum minus 2 (g+1)^2.

namespace OMA.P_Erdos875_DF_Fill

open Finset

variable {n k g : ℕ} {b : ℕ → ℕ} {I : Finset ℕ}

/-- `v` is a sum of `k` distinct terms. -/
def Rep (n k : ℕ) (b : ℕ → ℕ) (v : ℕ) : Prop := ∃ I ⊆ range n, I.card = k ∧ ∑ i ∈ I, b i = v

/-- Move the index `x` to `x + 1`. -/
def sw (I : Finset ℕ) (x : ℕ) : Finset ℕ := insert (x + 1) (I.erase x)

/-- The positions `i` of `I` whose successor is a free index below `n`. -/
def dset (n : ℕ) (I : Finset ℕ) : Finset ℕ := I.filter (fun i => i + 1 < n ∧ i + 1 ∉ I)

lemma mem_sw {x z : ℕ} : z ∈ sw I x ↔ z = x + 1 ∨ z ≠ x ∧ z ∈ I := by simp [sw]

lemma mem_dset {i : ℕ} : i ∈ dset n I ↔ i ∈ I ∧ i + 1 < n ∧ i + 1 ∉ I := by simp [dset]

lemma sw_ok (hI : I ⊆ range n) (hk : I.card = k) {x : ℕ} (hx : x ∈ dset n I) (f : ℕ → ℕ) :
    sw I x ⊆ range n ∧ (sw I x).card = k ∧ ∑ i ∈ sw I x, f i + f x = ∑ i ∈ I, f i + f (x + 1) := by
  obtain ⟨h1, h2, h3⟩ := mem_dset.mp hx
  have h4 : x + 1 ∉ I.erase x := mt mem_of_mem_erase h3
  refine ⟨insert_subset (mem_range.mpr h2) ((erase_subset _ _).trans hI), ?_, ?_⟩
  · rw [sw, card_insert_of_notMem h4, card_erase_add_one h1, hk]
  · rw [sw, sum_insert h4, add_assoc, sum_erase_add _ _ h1, add_comm]

lemma gap_tele (hb : ∀ i, i + 1 < n → b i < b (i + 1)) :
    ∀ N < n, ∑ i ∈ range N, (b (i + 1) - b i - 1) + b 0 + N = b N
  | 0, _ => by simp
  | N + 1, h => by
    have := gap_tele hb N (by omega)
    have := hb N h
    rw [sum_range_succ]
    omega

/-- Shift a set `A` of positions followed by a consecutive value: the sum grows by `|A|`. -/
lemma shift_mem (A : Finset ℕ) : ∀ I ⊆ range n, I.card = k →
    (∀ x ∈ A, x ∈ dset n I ∧ b (x + 1) = b x + 1) → Rep n k b (∑ i ∈ I, b i + A.card) := by
  induction A using Finset.induction with
  | empty => exact fun I hI hk _ => ⟨I, hI, hk, rfl⟩
  | insert a A ha ih =>
    intro I hI hk h
    obtain ⟨h1, h2⟩ := h a (mem_insert_self _ _)
    obtain ⟨s1, s2, s3⟩ := sw_ok hI hk h1 b
    rw [card_insert_of_notMem ha,
      show ∑ i ∈ I, b i + (A.card + 1) = ∑ i ∈ sw I a, b i + A.card by omega]
    refine ih _ s1 s2 fun x hx => ?_
    obtain ⟨c, d⟩ := h x (mem_insert_of_mem hx)
    have : x ≠ a := fun e => ha (e ▸ hx)
    rw [mem_dset] at c ⊢
    simp [mem_sw, this, c, d]

/-- A move from a set with many free successors leaves no hole. -/
lemma fill (hb : ∀ i, i + 1 < n → b i < b (i + 1)) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (hI : I ⊆ range n) (hk : I.card = k) (hD : g + 1 ≤ (dset n I).card) {p v : ℕ}
    (hp : p ∈ dset n I) (hv : ∑ i ∈ I, b i < v) (hv' : v ≤ ∑ i ∈ sw I p, b i) : Rep n k b v := by
  obtain ⟨-, hp1, -⟩ := mem_dset.mp hp
  obtain ⟨s1, s2, s3⟩ := sw_ok hI hk hp b
  have := hb p hp1
  rcases hv'.eq_or_lt with rfl | hv'
  · exact ⟨_, s1, s2, rfl⟩
  have htot : ∑ i ∈ dset n I, (b (i + 1) - b i - 1) ≤ g := by
    have := sum_le_sum_of_subset (f := fun i => b (i + 1) - b i - 1)
      (show dset n I ⊆ range (n - 1) from
        fun i hi => mem_range.mpr (by have := (mem_dset.mp hi).2.1; omega))
    have := gap_tele hb (n - 1) (by omega)
    omega
  rw [← sum_erase_add _ _ hp] at htot
  have hbad := card_nsmul_le_sum ((dset n I).erase p)
    (fun i => b (i + 1) - b i - 1 + if b (i + 1) = b i + 1 then 1 else 0) 1 fun i hi => by
      have := hb i (mem_dset.mp (mem_of_mem_erase hi)).2.1
      split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, card_erase_of_mem hp, smul_eq_mul] at hbad
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq
    (s := ((dset n I).erase p).filter fun i => b (i + 1) = b i + 1) (n := v - ∑ i ∈ I, b i)
    (by omega)
  have := shift_mem A I hI hk fun x hx => (mem_filter.mp (hA hx)).imp_left mem_of_mem_erase
  rwa [hc, Nat.add_sub_cancel' hv.le] at this

/-- Either a move keeps at least `R` free successors, or the set is terminal. -/
lemma good_move {R : ℕ} (hR : R ≤ (dset n I).card) (hR1 : 1 ≤ R) :
    (∃ p ∈ dset n I, R ≤ (dset n (sw I p)).card) ∨
    ((dset n I).card = R ∧ ∀ p ∈ dset n I, (∀ q, q + 1 = p → q ∉ I) ∧ (p + 2 < n → p + 2 ∈ I)) := by
  have hbase : ∀ p, (dset n I).erase p ⊆ dset n (sw I p) := fun p i hi => by
    rw [mem_erase, mem_dset] at hi
    simp [mem_dset, mem_sw, hi]
  by_cases hex : ∃ p ∈ dset n I, ∃ x ∉ (dset n I).erase p, x ∈ dset n (sw I p)
  · obtain ⟨p, hp, x, hx, hx'⟩ := hex
    refine .inl ⟨p, hp, ?_⟩
    have := card_le_card (insert_subset hx' (hbase p))
    rw [card_insert_of_notMem hx, card_erase_add_one hp] at this
    omega
  rcases hR.eq_or_lt with h | h
  · refine .inr ⟨h.symm, fun p hp => ?_⟩
    obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
    refine ⟨fun q hq hqI => hex ⟨p, hp, q, ?_, ?_⟩,
      fun h1 => by_contra fun h2 => hex ⟨p, hp, p + 1, ?_, ?_⟩⟩
    · simp [mem_dset, hq, hpI]
    · simp [mem_dset, mem_sw, hq, hqI]; omega
    · simp [mem_dset, hp1I]
    · simp [mem_dset, mem_sw, add_assoc, h2]; omega
  · obtain ⟨p, hp⟩ := card_pos.mp (hR1.trans hR)
    refine .inl ⟨p, hp, ?_⟩
    have := card_le_card (hbase p)
    rw [card_erase_of_mem hp] at this
    omega

/-- The terminal set with `g + 1` free successors. -/
def qset (n k g : ℕ) : Finset ℕ :=
  (range (g + 1)).image (fun i => n + g - 1 - k - 2 * i) ∪ Ico (n + g + 1 - k) n

/-- The explicit form of a terminal set. -/
lemma terminal_form (hI : I ⊆ range n) (hk : I.card = k) (hc : (dset n I).card = g + 1)
    (hst : ∀ p ∈ dset n I, (∀ q, q + 1 = p → q ∉ I) ∧ (p + 2 < n → p + 2 ∈ I)) :
    I = qset n k g := by
  obtain ⟨d, hdD, hmax⟩ := (dset n I).exists_max_image id (card_pos.mp (by omega))
  obtain ⟨hdI, hd1, hd1I⟩ := mem_dset.mp hdD
  have h1 : ∀ x, d + 2 ≤ x → x < n → x ∈ I := by
    intro x hx
    induction x, hx using Nat.le_induction with
    | base => exact (hst d hdD).2
    | succ x hx ih =>
      intro h
      by_contra hc
      have : x ≤ d := hmax x (mem_dset.mpr ⟨ih (by omega), h, hc⟩)
      omega
  have h2 : ∀ x ≤ d, x ∈ I → x ∈ dset n I := by
    intro x hx
    induction hx using Nat.decreasingInduction with
    | self => exact fun _ => hdD
    | of_succ x hx ih =>
      exact fun h => mem_dset.mpr ⟨h, by omega, fun h' => (hst _ (ih h')).1 x rfl h⟩
  have h3 : ∀ p ∈ dset n I, ∀ j, p + 2 * j ≤ d → p + 2 * j ∈ dset n I := by
    intro p hp j hj
    induction j with
    | zero => exact hp
    | succ j ih => exact h2 _ hj ((hst _ (ih (by omega))).2 (by omega))
  have hDeq : dset n I = (range (g + 1)).image (fun i => d - 2 * i) := by
    refine eq_of_subset_of_card_le (fun p hp => ?_) (card_image_le.trans (by simp [hc]))
    have hpd : p ≤ d := hmax p hp
    have hq := h3 p hp ((d - p) / 2) (by omega)
    have heq : p + 2 * ((d - p) / 2) = d := by_contra fun h =>
      (hst d hdD).1 _ (by omega) (mem_dset.mp hq).1
    have := card_le_card_of_injOn (fun i => p + 2 * i) (s := range ((d - p) / 2 + 1))
      (t := dset n I) (fun i hi => h3 p hp i (by simp at hi; omega))
      (fun x _ y _ h => by simpa using h)
    rw [card_range] at this
    exact mem_image.mpr ⟨(d - p) / 2, mem_range.mpr (by omega), by omega⟩
  have hIeq : I = dset n I ∪ Ico (d + 2) n :=
    Subset.antisymm (fun x hx => by
      rw [mem_union, mem_Ico, or_iff_not_imp_left]
      intro h
      have : x ≠ d + 1 := fun e => hd1I (e ▸ hx)
      have : ¬ x ≤ d := fun e => h (h2 x e hx)
      exact ⟨by omega, mem_range.mp (hI hx)⟩)
    (union_subset (filter_subset _ _) fun x hx => h1 x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2)
  have := congrArg card hIeq
  rw [card_union_of_disjoint (disjoint_left.mpr fun x hx h => by
    have : x ≤ d := hmax x hx
    have := (mem_Ico.mp h).1
    omega), hk, hc, Nat.card_Ico] at this
  rw [qset, show n + g - 1 - k = d by omega, show n + g + 1 - k = d + 2 by omega, ← hDeq]
  exact hIeq

/-- The start set of the middle phase: a bottom run and `g` single elements. -/
def pset (k g : ℕ) : Finset ℕ :=
  range (k - g) ∪ (range g).image (fun u => k - g + 1 + 2 * u)

lemma pset_disj (k g : ℕ) :
    Disjoint (range (k - g)) ((range g).image (fun u => k - g + 1 + 2 * u)) := by
  simp [disjoint_left]
  intros
  omega

lemma pset_inj (k g : ℕ) : Function.Injective (fun u : ℕ => k - g + 1 + 2 * u) := fun x y h => by
  simpa using h

lemma pset_sub (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) : pset k g ⊆ range n := by
  simp [subset_iff, pset]
  rintro x (h | ⟨u, hu, rfl⟩) <;> omega

lemma pset_card (h1 : g + 1 ≤ k) : (pset k g).card = k := by
  rw [pset, card_union_of_disjoint (pset_disj k g), card_image_of_injective _ (pset_inj k g),
    card_range, card_range]
  omega

lemma pset_dset (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) : g + 1 ≤ (dset n (pset k g)).card := by
  have := card_le_card_of_injOn (fun u => k - g - 1 + 2 * u) (s := range (g + 1))
    (t := dset n (pset k g)) (fun u hu => by
      simp at hu
      simp [mem_dset, pset]
      refine ⟨?_, by omega, by omega, fun a _ => by omega⟩
      rcases u with _ | u
      · exact .inl (by omega)
      · exact .inr ⟨u, by omega, by omega⟩)
    (fun x _ y _ h => by simpa using h)
  simpa using this

/-- Middle phase: every number from the sum of `I` up to the sum of the terminal set is a sum. -/
lemma phaseB' (hb : ∀ i, i + 1 < n → b i < b (i + 1)) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (I : Finset ℕ) (hI : I ⊆ range n) (hk : I.card = k) (hD : g + 1 ≤ (dset n I).card) (v : ℕ)
    (hv : ∑ i ∈ I, b i ≤ v) (hv' : v ≤ ∑ i ∈ qset n k g, b i) : Rep n k b v := by
  rcases good_move hD (by omega) with ⟨p, hp, hp2⟩ | ⟨hc, hst⟩
  · obtain ⟨s1, s2, s3⟩ := sw_ok hI hk hp b
    have := hb p (mem_dset.mp hp).2.1
    rcases hv.eq_or_lt with h | h
    · exact ⟨I, hI, hk, h⟩
    by_cases hle : v ≤ ∑ i ∈ sw I p, b i
    · exact fill hb hg hI hk hD hp h hle
    exact phaseB' hb hg _ s1 s2 hp2 v (by omega) hv'
  · rw [← terminal_form hI hk hc hst] at hv'
    exact ⟨I, hI, hk, le_antisymm hv hv'⟩
termination_by v - ∑ i ∈ I, b i
decreasing_by omega

end OMA.P_Erdos875_DF_Fill

open Finset OMA.P_Erdos875_DF_Fill OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1 in
theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H2 :=
  fun n s g b hb hg h1 h2 v hv1 hv2 => by
  have hdiff : ∀ i j, i ≤ j → j < n → b j ≤ b i + (j - i) + g := by
    intro i j hij hj
    have := grow hb 0 i (Nat.zero_le _) (by omega)
    have := grow hb j (n - 1) (by omega) (by omega)
    omega
  have hP : ∑ i ∈ pset s g, b i ≤ ∑ i ∈ range s, b i + 2 * (g + 1) ^ 2 := by
    rw [pset, sum_union (pset_disj s g), sum_image (pset_inj s g).injOn]
    have e1 := sum_range_add b (s - g) g
    rw [Nat.sub_add_cancel (show g ≤ s by omega)] at e1
    have e2 := sum_le_sum (s := range g) fun u hu =>
      show b (s - g + 1 + 2 * u) ≤ b (s - g + u) + 2 * g by
        have := mem_range.mp hu
        have := hdiff (s - g + u) (s - g + 1 + 2 * u) (by omega) (by omega)
        omega
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at e2
    nlinarith
  have hQ : ∑ i ∈ Ico (n - s) n, b i ≤ ∑ i ∈ qset n s g, b i + 2 * (g + 1) ^ 2 := by
    rw [qset, sum_union (disjoint_left.mpr fun x hx h => by
        obtain ⟨u, _, rfl⟩ := mem_image.mp hx
        have := (mem_Ico.mp h).1
        omega), sum_image fun x hx y hy h => by simp at hx hy; omega,
      ← sum_Ico_consecutive b (show n - s ≤ n + g + 1 - s by omega)
        (show n + g + 1 - s ≤ n by omega),
      sum_Ico_eq_sum_range b (n - s), show n + g + 1 - s - (n - s) = g + 1 by omega,
      ← sum_range_reflect (fun j => b (n - s + j))]
    have e := sum_le_sum (s := range (g + 1)) fun j hj =>
      show b (n - s + (g + 1 - 1 - j)) ≤ b (n + g - 1 - s - 2 * j) + 2 * (g + 1) by
        have := mem_range.mp hj
        have := hdiff (n + g - 1 - s - 2 * j) (n - s + (g + 1 - 1 - j)) (by omega) (by omega)
        omega
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at e
    nlinarith
  exact phaseB' hb hg (pset s g) (pset_sub h1 h2) (pset_card h1) (pset_dset h1 h2) v (by omega)
    (by omega)
