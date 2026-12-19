import FormalConjectures.ErdosProblems.«282»

open Filter
open scoped BigOperators

namespace GreedyDenominators

private def unit (n : ℕ) : ℚ := 1 / (n : ℚ)

def weight (s : Finset ℕ) : ℚ := ∑ n ∈ s, unit n

private def tailWeight (s : Finset ℕ) (m : ℕ) : ℚ :=
  weight (s.filter fun n => m < n)

/-- The maximal set for the prescribed finite expansion `s`. A positive denominator
outside `s` is allowed exactly when its reciprocal exceeds the weight of the tail. -/
def allowed (s : Finset ℕ) : Set ℕ :=
  {m | m ∈ s ∨ m = 0 ∨ tailWeight s m < unit m}

private abbrev Fits (s : Finset ℕ) (A : Set ℕ) : Prop :=
  0 ∉ s ∧ (↑s : Set ℕ) ⊆ A ∧ A ⊆ allowed s

private theorem unit_pos {n : ℕ} (hn : 0 < n) : 0 < unit n :=
  one_div_pos.mpr (Nat.cast_pos.mpr hn)

private theorem unit_nonneg (n : ℕ) : 0 ≤ unit n :=
  one_div_nonneg.mpr (Nat.cast_nonneg n)

private theorem weight_empty : weight ∅ = 0 := by
  simp [weight]

private theorem weight_insert {n : ℕ} {s : Finset ℕ} (hn : n ∉ s) :
    weight (insert n s) = unit n + weight s := by
  simp [weight, hn]

private theorem weight_nonneg (s : Finset ℕ) : 0 ≤ weight s := by
  unfold weight
  exact Finset.sum_nonneg fun n _ => unit_nonneg n

private theorem weight_mono {s t : Finset ℕ} (h : s ⊆ t) : weight s ≤ weight t := by
  unfold weight
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun n _ _ => unit_nonneg n

private theorem fits_empty (A : Set ℕ) : Fits ∅ A := by
  refine ⟨by simp, by simp, fun m _ => Or.inr ?_⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa [tailWeight, weight_empty] using unit_pos h)

private noncomputable abbrev remainder := Erdos282.greedyUnitFractionRem

private abbrev candidates (A : Set ℕ) (x : ℚ) : Set ℕ :=
  {n | n ∈ A ∧ 1 / x ≤ (n : ℚ)}

private theorem candidate_pos {A : Set ℕ} {x : ℚ} {n : ℕ}
    (hx : 0 < x) (hn : n ∈ candidates A x) : 0 < n :=
  Nat.cast_pos.mp ((one_div_pos.mpr hx).trans_le hn.2)

private theorem unit_le_iff {x : ℚ} {n : ℕ} (hx : 0 < x) (hn : 0 < n) :
    unit n ≤ x ↔ 1 / x ≤ (n : ℚ) := by
  rw [unit, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℚ) < n), div_le_iff₀ hx,
    mul_comm x (n : ℚ)]

private theorem rem_nonpos (A : Set ℕ) {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    remainder A x t = 0 := by
  cases t <;> simp [remainder, Erdos282.greedyUnitFractionRem, hx]

private theorem rem_zero (A : Set ℕ) {x : ℚ} (hx : 0 < x) :
    remainder A x 0 = x - unit (sInf (candidates A x)) := by
  change Erdos282.greedyUnitFractionRem A x 0 = _
  rw [Erdos282.greedyUnitFractionRem, if_neg hx.not_ge] <;> rfl

private theorem rem_succ (A : Set ℕ) {x : ℚ} (hx : 0 < x) (t : ℕ) :
    remainder A x (t + 1) =
      remainder (A \ {sInf (candidates A x)}) (x - unit (sInf (candidates A x))) t := by
  change Erdos282.greedyUnitFractionRem A x (t + 1) = _
  rw [Erdos282.greedyUnitFractionRem, if_neg hx.not_ge] <;> rfl

private theorem rem_without_candidates {x : ℚ} (hx : 0 < x) (t : ℕ) :
    ∀ A : Set ℕ, ¬ (candidates A x).Nonempty → remainder A x t = x := by
  induction t with
  | zero =>
    intro A hA
    rw [rem_zero A hx, Set.not_nonempty_iff_eq_empty.mp hA, Nat.sInf_empty]
    simp [unit]
  | succ t ih =>
    intro A hA
    have hs : sInf (candidates A x) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hA, Nat.sInf_empty]
    rw [rem_succ A hx, hs, show unit 0 = 0 by simp [unit], sub_zero]
    apply ih
    rintro ⟨m, hm⟩
    exact hA ⟨m, hm.1.1, hm.2⟩

private theorem prepend_footprint {A : Set ℕ} {x : ℚ} {n : ℕ} {s : Finset ℕ}
    (hx : 0 < x) (hmin : IsLeast (candidates A x) n)
    (hs : x - unit n = weight s) (hfit : Fits s (A \ {n})) :
    x = weight (insert n s) ∧ Fits (insert n s) A := by
  obtain ⟨hs0, hsA, hsAllowed⟩ := hfit
  have hn : n ∉ s := fun h => (hsA h).2 rfl
  have hsum : x = weight (insert n s) := by rw [weight_insert hn]; linarith only [hs]
  refine ⟨hsum, by simp [(candidate_pos hx hmin.1).ne, hs0], ?_, ?_⟩
  · intro m hm
    change m ∈ insert n s at hm
    rcases Finset.mem_insert.mp hm with rfl | hmem
    · exact hmin.1.1
    · exact (hsA hmem).1
  · intro m hm
    change m ∈ insert n s ∨ m = 0 ∨ tailWeight (insert n s) m < unit m
    by_cases hmem : m ∈ insert n s
    · exact Or.inl hmem
    by_cases hm0 : m = 0
    · exact Or.inr (Or.inl hm0)
    refine Or.inr (Or.inr ?_)
    by_cases hmn : m < n
    · have hlt : x < unit m := by
        apply lt_of_not_ge
        intro hle
        have hc : m ∈ candidates A x := ⟨hm, (unit_le_iff hx (Nat.pos_of_ne_zero hm0)).mp hle⟩
        exact hmn.not_ge (hmin.2 hc)
      have htail : tailWeight (insert n s) m ≤ x := by
        rw [hsum]
        exact weight_mono (Finset.filter_subset _ _)
      exact htail.trans_lt hlt
    · rcases hsAllowed (show m ∈ A \ {n} from
        ⟨hm, fun e => hmem (Finset.mem_insert.2 (Or.inl e))⟩) with hs' | h0 | h
      · exact (hmem (Finset.mem_insert_of_mem hs')).elim
      · exact (hm0 h0).elim
      · simpa only [tailWeight, Finset.filter_insert, if_neg hmn] using h

private theorem footprint_of_zero (t : ℕ) :
    ∀ {A : Set ℕ} {x : ℚ}, 0 ≤ x → remainder A x t = 0 →
      ∃ s : Finset ℕ, x = weight s ∧ Fits s A := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro A x hx ht
    by_cases hx0 : x = 0
    · exact ⟨∅, hx0.trans weight_empty.symm, fits_empty A⟩
    have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hne : (candidates A x).Nonempty := by
      by_contra hnone
      exact hxpos.ne' ((rem_without_candidates hxpos t A hnone).symm.trans ht)
    let n := sInf (candidates A x)
    have hleast : IsLeast (candidates A x) n :=
      ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
    have hrem : 0 ≤ x - unit n :=
      sub_nonneg.mpr ((unit_le_iff hxpos (candidate_pos hxpos hleast.1)).mpr hleast.1.2)
    have htail : ∃ s : Finset ℕ, x - unit n = weight s ∧ Fits s (A \ {n}) := by
      cases t with
      | zero =>
        exact ⟨∅, ((rem_zero A hxpos).symm.trans ht).trans weight_empty.symm, fits_empty _⟩
      | succ t =>
        exact ih t (Nat.lt_succ_self t) hrem ((rem_succ A hxpos t).symm.trans ht)
    obtain ⟨s, hsum, hfit⟩ := htail
    exact ⟨insert n s, prepend_footprint hxpos hleast hsum hfit⟩

private theorem zero_of_footprint (s : Finset ℕ) :
    ∀ A : Set ℕ, Fits s A → ∀ t : ℕ, s.card ≤ t → remainder A (weight s) t = 0 := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro A _ t _
    simpa only [weight_empty] using rem_nonpos A (x := 0) le_rfl t
  | insert n s hmin ih =>
    intro A hfit t ht
    obtain ⟨h0, hsub, hallowed⟩ := hfit
    have hn : n ∉ s := fun hm => (lt_irrefl n) (hmin n hm)
    have hnpos : 0 < n :=
      Nat.pos_of_ne_zero fun hn0 => h0 (Finset.mem_insert.mpr (Or.inl hn0.symm))
    have hnle : unit n ≤ weight (insert n s) := by
      rw [weight_insert hn]
      linarith only [weight_nonneg s]
    have hx : 0 < weight (insert n s) := (unit_pos hnpos).trans_le hnle
    have hselect : sInf (candidates A (weight (insert n s))) = n := by
      apply IsLeast.csInf_eq
      refine ⟨⟨hsub (Finset.mem_insert_self _ _), (unit_le_iff hx hnpos).mp hnle⟩, ?_⟩
      intro m hm
      apply le_of_not_gt
      intro hmn
      have hlt : ∀ k ∈ insert n s, m < k := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hmn
        · exact hmn.trans (hmin k hk')
      have htail : tailWeight (insert n s) m = weight (insert n s) := by
        rw [tailWeight, Finset.filter_true_of_mem hlt]
      have hmpos := candidate_pos hx hm
      rcases hallowed hm.1 with hmem | hzero | hbound
      · exact (lt_irrefl m) (hlt m hmem)
      · exact hmpos.ne' hzero
      · rw [htail] at hbound
        exact hbound.not_ge ((unit_le_iff hx hmpos).mpr hm.2)
    have hfit' : Fits s (A \ {n}) := by
      refine ⟨fun hm => h0 (Finset.mem_insert_of_mem hm), ?_, ?_⟩
      · intro m hm
        change m ∈ s at hm
        exact ⟨hsub (Finset.mem_insert_of_mem hm),
          fun heq => (hmin m hm).ne' (Set.mem_singleton_iff.mp heq)⟩
      · intro m hm
        change m ∈ s ∨ m = 0 ∨ tailWeight s m < unit m
        rcases hallowed hm.1 with hmem | hzero | hbound
        · refine Or.inl ((Finset.mem_insert.mp hmem).resolve_left ?_)
          exact fun heq => hm.2 (Set.mem_singleton_iff.mpr heq)
        · exact Or.inr (Or.inl hzero)
        · refine Or.inr (Or.inr (lt_of_le_of_lt ?_ hbound))
          unfold tailWeight
          exact weight_mono (Finset.filter_subset_filter _ (Finset.subset_insert n s))
    have hrem : weight (insert n s) - unit n = weight s := by
      rw [weight_insert hn, add_sub_cancel_left]
    rw [Finset.card_insert_of_notMem hn] at ht
    cases t with
    | zero => omega
    | succ t =>
      rw [rem_succ A hx, hselect, hrem]
      exact ih _ hfit' t (by omega)

theorem classification (x : ℚ) (A : Set ℕ) :
    Erdos282.greedyUnitFractionRem A x =ᶠ[atTop] (0 : ℕ → ℚ) ↔
      x ≤ 0 ∨ ∃ s : Finset ℕ, x = weight s ∧ 0 ∉ s ∧ (↑s : Set ℕ) ⊆ A ∧ A ⊆ allowed s := by
  constructor
  · intro hterm
    rcases le_or_gt x 0 with hx | hx
    · exact Or.inl hx
    · obtain ⟨t, ht⟩ := eventually_atTop.mp hterm
      exact Or.inr (footprint_of_zero t hx.le (ht t le_rfl))
  · rintro (hx | ⟨s, rfl, hs0, hsub, hallowed⟩)
    · exact eventually_atTop.mpr ⟨0, fun t _ => rem_nonpos A hx t⟩
    · exact eventually_atTop.mpr ⟨s.card, zero_of_footprint s A ⟨hs0, hsub, hallowed⟩⟩

end GreedyDenominators

/-- For each finite set `s` of positive denominators, every set between `s` and
`allowed s` gives a terminating pair with rational coordinate `weight s`. -/
def OMA.answer : Set (ℚ × Set ℕ) :=
  {p | p.1 ≤ 0 ∨ ∃ s : Finset ℕ,
    p.1 = GreedyDenominators.weight s ∧ 0 ∉ s ∧ (↑s : Set ℕ) ⊆ p.2 ∧
      p.2 ⊆ GreedyDenominators.allowed s}

theorem OMA.solution : Erdos282.erdos_282.variants.general.answer = OMA.answer → type_of% @Erdos282.erdos_282.variants.general := by
  intro h
  rw [h]
  intro x A
  simpa only [OMA.answer, Set.mem_ofPred_eq] using GreedyDenominators.classification x A
