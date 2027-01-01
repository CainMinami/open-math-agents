import OMAStatements.S_oeis_a133787_c2
import Mathlib

namespace PfA133787
open OMA.S_oeis_a133787_c2

theorem col_first {r : ℕ} (len : Fin r → ℕ) (h : Antitone len) (S : Finset (Fin r)) (k j : ℕ) :
    min k (colLen len S j) ≤ ((firstRows S k).filter fun i => j < len i).card := by
  by_cases hc : ∀ i ∈ S, j < len i → i ∈ firstRows S k
  · refine (min_le_right _ _).trans (Finset.card_le_card ?_)
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hc i hi.1 hi.2, hi.2⟩
  · push Not at hc
    obtain ⟨i, hi, hj, hn⟩ := hc
    have h1 : k ≤ (S.filter fun i' => i' < i).card := by
      by_contra hlt
      push Not at hlt
      exact hn (Finset.mem_filter.2 ⟨hi, hlt⟩)
    refine (min_le_left _ _).trans ?_
    -- induct on rows: the first k rows all lie before i
    have key : ∀ (S' : Finset (Fin r)) (k : ℕ), k ≤ S'.card → k ≤ (firstRows S' k).card := by
      intro S' k hk
      by_contra hlt
      push Not at hlt
      have hne : (S' \ firstRows S' k).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 he)
        omega
      obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ id hne
      rw [Finset.mem_sdiff] at hm
      have h3 : (S'.filter fun i' => i' < m) ⊆ firstRows S' k := by
        intro x hx
        rw [Finset.mem_filter] at hx
        by_contra hxn
        have := hmin x (Finset.mem_sdiff.2 ⟨hx.1, hxn⟩)
        exact absurd hx.2 (not_lt.2 this)
      exact hm.2 (Finset.mem_filter.2 ⟨hm.1, lt_of_le_of_lt (Finset.card_le_card h3) hlt⟩)
    have h2 : k ≤ S.card := h1.trans (Finset.card_le_card (Finset.filter_subset _ _))
    refine (key S k h2).trans (Finset.card_le_card ?_)
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨hx, lt_of_lt_of_le hj (h ?_)⟩
    by_contra hxi
    push Not at hxi
    have hx' := (Finset.mem_filter.1 hx).2
    have : (S.filter fun i' => i' < i) ⊆ S.filter fun i' => i' < x := by
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hxi⟩
    have := Finset.card_le_card this
    omega

theorem wide {r : ℕ} (len : Fin r → ℕ) (hp : IsPartition len) (T : Fin r → ℕ → ℕ) (hT : IsLatinTableau len T) : IsWide len := by
  classical
  intro S k
  obtain ⟨t1, t2, t3⟩ := hT
  set N := ∑ i, len i with hN
  have hlen : ∀ i, len i ≤ N := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have row : ∀ i, ((Finset.range k).filter fun j => j < len i).card ≤ ((Finset.range N).filter fun j => j < len i ∧ T i j < k).card := by
    intro i
    have : ((Finset.range k).filter fun j => j < len i) ⊆ ((Finset.range N).filter fun j => j < len i ∧ T i j < k).image (T i) := by
      intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨j, ⟨hj, hs'⟩, -⟩ := t1 i s hs.2
      refine Finset.mem_image.2 ⟨j, ?_, hs'⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_lt_of_le hj (hlen i), hj, by omega⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have col : ∀ j, (S.filter fun i => j < len i ∧ T i j < k).card ≤ min k (colLen len S j) := by
    intro j
    refine le_min ?_ (Finset.card_le_card fun i hi => ?_)
    · have : (S.filter fun i => j < len i ∧ T i j < k).card ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn (fun i => T i j)
        · intro i hi
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi
          simpa using hi.2.2
        · intro i hi i' hi' he
          simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hi'
          exact t3 i i' j hi.2.1 hi'.2.1 he
      simpa using this
    · rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
  calc ∑ j ∈ Finset.range k, colLen len S j
      = ∑ i ∈ S, ((Finset.range k).filter fun j => j < len i).card := by
        unfold colLen; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ i ∈ S, ((Finset.range N).filter fun j => j < len i ∧ T i j < k).card := Finset.sum_le_sum fun i _ => row i
    _ = ∑ j ∈ Finset.range N, (S.filter fun i => j < len i ∧ T i j < k).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range N, ((firstRows S k).filter fun i => j < len i).card :=
        Finset.sum_le_sum fun j _ => (col j).trans (col_first len hp.1 S k j)
    _ = ∑ i ∈ firstRows S k, ((Finset.range N).filter fun j => j < len i).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ i ∈ firstRows S k, len i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : ((Finset.range N).filter fun j => j < len i) = Finset.range (len i) := by
          ext j; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
          exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hlen i), h⟩⟩
        rw [this, Finset.card_range]

/-- the filling used for the small examples -/
def T0 {r : ℕ} (i : Fin r) (j : ℕ) : ℕ := (i.val + j) % 2

theorem w2 : IsWide ![2] := by
  refine wide _ ⟨by intro a b _; fin_cases a; fin_cases b; simp, by decide⟩ T0 ⟨?_, ?_, ?_⟩
  · intro i s hs; fin_cases i
    simp at hs
    refine ⟨s, ⟨by simpa using hs, by simp [T0]; omega⟩, ?_⟩
    rintro j ⟨h1, h2⟩; simp [T0] at h1 h2; omega
  · intro i j _; fin_cases i; simp [T0]; omega
  · intro i i' j _ _ _; exact Subsingleton.elim _ _

theorem w22 : IsWide ![2, 2] := by
  refine wide _ ⟨by intro a b _; fin_cases a <;> fin_cases b <;> simp, by decide⟩ T0 ⟨?_, ?_, ?_⟩
  · intro i s hs
    fin_cases i
    · simp at hs
      refine ⟨s, ⟨by simpa using hs, by simp [T0]; omega⟩, ?_⟩
      rintro j ⟨h1, h2⟩; simp [T0] at h1 h2; omega
    · simp at hs
      refine ⟨1 - s, ⟨by simp, by simp [T0]; omega⟩, ?_⟩
      rintro j ⟨h1, h2⟩; simp [T0] at h1 h2; omega
  · intro i j _; fin_cases i <;> simp [T0] <;> omega
  · intro i i' j _ _ h; fin_cases i <;> fin_cases i' <;> simp [T0] at h ⊢ <;> omega

/-- the filling 1 0 / 0 of the partition 2,1 -/
def T1 (i : Fin 2) (j : ℕ) : ℕ := if i = 0 then 1 - j else 0

theorem w21 : IsWide ![2, 1] := by
  refine wide _ ⟨by intro a b h; fin_cases a <;> fin_cases b <;> simp at h ⊢, by decide⟩ T1 ⟨?_, ?_, ?_⟩
  · intro i s hs
    fin_cases i
    · simp at hs
      refine ⟨1 - s, ⟨by simp, by simp [T1]; omega⟩, ?_⟩
      rintro j ⟨h1, h2⟩; simp [T1] at h1 h2; omega
    · simp at hs
      refine ⟨0, ⟨by simp, by simp [T1, hs]⟩, ?_⟩
      rintro j ⟨h1, h2⟩; simpa using h1
  · intro i j _; fin_cases i <;> simp [T1]
  · intro i i' j h1 h2 h; fin_cases i <;> fin_cases i' <;> simp [T1] at h h1 h2 ⊢ <;> omega

theorem n11 : ¬ IsWide ![1, 1] := by
  intro h
  exact absurd (h Finset.univ 1) (by decide)

end PfA133787

theorem OMA.solution : type_of% @OMA.S_oeis_a133787_c2.main :=
  ⟨fun _ len hp ⟨T, hT⟩ => PfA133787.wide len hp T hT, PfA133787.w2, PfA133787.w21, PfA133787.w22, PfA133787.n11⟩
