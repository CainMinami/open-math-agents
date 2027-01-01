import OMAStatements.S_arxiv_2107_08947_c2
import Mathlib

namespace P2107
open OMA.S_arxiv_2107_08947_c2 Polynomial

noncomputable def rts : ClosedFormula → Finset ℝ
  | .nonneg P => P.roots.toFinset
  | .nonpos P => P.roots.toFinset
  | .zero P => P.roots.toFinset
  | .and φ ψ => rts φ ∪ rts ψ
  | .or φ ψ => rts φ ∪ rts ψ

lemma rts_card : ∀ φ : ClosedFormula, (rts φ).card ≤ φ.degSum
  | .nonneg P => (Multiset.toFinset_card_le _).trans P.card_roots'
  | .nonpos P => (Multiset.toFinset_card_le _).trans P.card_roots'
  | .zero P => (Multiset.toFinset_card_le _).trans P.card_roots'
  | .and φ ψ => (Finset.card_union_le _ _).trans (Nat.add_le_add (rts_card φ) (rts_card ψ))
  | .or φ ψ => (Finset.card_union_le _ _).trans (Nat.add_le_add (rts_card φ) (rts_card ψ))

lemma closed : ∀ φ : ClosedFormula, IsClosed φ.toSet
  | .nonneg P => isClosed_le continuous_const P.continuous
  | .nonpos P => isClosed_le P.continuous continuous_const
  | .zero P => isClosed_eq P.continuous continuous_const
  | .and φ ψ => (closed φ).inter (closed ψ)
  | .or φ ψ => (closed φ).union (closed ψ)

lemma atom (P : ℝ[X]) (x y : ℝ) (h : ∀ z ∈ Set.uIcc x y, z ∉ P.roots.toFinset) :
    P = 0 ∨ (0 < P.eval x ∧ 0 < P.eval y) ∨ (P.eval x < 0 ∧ P.eval y < 0) := by
  by_cases hP : P = 0
  · exact Or.inl hP
  right
  have hne : ∀ z ∈ Set.uIcc x y, P.eval z ≠ 0 := fun z hz h0 => h z hz (by simp [hP, h0])
  have hx := hne x Set.left_mem_uIcc
  have hy := hne y Set.right_mem_uIcc
  have iv := intermediate_value_uIcc (a := x) (b := y) (f := fun z => P.eval z) P.continuous.continuousOn
  have no : (0 : ℝ) ∉ Set.uIcc (P.eval x) (P.eval y) := fun h0 => by
    obtain ⟨z, hz, h1⟩ := iv h0
    exact hne z hz h1
  rw [Set.mem_uIcc] at no
  push Not at no
  rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
  · exact Or.inr ⟨a, b⟩
  · exact absurd (no.1 a.le) (not_lt.2 b.le)
  · exact absurd (no.2 b.le) (not_lt.2 a.le)
  · exact Or.inl ⟨a, b⟩

lemma const : ∀ (φ : ClosedFormula) (x y : ℝ), (∀ z ∈ Set.uIcc x y, z ∉ rts φ) → (x ∈ φ.toSet ↔ y ∈ φ.toSet)
  | .nonneg P, x, y, h => by
      change 0 ≤ P.eval x ↔ 0 ≤ P.eval y
      rcases atom P x y h with h | h | h
      · simp [h]
      · simp [h.1.le, h.2.le]
      · exact iff_of_false (not_le.2 h.1) (not_le.2 h.2)
  | .nonpos P, x, y, h => by
      change P.eval x ≤ 0 ↔ P.eval y ≤ 0
      rcases atom P x y h with h | h | h
      · simp [h]
      · exact iff_of_false (not_le.2 h.1) (not_le.2 h.2)
      · simp [h.1.le, h.2.le]
  | .zero P, x, y, h => by
      change P.eval x = 0 ↔ P.eval y = 0
      rcases atom P x y h with h | h | h
      · simp [h]
      · simp [h.1.ne', h.2.ne']
      · simp [h.1.ne, h.2.ne]
  | .and φ ψ, x, y, h => and_congr (const φ x y fun z hz h' => h z hz (Finset.mem_union_left _ h'))
      (const ψ x y fun z hz h' => h z hz (Finset.mem_union_right _ h'))
  | .or φ ψ, x, y, h => or_congr (const φ x y fun z hz h' => h z hz (Finset.mem_union_left _ h'))
      (const ψ x y fun z hz h' => h z hz (Finset.mem_union_right _ h'))

lemma seg_joined {S : Set ℝ} {x r : ℝ} (h : Set.uIcc x r ⊆ S) : JoinedIn S x r :=
  ((Set.ordConnected_uIcc.convex (𝕜 := ℝ)).isPathConnected ⟨x, Set.left_mem_uIcc⟩ |>.joinedIn x Set.left_mem_uIcc r
    Set.right_mem_uIcc).mono h

lemma nearest (φ : ClosedFormula) (hA : (rts φ).Nonempty) (x : ℝ) (hx : x ∈ φ.toSet) :
    ∃ r ∈ rts φ, r ∈ φ.toSet ∧ JoinedIn φ.toSet x r := by
  obtain ⟨r, hr, hmin⟩ := (rts φ).exists_min_image (fun r => |r - x|) hA
  have inner : ∀ t : ℝ, 0 < t → t ≤ 1 → r + t * (x - r) ∈ φ.toSet := by
    intro t t0 t1
    by_cases hrx : r = x
    · simpa [hrx] using hx
    refine (const φ x _ fun z hz hzr => ?_).1 hx
    have hz' := hmin z hzr
    have hd : |z - x| ≤ |r + t * (x - r) - x| := by
      have := Set.abs_sub_left_of_mem_uIcc hz
      exact this
    have he : r + t * (x - r) - x = (1 - t) * (r - x) := by ring
    rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)] at hd
    have hp : 0 < |r - x| := abs_pos.2 (sub_ne_zero.2 hrx)
    nlinarith
  have hrS : r ∈ φ.toSet := by
    have ht : Filter.Tendsto (fun t : ℝ => r + t * (x - r)) (nhdsWithin 0 (Set.Ioi 0)) (nhds r) := by
      have : Continuous (fun t : ℝ => r + t * (x - r)) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    refine (closed φ).mem_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact inner t ht.1 ht.2
  refine ⟨r, hr, hrS, seg_joined ?_⟩
  intro y hy
  by_cases hrx : r = x
  · rw [hrx, Set.uIcc_self] at hy; rw [hy]; exact hx
  rw [Set.uIcc_comm, ← segment_eq_uIcc, segment_eq_image'] at hy
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hy
  rcases t0.eq_or_lt with h | h
  · subst h; simpa using hrS
  · simpa using inner t h t1

end P2107

open OMA.S_arxiv_2107_08947_c2 P2107 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947_c2.main := by
  classical
  refine ⟨fun φ => ?_, fun d hd => ?_⟩
  · by_cases hA : (rts φ).Nonempty
    · refine ⟨(rts φ).filter (· ∈ φ.toSet), ⟨fun z hz => (Finset.mem_filter.1 hz).2, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨r, h1, h2, h3⟩ := nearest φ hA x hx
        exact ⟨r, Finset.mem_filter.2 ⟨h1, h2⟩, h3⟩
      · exact (Finset.card_filter_le _ _).trans ((rts_card φ).trans (le_max_right _ _))
    · have hA' : ∀ z, z ∉ rts φ := fun z hz => hA ⟨z, hz⟩
      by_cases hS : ∃ x, x ∈ φ.toSet
      · obtain ⟨x, hx⟩ := hS
        have all : ∀ y, y ∈ φ.toSet := fun y => (const φ x y fun z _ => hA' z).1 hx
        exact ⟨{0}, ⟨fun z _ => all z, fun y _ => ⟨0, by simp, seg_joined fun z _ => all z⟩⟩, by simp⟩
      · exact ⟨∅, ⟨by simp, fun x hx => absurd ⟨x, hx⟩ hS⟩, by simp⟩
  · let P : ℝ[X] := ∏ i ∈ Finset.range d, (X - C (i : ℝ))
    have hS : ∀ x, x ∈ (ClosedFormula.zero P).toSet ↔ ∃ i ∈ Finset.range d, x = i := by
      intro x
      change P.eval x = 0 ↔ _
      simp [P, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    have fin : (ClosedFormula.zero P).toSet.Finite := by
      refine ((Finset.range d).image (fun i : ℕ => (i : ℝ))).finite_toSet.subset fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := (hS x).1 hx
      simpa using hi
    refine ⟨.zero P, ?_, fun Z hZ => ?_⟩
    · change P.natDegree = d
      rw [natDegree_finsetProd_X_sub_C_eq_card]; simp
    · have sub : (Finset.range d).image (fun i : ℕ => (i : ℝ)) ⊆ Z := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨z, hz, γ, hγ⟩ := hZ.2 (i : ℝ) ((hS _).2 ⟨i, hi, rfl⟩)
        have : Set.uIcc (i : ℝ) z ⊆ (ClosedFormula.zero P).toSet := by
          have iv := intermediate_value_uIcc (a := 0) (b := 1) (f := γ) γ.continuous.continuousOn
          rw [γ.source, γ.target] at iv
          intro y hy
          obtain ⟨t, -, rfl⟩ := iv hy
          exact hγ t
        have he : (i : ℝ) = z := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · exact Set.Icc_infinite h (fin.subset (Set.Icc_subset_uIcc.trans this))
          · exact Set.Icc_infinite h (fin.subset (Set.Icc_subset_uIcc'.trans this))
        rw [he]; exact hz
      have := Finset.card_le_card sub
      rwa [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at this
