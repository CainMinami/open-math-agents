import FormalConjectures.ErdosProblems.«1087»

-- Credit: @Asad-Iqbal407, proof written by Claude Opus 5.6 (first solve: @senamakel)
-- Shortens the accepted proof: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1087.erdos_1087.variants.upper.lean

/-!
Shorter proof of the bound `O(n ^ (7 / 2))` of Erdős and Purdy [ErPu71].

A 4-set with a repeated distance is `{a, b, c, d}` with `|c d| = |c a|` or `|c d| = |a b|`. So for each of the `n ^ 2`
pairs `(a, b)`, the point `d` lies on a circle around `c` whose radius depends only on `c`. As in the accepted proof, such
pairs `(c, d)` are counted by the method of Kővári, Sós and Turán: two circles meet in at most two points, so there are at
most `√(3 * n ^ 3)` of them. One lemma `K` covers both cases.
-/

open Finset Erdos1087 EuclideanGeometry
open scoped Classical

theorem K (P : Finset ℝ²) (r : ℝ² → ℝ) : (#{p ∈ P ×ˢ P | dist p.1 p.2 = r p.1} : ℝ) ≤ √(3 * #P ^ 3) := by
  let e c d : ℝ := if dist c d = r c then 1 else 0
  refine Real.le_sqrt_of_sq_le ?_
  calc
    _ = (∑ d ∈ P, ∑ c ∈ P, e c d) ^ 2 := by
      rw [sum_comm, ← sum_product' (f := e)]
      simp [e]
    _ ≤ #P * ∑ d ∈ P, (∑ c ∈ P, e c d) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = #P * ∑ c ∈ P, ∑ c' ∈ P, ∑ d ∈ P, e c d * e c' d := by
      simp_rw [sq, sum_mul_sum]
      rw [sum_comm]
      congr! 2
      exact sum_comm
    _ ≤ #P * ∑ c ∈ P, ∑ c' ∈ P, ((if c = c' then (#P : ℝ) else 0) + 2) := by
      gcongr with c _ c' _
      split_ifs with h
      · refine (sum_le_card_nsmul P _ 1 fun d _ => ?_).trans (by simp)
        simp only [e]
        split_ifs <;> norm_num
      · rw [sum_congr rfl fun d _ => (by grind : _ = if dist c d = r c ∧ dist c' d = r c' then (1 : ℝ) else 0), sum_boole, zero_add]
        norm_cast
        by_contra! l
        have ⟨x, hx, y, hy, z, hz, xy, xz, yz⟩ := two_lt_card.1 l
        simp only [mem_filter, dist_comm c, dist_comm c'] at hx hy hz
        have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin h xy hx.2.1 hy.2.1 hz.2.1 hx.2.2 hy.2.2 hz.2.2
        grind
    _ = _ := by
      simp [sum_add_distrib]
      ring

theorem OMA.solution : type_of% @Erdos1087.erdos_1087.variants.upper := by
  refine .of_bound 4 (.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine (Nat.le_floor_iff (by positivity)).1 (csSup_le' ?_)
  rintro _ ⟨P, rfl, rfl⟩
  refine Nat.le_floor ?_
  have A : degenerateCount P ≤ _ := (card_le_card (t := (P ×ˢ P).biUnion fun q => ({p ∈ P ×ˢ P | dist p.1 p.2 = dist p.1 q.1} ∪ {p ∈ P ×ˢ P | dist p.1 p.2 = dist q.1 q.2}).image fun p => {q.1, q.2, p.1, p.2}) fun S hS => by
    have ⟨h, r⟩ := mem_filter.1 hS
    have ⟨s, h⟩ := mem_powersetCard.1 h
    suffices ∃ a b c d, {a, b, c, d} = S ∧ (dist c d = dist c a ∨ dist c d = dist a b) by
      obtain ⟨a, b, c, d, rfl, i⟩ := this
      simp only [insert_subset_iff, singleton_subset_iff] at s
      simp only [mem_biUnion, mem_image]
      exact ⟨(a, b), by simp [s], (c, d), by simpa [s] using i, rfl⟩
    have ⟨e, he, e', he', n, q⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (r.trans_eq (Sym2.card_image_offDiag S).symm) (f := Sym2.lift ⟨dist, dist_comm⟩) (by
      simp only [Set.MapsTo, coe_image, Set.forall_mem_image]
      exact fun x h => mem_image_of_mem _ h)
    simp only [mem_image, mem_offDiag] at he he'
    obtain ⟨⟨a, b⟩, ⟨ha, hb, ab⟩, rfl⟩ := he
    obtain ⟨⟨c, d⟩, ⟨hc, hd, cd⟩, rfl⟩ := he'
    change dist a b = dist c d at q
    have Q {x y z w} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S) (_ : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) : {x, y, z, w} = S := eq_of_subset_of_card_le (by simp [insert_subset_iff, *]) (by simp [*])
    have I {x y z} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (n : y ≠ z) (h : dist x y = dist x z) : ∃ a b c d, {a, b, c, d} = S ∧ (dist c d = dist c a ∨ dist c d = dist a b) := by
      have ⟨w, hw, i⟩ := exists_mem_notMem_of_card_lt_card (card_le_three.trans_lt (by omega) : #{x, y, z} < #S)
      simp at i
      have : x ≠ y := by
        rintro rfl
        simp at h
        exact n h
      have : x ≠ z := by
        rintro rfl
        simp at h
        exact n h.symm
      exact ⟨y, w, x, z, Q hy hw hx hz (by grind), .inl h.symm⟩
    simp only [ne_eq] at n
    by_cases a = c
    · exact I ha hb hd (by grind) (by grind)
    by_cases a = d
    · exact I ha hb hc (by grind) (by grind [dist_comm])
    by_cases b = c
    · exact I hb ha hd (by grind) (by grind [dist_comm])
    by_cases b = d
    · exact I hb ha hc (by grind) (by grind [dist_comm])
    exact ⟨a, b, c, d, Q ha hb hc hd (by grind), .inr q.symm⟩).trans (card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le.trans (card_union_le ..)))
  have A : (degenerateCount P : ℝ) ≤ _ := (Nat.cast_le.2 A).trans (by
    push_cast
    exact sum_le_card_nsmul _ _ _ fun q _ => add_le_add (K P (dist · q.1)) (K P fun _ => dist q.1 q.2))
  have e : (#P : ℝ) ^ (7 / 2 : ℝ) = √(#P ^ 7) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  refine A.trans ((le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by positivity)))
  rw [e, card_product, nsmul_eq_mul, mul_pow, mul_pow, ← two_mul, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  nlinarith [pow_nonneg (#P).cast_nonneg 7 (M₀ := ℝ)]
