import OMAStatements.S_mo_58586_c2
open OMA.S_mo_58586_c2 Matrix
namespace Search58586
variable {n : ℕ} {F : X n → Y n}

def Aff (F : X n → Y n) : Prop :=
  ∀ (x v : X n) (t : ℝ) (j : J n),
    F (x - t • v) j = F x j - t * (F v j - F 0 j)

lemma initial (M : Matrix (Fin n) (Fin n) ℝ) (q : X n) : Aff (start M q) := by
  intro x v t j
  cases j with
  | inl i => simp [start]
  | inr i =>
    simp [start, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
    ring

lemma projected (h : Aff F) (i : Fin n) (k : J n) : Aff (pivot F i k) := by
  intro x v t j
  simp only [pivot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h x v t]
  ring

lemma sound (l : List (Fin n)) (h : Aff F) {y : Y n} (hy : y ∈ leaves F l) :
    ∃ x, F x = y := by
  induction l generalizing F with
  | nil =>
    simp [leaves] at hy
    exact ⟨0, hy.symm⟩
  | cons i l ih =>
    simp only [leaves, List.mem_append, List.mem_flatMap] at hy
    rcases hy with hy | ⟨k, _, hk⟩
    · exact ih h hy
    obtain ⟨x, rfl⟩ := ih (projected h i k) hk
    refine ⟨x - (F x k / (F (unitVec i) - F 0) k) • unitVec i, ?_⟩
    funext j
    exact h _ _ _ _

lemma step {y : Y n} (hy : good y) (d : Y n) {a : ℝ} (ha : 0 ≤ a) :
    ∃ t : ℝ, good (y - t • d) ∧
      (t = a ∨ ∃ j, d j ≠ 0 ∧ t = y j / d j) := by
  let s := Finset.univ.filter (fun j => d j ≠ 0 ∧ 0 ≤ y j / d j)
  let b := insert a (s.image fun j => y j / d j)
  obtain ⟨t, ht, hm⟩ := Finset.exists_min_image b id ⟨a, Finset.mem_insert_self ..⟩
  change ∀ r ∈ b, t ≤ r at hm
  have bound (j) (hn : d j ≠ 0) (hp : 0 ≤ y j / d j) : t ≤ y j / d j :=
    hm _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, hp⟩, rfl⟩))
  have info : 0 ≤ t ∧ (t = a ∨ ∃ j, d j ≠ 0 ∧ t = y j / d j) := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨ha, Or.inl rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp hj
    exact ⟨hp, Or.inr ⟨j, hn, rfl⟩⟩
  have keep (j) (hz : y j = 0) : (y - t • d) j = 0 := by
    by_cases h : d j = 0
    · simp [hz, h]
    have hle := bound j h (by simp [hz])
    rw [hz, zero_div] at hle
    simp [le_antisymm hle info.1, hz]
  refine ⟨t, ⟨?_, ?_⟩, info.2⟩
  · intro j
    change 0 ≤ y j - t * d j
    apply sub_nonneg.mpr
    by_cases h : 0 < d j
    · exact (le_div_iff₀ h).mp (bound j h.ne' (div_nonneg (hy.1 j) h.le))
    exact (mul_nonpos_of_nonneg_of_nonpos info.1 (le_of_not_gt h)).trans (hy.1 j)
  · intro i
    exact mul_eq_zero.mpr ((mul_eq_zero.mp (hy.2 i)).imp (keep _) (keep _))

lemma count (F : X n → Y n) (l : List (Fin n)) :
    (leaves F l).length = (1 + 2*n)^l.length := by
  induction l generalizing F with
  | nil => simp [leaves]
  | cons i l ih =>
    simp [leaves, List.length_flatMap, ih, List.map_const', List.sum_replicate, OMA.S_mo_58586_c2.J, pow_succ]
    ring

lemma complete (l : List (Fin n)) (h : Aff F) (x : X n) (hx : 0 ≤ x)
    (hs : ∀ k, k ∉ l → x k = 0) (hg : good (F x)) :
    ∃ y ∈ leaves F l, good y := by
  induction l generalizing F x with
  | nil =>
    have he : x = 0 := funext fun k => hs k (by simp)
    subst x
    exact ⟨_, by simp [leaves], hg⟩
  | cons i l ih =>
    let d := F (unitVec i) - F 0
    let u := x - x i • unitVec i
    have hu (k) : u k = if k = i then 0 else x k := by
      by_cases hk : k = i <;> simp [u, unitVec, hk]
    have hp : 0 ≤ u := by
      intro k
      rw [hu]
      split
      · exact le_rfl
      · exact hx k
    have hs' : ∀ k, k ∉ l → u k = 0 := by
      intro k hk
      rw [hu]
      split
      · rfl
      · exact hs k (by simp_all only [List.mem_cons, not_or]; tauto)
    obtain ⟨t, ht, ht'⟩ := step hg d (hx i)
    have eqn (k) : F u k = F x k - x i * d k := h _ _ _ _
    rcases ht' with rfl | ⟨j, hj, rfl⟩
    · have he : F u = F x - x i • d := funext eqn
      obtain ⟨y, hy, gy⟩ := ih h u hp hs' (he.symm ▸ ht)
      exact ⟨y, List.mem_append_left _ hy, gy⟩
    · have he : pivot F i j u = F x - (F x j / d j) • d := by
        funext k
        change F u k - F u j / d j * d k = F x k - F x j / d j * d k
        rw [eqn, eqn, sub_div, mul_div_cancel_right₀ _ hj]
        ring
      obtain ⟨y, hy, gy⟩ := ih (projected h i j) u hp hs' (he.symm ▸ ht)
      exact ⟨y, List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, by simp, hy⟩), gy⟩

variable {M : Matrix (Fin n) (Fin n) ℝ} {q : X n}

lemma uniqueResidual (hp : M.PosSemidef) {z w : X n} (hz : lcp M q z) (hw : lcp M q w) :
    M *ᵥ z + q = M *ᵥ w + q := by
  have hn := hp.dotProduct_mulVec_nonneg (z - w)
  have he := hp.dotProduct_mulVec_zero_iff (z - w)
  rw [star_trivial] at hn he
  have e : M *ᵥ (z - w) = (M *ᵥ z + q) - (M *ᵥ w + q) := by
    rw [mulVec_sub, add_sub_add_right_eq_sub]
  apply sub_eq_zero.mp
  rw [← e, ← he]
  refine le_antisymm ?_ hn
  rw [e, sub_dotProduct, dotProduct_sub, dotProduct_sub, hz.2.2, hw.2.2]
  have a := dotProduct_nonneg_of_nonneg hz.1 hw.2.1
  have b := dotProduct_nonneg_of_nonneg hw.1 hz.2.1
  linarith

lemma correct (tri : ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → M i j = 0)
    (x : X n) : good (start M q x) ↔ lcp M q x := by
  have e (i : Fin n) : start M q x (.inr i) = (M *ᵥ x + q) i := by
    change (∑ j ∈ band i, M i j * x j) + q i = (∑ j, M i j * x j) + q i
    congr 1
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp [band, Fin.ext_iff] at hj
    rw [tri i j (by omega), zero_mul]
  constructor
  · intro h
    refine ⟨fun i => h.1 (.inl i), fun i => (e i) ▸ h.1 (.inr i), Finset.sum_eq_zero ?_⟩
    intro i _
    change x i * (M *ᵥ x + q) i = 0
    rw [← e]
    exact h.2 i
  · rintro ⟨hx, hr, hd⟩
    constructor
    · rintro (i | i)
      · exact hx i
      · rw [e]; exact hr i
    · intro i
      rw [e]
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun j => x j * (M *ᵥ x + q) j)
        (fun j _ => mul_nonneg (hx j) (hr j))).mp hd i (Finset.mem_univ _)

end Search58586

open Search58586

theorem OMA.solution : type_of% @OMA.S_mo_58586_c2.main := by
  intro n M q hp tri
  have safe : ∀ z ∈ solve M q, lcp M q z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨hm, hg⟩ := List.mem_filter.mp hy
    obtain ⟨x, rfl⟩ := sound _ (initial M q) hm
    apply (correct tri x).mp
    unfold good
    exact of_decide_eq_true hg
  refine ⟨by simp [count], safe, ⟨?_, ?_⟩, fun z hz w hw => uniqueResidual hp (safe z hz) hw⟩
  · intro h
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨z, safe z hz⟩
  · rintro ⟨x, hx⟩ hempty
    obtain ⟨y, hy, hg⟩ := complete (List.finRange n) (initial M q) x hx.1
      (by simp) ((correct tri x).mpr hx)
    have hm : (fun i => y (.inl i)) ∈ solve M q :=
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, decide_eq_true hg⟩, rfl⟩
    simp [hempty] at hm
