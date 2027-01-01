import OMAStatements.S_mo_444265_c2

open Finset

private lemma smallStep (a b d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t ≤ b ∧ t * a < d := by
  have hp : 0 < |a| + 1 := by positivity
  let t := min b (d / (|a| + 1))
  have ht : 0 < t := lt_min hb (div_pos hd hp)
  exact ⟨t, ht, min_le_left _ _, lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (show a < |a| + 1 by linarith [le_abs_self a]) ht)
    ((le_div_iff₀ hp).mp (min_le_right _ _))⟩

variable {n : ℕ}

private def energy (A : Fin n → Fin n → ℝ) (p : ℝ) (u : Fin n → ℝ) :=
  (∑ i, ∑ j, u i * u j * A i j) + p * ∑ i, u i

private def row (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) :=
  ∑ j, (A i j + A j i) * u j

private lemma decrease (A : Fin n → Fin n → ℝ) (p : ℝ) (u : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    energy A p (fun j => u j - if j = i then t else 0) =
      energy A p u + t * (t * A i i - (row A u i + p)) := by
  simp [energy, row, sub_mul, mul_sub, ite_mul, mul_ite, sum_sub_distrib,
    add_mul, sum_add_distrib]
  simp only [mul_add, mul_sum, mul_left_comm, mul_comm]
  ring

private lemma rowSum (A : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    ∑ i, u i * row A u i = 2 * ∑ i, ∑ j, u i * u j * A i j := by
  simp only [row, mul_sum, add_mul, mul_add, sum_add_distrib, two_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

-- A small positive linear penalty makes every active row strictly negative.
private lemma findSupport (A : Fin n → Fin n → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : (∑ i, ∑ j, c i * c j * A i j) < 0) :
    ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ (∃ i, 0 < u i) ∧
      ∀ i, 0 < u i → row A u i < 0 := by
  obtain ⟨p, hp, _, hpc⟩ := smallStep (∑ i, c i) 1 _ one_pos (neg_pos.mpr h)
  have he : energy A p c < 0 := by unfold energy; linarith
  have cm : c ∈ Set.Icc 0 c := ⟨hc, le_rfl⟩
  have cont : Continuous (energy A p) := by unfold energy; fun_prop
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMinOn ⟨c, cm⟩ cont.continuousOn
  have h0 : ∀ i, 0 ≤ u i := hu.1
  refine ⟨u, h0, ?_, ?_⟩
  · by_contra! hz
    have eu : u = 0 := funext fun i => le_antisymm (hz i) (h0 i)
    have hn := lt_of_le_of_lt (hm cm) he
    simp [eu, energy] at hn
  · intro i hi
    by_contra! hr
    obtain ⟨t, ht, hti, htp⟩ := smallStep (A i i) (u i) p hi hp
    have mem : (fun j => u j - if j = i then t else 0) ∈ Set.Icc 0 c := by
      constructor
      · intro j
        change 0 ≤ u j - _
        split
        · subst j; exact sub_nonneg.mpr hti
        · simpa using h0 j
      · intro j
        exact le_trans (sub_le_self _ (by split <;> positivity)) (hu.2 j)
    have bound : energy A p u ≤ energy A p (fun j => u j - if j = i then t else 0) := hm mem
    rw [decrease] at bound
    have hn := mul_neg_of_pos_of_neg ht
      (show t * A i i - (row A u i + p) < 0 by linarith)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_444265_c2.main := by
  intro f
  constructor
  · intro h n hn x bad
    obtain ⟨w, hw, hr⟩ := bad
    let A := fun i j => f (x i - x j)
    have neg : (∑ i, w i * row A w i) < 0 :=
      sum_neg (fun i _ => mul_neg_of_pos_of_neg (hw i) (hr i))
        ⟨⟨0, hn⟩, mem_univ _⟩
    rw [rowSum] at neg
    exact (not_lt_of_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (h n x w fun i => (hw i).le))) neg
  · intro h n x c hc
    by_contra! hn
    let A := fun i j => f (x i - x j)
    obtain ⟨u, hu, ⟨k, hk⟩, hr⟩ := findSupport A c hc hn
    let s := univ.filter fun i => 0 < u i
    have pos : ∀ i : ↥s, 0 < u i := fun i => (mem_filter.mp i.property).2
    let e := (Fintype.equivFin ↥s).symm
    have ne : Nonempty ↥s := ⟨⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩⟩
    apply h (Fintype.card ↥s) (Fintype.card_pos_iff.mpr ne) (fun i => x (e i))
    refine ⟨fun i => u (e i), fun i => pos (e i), ?_⟩
    intro i
    let g := fun j => (A (e i) j + A j (e i)) * u j
    change (∑ j, g (e j)) < 0
    calc
      _ = ∑ j : ↥s, g j := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ s, g j := sum_attach s g
      _ = ∑ j, g j := by
        apply sum_filter_of_ne
        intro j _ hj
        exact lt_of_le_of_ne (hu j) (fun hz => hj (by simp [g, ← hz]))
      _ < 0 := hr (e i) (pos (e i))
