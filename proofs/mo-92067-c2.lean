import OMAStatements.S_mo_92067_c2

namespace OMA.S_mo_92067_c2

variable {n lo hi : ℕ} (y : Fin n → ℚ)

private def band (e : Edges) (c : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => inside e i.val = c

private theorem populated {e : Edges} (he : Valid lo hi e) (hn : hi ≤ n)
    (c : Bool) : (band (n := n) e c).Nonempty := by
  obtain ⟨_, hp, hl, hr⟩ := he
  cases c
  · refine ⟨⟨e.right, by omega⟩, ?_⟩
    simp [band, inside, Nat.mod_eq_of_lt hr]
  · refine ⟨⟨e.left, by omega⟩, ?_⟩
    simp [band, inside, Nat.mod_eq_of_lt (hl.trans hr), hl]

private theorem mean_bounds {a b : ℚ} (hy : ∀ i, a ≤ y i ∧ y i ≤ b)
    {e : Edges} (he : Valid lo hi e) (hn : hi ≤ n) (c : Bool) :
    a ≤ groupMean y e c ∧ groupMean y e c ≤ b := by
  let s := band (n := n) e c
  have hp : 0 < (s.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr (populated he hn c)
  change a ≤ (∑ i ∈ s, y i) / s.card ∧ (∑ i ∈ s, y i) / s.card ≤ b
  constructor
  · apply (le_div_iff₀ hp).2
    simpa [mul_comm] using
      (Finset.sum_le_sum (s := s) (fun i _ => (hy i).1))
  · apply (div_le_iff₀ hp).2
    simpa [mul_comm] using
      (Finset.sum_le_sum (s := s) (fun i _ => (hy i).2))

private theorem leastSquares (s : Finset (Fin n)) (hs : s.Nonempty) (z : ℚ) :
    let m := (∑ i ∈ s, y i) / s.card
    ∑ i ∈ s, (y i - m)^2 ≤ ∑ i ∈ s, (y i - z)^2 := by
  intro m
  have hp : 0 < (s.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hs
  have hz : ∑ i ∈ s, (y i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
      show m * s.card = ∑ i ∈ s, y i from div_mul_cancel₀ _ hp.ne', sub_self]
  calc
    _ ≤ (∑ i ∈ s, (y i - m)^2) + (∑ i ∈ s, (y i - m)) * (2 * (m-z)) +
        ∑ _i ∈ s, (m-z)^2 := by
      rw [hz, zero_mul, add_zero]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem fit_predict (e : Edges) (i : Fin n) :
    (fitEdges y e).predict i.val = groupMean y e (inside e i.val) := by
  unfold fitEdges
  dsimp only
  split <;> cases h : inside e i.val <;> simp [Fit.predict, h]

private theorem optimal {g : Fit} (hg : Valid lo hi g.edges) (hn : hi ≤ n) :
    loss y (fitEdges y g.edges) ≤ loss y g := by
  have part (c : Bool) :
      ∑ i ∈ band (n := n) g.edges c, (y i - (fitEdges y g.edges).predict i.val)^2 ≤
      ∑ i ∈ band (n := n) g.edges c, (y i - g.predict i.val)^2 := by
    let s := band (n := n) g.edges c
    let z := if c = g.highInside then g.plateau else g.sleep
    calc
      _ = ∑ i ∈ s, (y i - groupMean y g.edges c)^2 := by
        apply Finset.sum_congr rfl
        intro i hi'
        rw [fit_predict, (Finset.mem_filter.mp hi').2]
      _ ≤ ∑ i ∈ s, (y i - z)^2 := leastSquares y s (populated hg hn c) z
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi'
        rw [Fit.predict, (Finset.mem_filter.mp hi').2]
  have splitLoss (f : Fit) : loss y f =
      (∑ i ∈ band (n := n) g.edges true, (y i - f.predict i.val)^2) +
      ∑ i ∈ band (n := n) g.edges false, (y i - f.predict i.val)^2 := by
    unfold loss band
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases inside g.edges i.val <;> simp
  rw [splitLoss, splitLoss g]
  exact add_le_add (part true) (part false)

private theorem coverage (e : Edges) : e ∈ candidates lo hi ↔ Valid lo hi e := by
  rcases e with ⟨p,l,r⟩
  simp only [candidates, List.mem_flatMap, List.mem_range', one_mul, List.mem_range,
    List.mem_map, Edges.mk.injEq, Valid]
  constructor
  · rintro ⟨q, ⟨k,hk,rfl⟩, s, hs, t, ht, rfl,rfl,rfl⟩
    omega
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨p, ⟨p-lo, by omega, by omega⟩, r, h₄, l, h₃, rfl, rfl, rfl⟩

private theorem scan (xs : List Edges) (hx : ∀ e ∈ xs, Valid lo hi e)
    (seed : Edges) (hs : Valid lo hi seed) :
    let f := xs.foldl (fun best e =>
      let t := fitEdges y e
      if loss y t < loss y best then t else best) (fitEdges y seed)
    (∃ e, Valid lo hi e ∧ f = fitEdges y e) ∧
    loss y f ≤ loss y (fitEdges y seed) ∧
    ∀ e ∈ xs, loss y f ≤ loss y (fitEdges y e) := by
  induction xs generalizing seed with
  | nil => exact ⟨⟨seed, hs, rfl⟩, le_rfl, by simp⟩
  | cons x xs ih =>
    have ht : ∀ e ∈ xs, Valid lo hi e := fun e h => hx e (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    by_cases h : loss y (fitEdges y x) < loss y (fitEdges y seed)
    · rw [if_pos h]
      obtain ⟨ha,hb,hc⟩ := ih ht x (hx x (by simp))
      refine ⟨ha, hb.trans h.le, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb
      · exact hc e he
    · rw [if_neg h]
      obtain ⟨ha,hb,hc⟩ := ih ht seed hs
      refine ⟨ha,hb,?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hb.trans (le_of_not_gt h)
      · exact hc e he

end OMA.S_mo_92067_c2

open OMA.S_mo_92067_c2

theorem OMA.solution : type_of% @OMA.S_mo_92067_c2.main := by
  intro n lo hi a b raw hlo hhi hn hab y f
  have hy : ∀ i, a ≤ y i ∧ y i ≤ b := fun i =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hs : Valid lo hi ⟨lo, 0, 1⟩ := ⟨le_rfl, hhi, Nat.zero_lt_one, hlo⟩
  obtain ⟨⟨e,he,hf⟩,_,hmin⟩ := scan y (candidates lo hi)
    (fun t ht => (coverage t).mp ht) _ hs
  change f = fitEdges y e at hf
  have hv : Valid lo hi f.edges := by
    rw [hf]
    unfold fitEdges
    dsimp only
    split <;> exact he
  have hw : 0 < f.width ∧ f.width < f.edges.period := by
    obtain ⟨_,_,hl,hr⟩ := hv
    unfold Fit.width
    dsimp only
    split <;> omega
  have hp : 0 < (f.edges.period : ℚ) := by exact_mod_cast hw.1.trans hw.2
  refine ⟨hv, hw.1, Nat.sub_pos_of_lt hw.2, Nat.add_sub_of_le hw.2.le,
    div_pos (by exact_mod_cast hw.1) hp, (div_lt_one hp).2 (by exact_mod_cast hw.2),
    ?_⟩
  have hopt : ∀ g : Fit, Valid lo hi g.edges → loss y f ≤ loss y g :=
    fun g hg => (hmin g.edges ((coverage _).mpr hg)).trans (optimal y hg hn)
  have hu := mean_bounds y hy he hn true
  have hv' := mean_bounds y hy he hn false
  rw [hf] at hopt ⊢
  unfold fitEdges at hopt ⊢
  dsimp only at hopt ⊢
  by_cases h : groupMean y e false ≤ groupMean y e true
  · rw [if_pos h] at hopt ⊢
    exact ⟨hv'.1, h, hu.2, rfl, rfl, hopt⟩
  · rw [if_neg h] at hopt ⊢
    exact ⟨hu.1, (lt_of_not_ge h).le, hv'.2, rfl, rfl, hopt⟩
