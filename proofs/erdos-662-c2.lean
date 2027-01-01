import OMAStatements.S_erdos_662_c2

open OMA.S_erdos_662_c2 Finset

namespace Grid662

private def shell : Finset (ℤ × ℤ) :=
  {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1)}

private theorem bound : f (3/2) ≤ 6 := by
  unfold f
  have hc : shell.card = 6 := by decide
  rw [← hc, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
  rintro ⟨a,b⟩ ⟨hne,h⟩
  change ((a^2 + a*b + b^2 : ℤ) : ℝ) ≤ (3/2 : ℝ)^2 at h
  have h3 : a^2 + a*b + b^2 < 3 := by
    have hh : ((a^2 + a*b + b^2 : ℤ) : ℝ) < (3 : ℝ) := by linarith
    exact_mod_cast hh
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! he
    · have : a ≤ -2 := by omega
      nlinarith [sq_nonneg (a+2*b)]
    · have : 2 ≤ a := by omega
      nlinarith [sq_nonneg (a+2*b)]
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! he
    · have : b ≤ -2 := by omega
      nlinarith [sq_nonneg (2*a+b)]
    · have : 2 ≤ b := by omega
      nlinarith [sq_nonneg (2*a+b)]
  change (a,b) ≠ ((0,0) : ℤ × ℤ) at hne
  obtain ⟨al,au⟩ := ha
  obtain ⟨bl,bu⟩ := hb
  interval_cases a <;> interval_cases b <;>
    first | exact (hne rfl).elim | decide | norm_num at h3

private def pt : (ℤ × ℤ) ↪ (ℝ × ℝ) where
  toFun p := (p.1,p.2)
  inj' := by
    intro p q h
    simp only [Prod.mk.injEq, Int.cast_inj] at h
    exact Prod.ext h.1 h.2

private theorem sep (a b : ℤ × ℤ) (h : pt a ≠ pt b) :
    1 ≤ sqDist (pt a) (pt b) := by
  have hi : 1 ≤ (a.1-b.1)^2 + (a.2-b.2)^2 := by
    have hn : a.1-b.1 ≠ 0 ∨ a.2-b.2 ≠ 0 := by
      by_contra! H
      exact h (congrArg pt (Prod.ext (sub_eq_zero.mp H.1) (sub_eq_zero.mp H.2)))
    rcases hn with h1 | h2
    · have := sq_pos_of_ne_zero h1
      have := sq_nonneg (a.2-b.2)
      omega
    · have := sq_pos_of_ne_zero h2
      have := sq_nonneg (a.1-b.1)
      omega
  change 1 ≤ ((a.1 : ℝ)-b.1)^2 + ((a.2 : ℝ)-b.2)^2
  exact_mod_cast hi

private def steps : Finset (ℤ × ℤ) :=
  {(1,0), (-1,0), (0,1), (0,-1), (1,-1), (-1,1), (1,1), (-1,-1)}

private def edge : ((ℤ × ℤ) × (ℤ × ℤ)) ↪ ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun z := (pt z.1, pt (z.1 + z.2))
  inj' := by
    rintro ⟨p,d⟩ ⟨q,e⟩ h
    change (pt p, pt (p+d)) = (pt q, pt (q+e)) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain rfl := pt.injective h₁
    exact Prod.ext rfl (add_left_cancel (pt.injective h₂))


private theorem stepFacts (d : ℤ × ℤ) (hd : d ∈ steps) :
    d ≠ 0 ∧ -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧
    (d.1 : ℝ)^2 + (d.2 : ℝ)^2 ≤ (3/2 : ℝ)^2 := by
  simp only [steps, mem_insert, mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Prod.ext_iff]

end Grid662

open Grid662

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_662_c2.main) := by
  intro h
  obtain ⟨N,hN⟩ := h (3/2) (by norm_num)
  let m := N + 20
  let I := Icc (1 : ℤ) (m : ℤ)
  let J := Icc (0 : ℤ) ((m : ℤ)+1)
  let X := (J ×ˢ J).map pt
  have ci : I.card = m := by rw [Int.card_Icc]; omega
  have cj : J.card = m + 2 := by rw [Int.card_Icc]; omega
  have cx : X.card = (m+2)*(m+2) := by
    simp only [X, card_map, card_product, cj]
  have large : N ≤ X.card := by
    rw [cx]
    exact le_trans (show N ≤ m+2 by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have upper := hN X large (by
    intro p hp q hq
    obtain ⟨a,_,rfl⟩ := mem_map.mp hp
    obtain ⟨b,_,rfl⟩ := mem_map.mp hq
    exact sep a b)
  have sub : ((I ×ˢ I) ×ˢ steps).map edge ⊆
      (X ×ˢ X).filter (fun e => e.1 ≠ e.2 ∧ sqDist e.1 e.2 ≤ (3/2 : ℝ)^2) := by
    intro e he
    obtain ⟨⟨p,d⟩,hz,rfl⟩ := mem_map.mp he
    obtain ⟨hp,hd⟩ := mem_product.mp hz
    obtain ⟨hne,hl,hu,hl',hu',hs⟩ := stepFacts d hd
    change p ∈ I ×ˢ I at hp
    simp only [mem_product, I, mem_Icc] at hp
    apply mem_filter.mpr
    change (pt p, pt (p+d)) ∈ X ×ˢ X ∧ pt p ≠ pt (p+d) ∧
      sqDist (pt p) (pt (p+d)) ≤ (3/2 : ℝ)^2
    refine ⟨mem_product.mpr ⟨mem_map.mpr ⟨p, ?_, rfl⟩,
      mem_map.mpr ⟨p+d, ?_, rfl⟩⟩, ?_, ?_⟩
    · simp only [mem_product, J, mem_Icc]
      omega
    · simp only [mem_product, J, mem_Icc, Prod.fst_add, Prod.snd_add]
      omega
    · intro heq
      exact hne (add_left_cancel ((pt.injective heq).symm.trans (add_zero p).symm))
    · change ((p.1 : ℝ) - ↑(p.1+d.1))^2 + ((p.2 : ℝ) - ↑(p.2+d.2))^2 ≤ (3/2 : ℝ)^2
      push_cast
      linarith
  have bad := (card_le_card sub).trans (upper.trans (Nat.mul_le_mul_left _ bound))
  rw [card_map, card_product, card_product, ci, cx, show steps.card = 8 by decide] at bad
  have hm : 20 ≤ m := by omega
  nlinarith
