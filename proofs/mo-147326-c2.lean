import OMAStatements.S_mo_147326_c2

open OMA.S_mo_147326_c2

private theorem one_iff {α : Type} (A : Finset α) (P : α → Prop)
    (h : ∀ x, x ∈ A ↔ P x) : A.card = 1 ↔ ∃! x, P x := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    simp only [ha, Finset.mem_singleton] at h
    exact ⟨a, (h a).mp rfl, fun x hx => (h x).mpr hx⟩
  · rintro ⟨a, ha, hu⟩
    refine ⟨a, ?_⟩
    ext x
    rw [h, Finset.mem_singleton]
    exact ⟨hu x, fun e => e.symm ▸ ha⟩

private theorem covers_iff (S : Board) :
    (covers S).card = 1 ↔ ∃! M, tiling S M := by
  apply one_iff
  intro M
  rw [covers, Finset.mem_filter, Finset.mem_powerset, tiling]
  apply and_congr
  · simp only [Finset.subset_iff, edges, Finset.mem_filter, Finset.mem_product, and_assoc]
  · exact forall_congr' fun p => forall_congr' fun _ =>
      one_iff _ _ (fun _ => Finset.mem_filter)

/- 共边连通保证每个坐标投影都没有缺口。 -/
private theorem coord_bound {S : Board} (hc : connected S) (f : Cell → ℤ)
    (hf : ∀ p q, adjacent p q → f q ≤ f p + 1)
    {b : ℤ} (hb : ∃ r ∈ S, f r = b) {p : Cell} (hp : p ∈ S) :
    f p - b < (S.card : ℤ) := by
  obtain ⟨r, hr, he⟩ := hb
  have sub : Finset.Icc b (f p) ⊆ S.image f := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    rcases h1.eq_or_lt with h | h
    · exact Finset.mem_image.mpr ⟨r, hr, he.trans h⟩
    let T := S.filter fun z => f z < k
    have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, he.symm ▸ h⟩
    have hpT : p ∉ T := fun h' => (not_lt.mpr h2) (Finset.mem_filter.mp h').2
    obtain ⟨x, hx, y, hy, hyT, hxy⟩ := hc T
      (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
      (Finset.nonempty_iff_ne_empty.mp ⟨r, hrT⟩) (fun e => hpT (e.symm ▸ hp))
    have hxk := (Finset.mem_filter.mp hx).2
    have hyk : ¬ f y < k := fun h' => hyT (Finset.mem_filter.mpr ⟨hy, h'⟩)
    have := hf x y hxy
    exact Finset.mem_image.mpr ⟨y, hy, by omega⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Int.card_Icc] at h
  omega

private theorem in_window {n : ℕ} {S : Board} {b : Cell}
    (hsize : S.card = 2*n) (hc : connected S) (hb : corner S b) :
    S ⊆ window n b := by
  intro p hp
  have hx := coord_bound hc Prod.fst (by
    rintro a d ((h|h)|(h|h)) <;> rw [h] <;> dsimp <;> omega) hb.2.1 hp
  have hy := coord_bound hc Prod.snd (by
    rintro a d ((h|h)|(h|h)) <;> rw [h] <;> dsimp <;> omega) hb.2.2 hp
  obtain ⟨hl, hd⟩ := hb.1 p hp
  exact Finset.mem_product.mpr
    ⟨Finset.mem_image.mpr ⟨(p.1-b.1).toNat, Finset.mem_range.mpr (by omega), by omega⟩,
     Finset.mem_image.mpr ⟨(p.2-b.2).toNat, Finset.mem_range.mpr (by omega), by omega⟩⟩

/- 从边的中点沿线段走足够短的正距离，两个坐标的改变量均小于半格。 -/
private theorem small_step (x y u v : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      |(1-t)*x + t*u - x| < 1/2 ∧ |(1-t)*y + t*v - y| < 1/2 := by
  have cont (a b : ℝ) : ContinuousAt (fun t : ℝ => (1-t)*a + t*b) 0 := by fun_prop
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.mp (cont x u) (1/2) (by norm_num)
  obtain ⟨e, he, he'⟩ := Metric.continuousAt_iff.mp (cont y v) (1/2) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := exists_between (show 0 < min 1 (min d e) by positivity)
  obtain ⟨ht1, htd, hte⟩ := (lt_min_iff.mp ht').imp_right lt_min_iff.mp
  refine ⟨t, ht, ht1.le, ?_, ?_⟩
  · simpa [Real.dist_eq] using hd' (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htd)
  · simpa [Real.dist_eq] using he' (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using hte)

private theorem inner_cell {k i : ℤ} {x : ℝ} (h : span k x)
    (hl : (i : ℝ) < x) (hr : x < (i : ℝ) + 1) : k = i := by
  have h1 : (k : ℝ) < ((i+1 : ℤ) : ℝ) := by push_cast; linarith [h.1]
  have h2 : (i : ℝ) < ((k+1 : ℤ) : ℝ) := by push_cast; linarith [h.2]
  have a : k < i+1 := by exact_mod_cast h1
  have b : i < k+1 := by exact_mod_cast h2
  omega

private theorem force_neighbors (P : ℤ → ℤ → Prop) (i j : ℤ) (u v : ℝ)
    (h : ∀ x, span i x → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ k l, P k l ∧ span k ((1-t)*x + t*u) ∧ span l ((1-t)*((j : ℝ)+1/2) + t*v)) :
    (⌊u⌋ < i → P (i-1) j) ∧ (i+1 < ⌊u⌋ → P (i+1) j) := by
  have go (x : ℝ) (hx : span i x) (r : ℤ)
      (d : (x = (i : ℝ) ∧ u < x ∧ r = i-1) ∨
        (x = (i : ℝ)+1 ∧ x < u ∧ r = i+1)) : P r j := by
    obtain ⟨t, ht, ht1, ht2, ht3⟩ := small_step x ((j : ℝ)+1/2) u v
    obtain ⟨k, l, hkl, hk, hl⟩ := h x hx t ht.le ht1
    rw [abs_lt] at ht2 ht3
    have el : l = j := inner_cell hl (by linarith) (by linarith)
    have ek : k = r := by
      rcases d with ⟨ex, hu, rfl⟩ | ⟨ex, hu, rfl⟩
      · have hh := mul_lt_mul_of_pos_left hu ht
        apply inner_cell hk <;> push_cast <;> linarith
      · have hh := mul_lt_mul_of_pos_left hu ht
        apply inner_cell hk <;> push_cast <;> linarith
    rwa [ek, el] at hkl
  constructor
  · intro hu
    exact go i (by unfold span; constructor <;> linarith) _
      (.inl ⟨rfl, Int.floor_lt.mp hu, rfl⟩)
  · intro hu
    have hh : ((i+1 : ℤ) : ℝ) < (⌊u⌋ : ℝ) := by exact_mod_cast hu
    push_cast at hh
    exact go ((i : ℝ)+1) (by unfold span; constructor <;> linarith) _
      (.inr ⟨rfl, hh.trans_le (Int.floor_le u), rfl⟩)

private theorem floor_vertex {x : ℝ} {i : ℤ} (h : span i x) :
    ⌊x⌋ ∈ ({i, i+1} : Finset ℤ) := by
  have a := Int.le_floor.mpr h.1
  have b : ⌊x⌋ < i+2 := Int.floor_lt.mpr (by push_cast; linarith [h.2])
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem necessary {S : Board} (h : star S) : vertexTest S := by
  obtain ⟨u, v, ⟨p, hp, hpu, hpv⟩, vis⟩ := h
  refine ⟨p, hp, ⌊u⌋, floor_vertex hpu, ⌊v⌋, floor_vertex hpv, ?_⟩
  rintro ⟨i,j⟩ hij
  have mid (m : ℤ) : span m ((m : ℝ)+1/2) := by unfold span; constructor <;> linarith
  have hor := force_neighbors (fun k l => (k,l) ∈ S) i j u v (by
    intro x hx t ht ht1
    obtain ⟨⟨k,l⟩, hkl, hk, hl⟩ :=
      vis x _ ⟨(i,j), hij, hx, mid j⟩ t ht ht1
    exact ⟨k,l,hkl,hk,hl⟩)
  have ver := force_neighbors (fun k l => (l,k) ∈ S) j i v u (by
    intro y hy t ht ht1
    obtain ⟨⟨k,l⟩, hkl, hk, hl⟩ :=
      vis _ y ⟨(i,j), hij, mid i, hy⟩ t ht ht1
    exact ⟨l,k,hkl,hl,hk⟩)
  exact ⟨hor.1, hor.2, ver⟩

/- 一维引理。在当前格与中心之间逐格移动，直到覆盖所求坐标。 -/
private theorem walk (P : ℤ → Prop) (c : ℤ)
    (move : ∀ i, P i → (c < i → P (i-1)) ∧ (i+1 < c → P (i+1)))
    (z : ℝ) (i : ℤ) (hi : P i)
    (hl : (i : ℝ) ≤ z ∨ (c : ℝ) ≤ z)
    (hr : z ≤ (i : ℝ)+1 ∨ z ≤ (c : ℝ)) :
    ∃ k, P k ∧ span k z := by
  by_cases left : z < (i : ℝ)
  · have hc := hl.resolve_left (not_le.mpr left)
    have lt : c < i := by exact_mod_cast hc.trans_lt left
    exact walk P c move z (i-1) ((move i hi).1 lt) (.inr hc)
      (.inl (by push_cast; linarith))
  by_cases right : (i : ℝ)+1 < z
  · have hc := hr.resolve_left (not_le.mpr right)
    have lt : i+1 < c := by exact_mod_cast right.trans_le hc
    exact walk P c move z (i+1) ((move i hi).2 lt)
      (.inl (by push_cast; linarith)) (.inr hc)
  exact ⟨i, hi, le_of_not_gt left, le_of_not_gt right⟩
termination_by (i-c).natAbs
decreasing_by all_goals omega

private theorem interpolate (P : ℤ → Prop) (c : ℤ)
    (move : ∀ i, P i → (c < i → P (i-1)) ∧ (i+1 < c → P (i+1)))
    (i : ℤ) (hi : P i) (x : ℝ) (hx : span i x) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k, P k ∧ span k ((1-t)*x + t*(c : ℝ)) := by
  apply walk P c move _ i hi
  · rcases le_total x (c : ℝ) with h|h
    · left
      linarith [hx.1, mul_le_mul_of_nonneg_left h ht]
    · right
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht1)]
  · rcases le_total x (c : ℝ) with h|h
    · right
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht1)]
    · left
      linarith [hx.2, mul_le_mul_of_nonneg_left h ht]

private theorem vertex_span {i a : ℤ} (h : a ∈ ({i, i+1} : Finset ℤ)) :
    span i (a : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl <;> unfold span <;> push_cast <;> constructor <;> linarith

private theorem sufficient {S : Board} (h : vertexTest S) : star S := by
  obtain ⟨p, hp, a, ha, b, hb, move⟩ := h
  refine ⟨a, b, ⟨p, hp, vertex_span ha, vertex_span hb⟩, ?_⟩
  rintro x y ⟨⟨i,j⟩, hij, hx, hy⟩ t ht ht1
  obtain ⟨k, hkj, hk⟩ := interpolate (fun r => (r,j) ∈ S) a
    (fun r hr => ⟨(move (r,j) hr).1, (move (r,j) hr).2.1⟩) i hij x hx t ht ht1
  obtain ⟨l, hkl, hl⟩ := interpolate (fun r => (k,r) ∈ S) b
    (fun r hr => (move (k,r) hr).2.2) j hkj y hy t ht ht1
  exact ⟨(k,l), hkl, hk, hl⟩

private theorem exact_list (n : ℕ) (S : Board) (b : Cell) :
    S ∈ enumerate n b ↔ corner S b ∧ target n S := by
  have test : vertexTest S ↔ star S := ⟨sufficient, necessary⟩
  simp only [enumerate, Finset.mem_filter, Finset.mem_powersetCard, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, test, covers_iff, target]
  constructor
  · rintro ⟨⟨⟨⟨_, hs⟩, hb⟩, hc⟩, hv, ht⟩
    exact ⟨hb, hs, hc, hv, ht⟩
  · rintro ⟨hb, hs, hc, hv, ht⟩
    exact ⟨⟨⟨⟨in_window hs hc hb, hs⟩, hb⟩, hc⟩, hv, ht⟩

private theorem corner_le {S : Board} {a b : Cell} (ha : corner S a) (hb : corner S b) :
    a ≤ b := by
  obtain ⟨p,hp,hx⟩ := hb.2.1
  obtain ⟨q,hq,hy⟩ := hb.2.2
  exact ⟨(ha.1 p hp).1.trans_eq hx, (ha.1 q hq).2.trans_eq hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_147326_c2.main := by
  intro n S
  refine ⟨exact_list n S, ?_⟩
  constructor
  · intro h
    obtain ⟨_, _, ⟨p, hp, _, _⟩, _⟩ := h.2.2.1
    obtain ⟨r, hr, hx⟩ := S.exists_min_image Prod.fst ⟨p,hp⟩
    obtain ⟨s, hs, hy⟩ := S.exists_min_image Prod.snd ⟨p,hp⟩
    have hb : corner S (r.1, s.2) :=
      ⟨fun q hq => ⟨hx q hq, hy q hq⟩, ⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩⟩
    refine ⟨(r.1, s.2), (exact_list n S _).mpr ⟨hb, h⟩, ?_⟩
    intro a ha
    have ha' := ((exact_list n S a).mp ha).1
    exact le_antisymm (corner_le ha' hb) (corner_le hb ha')
  · rintro ⟨b, hb, _⟩
    exact ((exact_list n S b).mp hb).2

