import OMAStatements.S_mo_90314_c2

open Set MeasureTheory OMA.S_mo_90314_c2
namespace OMA.S_mo_90314_c2

variable {a b c n : ℕ} (e : Fin n ≃ Box a b c) (h : PP a b c)

private theorem memC (g : PP a b c) (k : ℕ) :
    g ∈ completions e h k ↔ ∀ j : Fin n, j.val < k → (e j ∈ g.val ↔ e j ∈ h.val) := by
  simp [completions]

private theorem posC (k : ℕ) : 0 < ((completions e h k).card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨h, (memC e h h k).mpr fun _ _ => Iff.rfl⟩

private theorem sameCut {g : PP a b c} (i : Fin n)
    (H : ∀ j : Fin n, j.val < i.val → (e j ∈ g.val ↔ e j ∈ h.val)) :
    cut e g i = cut e h i := by
  have eq : completions e g i.val = completions e h i.val := by
    ext u
    rw [memC, memC]
    exact ⟨fun f j hj => (f j hj).trans (H j hj),
      fun f j hj => (f j hj).trans (H j hj).symm⟩
  unfold cut occupied
  rw [eq]

private theorem bounds (i : Fin n) : 0 ≤ cut e h i ∧ cut e h i ≤ 1 := by
  classical
  unfold cut
  refine ⟨by positivity, (div_le_one (posC e h _)).mpr ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private theorem side_mem (i : Fin n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x ∈ side e h i ↔ (e i ∈ h.val ↔ x < cut e h i ∨ cut e h i = 1) := by
  classical
  have hn : e i ∉ h.val → cut e h i ≠ 1 := by
    intro hi
    apply ne_of_lt
    apply (div_lt_one (posC e h _)).mpr
    have sub : occupied e h i ⊂ completions e h i.val := by
      refine ⟨Finset.filter_subset _ _, fun H => hi ?_⟩
      exact (Finset.mem_filter.mp (H ((memC e h h _).mpr fun _ _ => Iff.rfl))).2
    exact_mod_cast Finset.card_lt_card sub
  by_cases hi : e i ∈ h.val
  · by_cases hc : cut e h i = 1 <;> simp [side, hi, hc, hx.1, hx.2]
  · simp [side, hi, hn hi, hx.2]

private theorem cover (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (hk : k ≤ n) : ∃ g : PP a b c, ∀ j : Fin n, j.val < k → x j ∈ side e g j := by
  classical
  induction k with
  | zero => exact ⟨⟨∅, by intro u v _ hv; exact hv⟩, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih (by omega)
    let i : Fin n := ⟨k, hk⟩
    have pick : ∃ g ∈ completions e u i.val,
        (e i ∈ g.val ↔ x i < cut e u i ∨ cut e u i = 1) := by
      by_cases H : x i < cut e u i ∨ cut e u i = 1
      · have p : 0 < cut e u i := by
          rcases H with t|t
          · exact lt_of_le_of_lt (hx i).1 t
          · rw [t]
            norm_num
        have ne : (occupied e u i).card ≠ 0 := by
          intro hz
          simp [cut, hz] at p
        obtain ⟨g,hg⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
        obtain ⟨hg,hm⟩ := Finset.mem_filter.mp hg
        exact ⟨g, hg, iff_of_true hm H⟩
      · have ex : ∃ g ∈ completions e u i.val, e i ∉ g.val := by
          by_contra! hall
          have he : occupied e u i = completions e u i.val := Finset.filter_true_of_mem hall
          exact H (.inr (by unfold cut; rw [he, div_self (posC e u _).ne']))
        obtain ⟨g,hg,hm⟩ := ex
        exact ⟨g,hg,iff_of_false hm H⟩
    obtain ⟨g,hg,hm⟩ := pick
    have agree := (memC e u g _).mp hg
    refine ⟨g, fun j hj => ?_⟩
    rw [side_mem e g j (hx j)]
    by_cases he : j = i
    · subst j
      rw [sameCut e u i agree]
      exact hm
    · have lt : j.val < i.val := by
        have hn : j.val ≠ i.val := fun eq => he (Fin.ext eq)
        change j.val ≠ k at hn
        change j.val < k
        omega
      rw [agree j lt, sameCut e u j (fun l hl => agree l (lt_trans hl lt))]
      exact (side_mem e u j (hx j)).mp (hu j lt)

private theorem in_cube {x : Fin n → ℝ} (hx : x ∈ cell e h) (i : Fin n) :
    x i ∈ Icc (0 : ℝ) 1 := by
  have H : x i ∈ side e h i := hx i (mem_univ _)
  obtain ⟨lo,hi⟩ := bounds e h i
  unfold side at H
  split_ifs at H
  · exact H
  · exact ⟨H.1, H.2.le.trans hi⟩
  · exact ⟨lo.trans H.1, H.2⟩

private theorem unique {g : PP a b c} {x : Fin n → ℝ}
    (hx : x ∈ cell e h) (hy : x ∈ cell e g) : h = g := by
  have A : ∀ i : Fin n, e i ∈ g.val ↔ e i ∈ h.val := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have xx := in_cube e h hx i
      rw [(side_mem e g i xx).mp (hy i (mem_univ _)),
          (side_mem e h i xx).mp (hx i (mem_univ _)), sameCut e h i (fun j hj => ih j hj)]
  apply Subtype.ext
  ext v
  obtain ⟨i,rfl⟩ := e.surjective v
  exact (A i).symm

open Classical in
private theorem nextC (i : Fin n) :
    completions e h (i.val + 1) =
    (completions e h i.val).filter (fun g => decide (e i ∈ g.val) = decide (e i ∈ h.val)) := by
  classical
  ext g
  rw [Finset.mem_filter, memC, memC]
  simp only [decide_eq_decide]
  constructor
  · exact fun f => ⟨fun j hj => f j (by omega), f i (by omega)⟩
  · rintro ⟨f,t⟩ j hj
    by_cases he : j.val = i.val
    · rw [Fin.ext he]; exact t
    · exact f j (by omega)

private theorem length_side (i : Fin n) :
    volume (side e h i) = ENNReal.ofReal
      (((completions e h (i.val+1)).card : ℝ) / (completions e h i.val).card) := by
  classical
  rw [nextC]
  by_cases hi : e i ∈ h.val
  · simp only [hi, decide_true, decide_eq_true_eq, side, if_true]
    change volume (if cut e h i = 1 then Icc 0 1 else Ico 0 (cut e h i)) =
      ENNReal.ofReal (cut e h i)
    split <;> simp_all [Real.volume_Icc, Real.volume_Ico]
  · simp only [hi, decide_false, decide_eq_false_iff_not, side, if_false, Real.volume_Icc]
    congr 1
    have cnt : ((occupied e h i).card : ℝ) +
        ((completions e h i.val).filter (fun g => e i ∉ g.val)).card =
        (completions e h i.val).card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not
        (s := completions e h i.val) (fun g => e i ∈ g.val)
    unfold cut
    have hp := posC e h i.val
    field_simp
    linarith

open Classical in
private theorem vol (e : Fin n ≃ Box a b c) (h : PP a b c) :
    volume (cell e h) = ENNReal.ofReal (1 / (Fintype.card (PP a b c) : ℝ)) := by
  classical
  let f (k : ℕ) : ℝ := (completions e h k).card
  have tel (k : ℕ) : ∏ i ∈ Finset.range k, (f (i+1) / f i) = f k / f 0 := by
    induction k with
    | zero => simp [div_self (show f 0 ≠ 0 from (posC e h 0).ne')]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      have hk : f k ≠ 0 := (posC e h k).ne'
      field_simp
  have last : completions e h n = {h} := by
    ext g
    rw [memC, Finset.mem_singleton]
    constructor
    · intro H
      apply Subtype.ext
      ext v
      obtain ⟨i,rfl⟩ := e.surjective v
      exact H i i.isLt
    · rintro rfl j _
      rfl
  have first : completions e h 0 = Finset.univ := by simp [completions]
  rw [cell, volume_pi, Measure.pi_pi]
  simp_rw [length_side]
  change (∏ i : Fin n, ENNReal.ofReal (f (i.val+1) / f i.val)) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => div_nonneg (posC e h _).le (posC e h _).le),
    Fin.prod_univ_eq_prod_range (fun i => f (i+1) / f i), tel]
  simp [f, last, first]

open Classical in
private theorem split_count (i : Fin n) :
    offset e h (i.val+1) = offset e h i.val +
      (if e i ∈ h.val then 0 else (occupied e h i).card) ∧
    (completions e h (i.val+1)).card =
      (if e i ∈ h.val then (occupied e h i).card
        else (completions e h i.val).card - (occupied e h i).card) := by
  classical
  constructor
  · rw [offset, dif_pos i.isLt]
  · rw [nextC]
    by_cases hi : e i ∈ h.val
    · simp [hi, occupied]
    · simp only [hi, decide_false, decide_eq_false_iff_not, if_false]
      unfold occupied
      have H := Finset.card_filter_add_card_filter_not
        (s := completions e h i.val) (fun g => e i ∈ g.val)
      omega

private theorem inside (k : ℕ) (hk : k ≤ n) :
    offset e h k ≤ offset e h n ∧
    offset e h n < offset e h k + (completions e h k).card := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    have hp : 0 < (completions e h n).card := by exact_mod_cast posC e h n
    omega
  | of_succ k hk ih =>
    let i : Fin n := ⟨k,hk⟩
    change offset e h i.val ≤ _ ∧ _ < offset e h i.val + (completions e h i.val).card
    change offset e h (i.val+1) ≤ _ ∧ _ < offset e h (i.val+1) +
      (completions e h (i.val+1)).card at ih
    obtain ⟨H,K⟩ := split_count e h i
    rw [H,K] at ih
    have le : (occupied e h i).card ≤ (completions e h i.val).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    split_ifs at ih <;> omega

private theorem rank_inj (g : PP a b c) (eq : offset e h n = offset e g n) : h = g := by
  classical
  have A (k : ℕ) (hk : k ≤ n) : offset e h k = offset e g k ∧
      ∀ j : Fin n, j.val < k → (e j ∈ g.val ↔ e j ∈ h.val) := by
    induction k with
    | zero => exact ⟨by simp [offset], fun j hj => by omega⟩
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      obtain ⟨off,agr⟩ := ih (by omega)
      have ce : completions e g i.val = completions e h i.val := by
        ext u
        rw [memC, memC]
        exact ⟨fun f j hj => (f j hj).trans (agr j hj),
          fun f j hj => (f j hj).trans (agr j hj).symm⟩
      have oc : occupied e g i = occupied e h i := by unfold occupied; rw [ce]
      have H := inside e h (i.val+1) hk
      have G := inside e g (i.val+1) hk
      obtain ⟨ha,hb⟩ := split_count e h i
      obtain ⟨ga,gb⟩ := split_count e g i
      change offset e h i.val = offset e g i.val at off
      rw [ha,hb,off,eq] at H
      rw [ga,gb,oc,ce] at G
      have bit : e i ∈ g.val ↔ e i ∈ h.val := by
        by_cases p : e i ∈ g.val <;> by_cases q : e i ∈ h.val <;>
          simp [p,q] at H G ⊢ <;> omega
      constructor
      · change offset e h (i.val+1) = offset e g (i.val+1)
        simp only [ha,ga,oc,off,bit]
      · intro j hj
        by_cases hj' : j.val < k
        · exact agr j hj'
        · have : j = i := Fin.ext (show j.val = k by omega)
          rw [this]
          exact bit
  apply Subtype.ext
  ext v
  obtain ⟨j,rfl⟩ := e.surjective v
  exact ((A n le_rfl).2 j j.isLt).symm

open Classical in
private theorem ranks (e : Fin n ≃ Box a b c) :
    ∃ r : PP a b c ≃ Fin (Fintype.card (PP a b c)), ∀ h, (r h).val = offset e h n := by
  classical
  have bound (u : PP a b c) : offset e u n < Fintype.card (PP a b c) := by
    have H := (inside e u 0 (Nat.zero_le n)).2
    have first : completions e u 0 = Finset.univ := by simp [completions]
    simpa [first,offset] using H
  let r (u : PP a b c) : Fin (Fintype.card (PP a b c)) := ⟨_,bound u⟩
  have inj : Function.Injective r := fun u v he => rank_inj e u v (congrArg Fin.val he)
  exact ⟨Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr
    ⟨inj, by simp⟩), fun _ => rfl⟩

private theorem ch_mem {N : ℕ} (j : Fin N) (x : ℝ) :
    x ∈ chamber N j ↔ x ∈ Icc (0 : ℝ) 1 ∧
      (j.val : ℝ) ≤ x * N ∧ (x * N < (j.val : ℝ) + 1 ∨ j.val + 1 = N) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have ub : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have nn : (0 : ℝ) ≤ j.val / (N : ℝ) := by positivity
  unfold chamber
  split
  next he =>
    simp only [mem_Icc, div_le_iff₀ hp, he, or_true, and_true]
    exact ⟨fun H => ⟨⟨nn.trans ((div_le_iff₀ hp).mpr H.1),H.2⟩, H.1⟩,
      fun H => ⟨H.2,H.1.2⟩⟩
  next he =>
    simp only [mem_Ico, mem_Icc, div_le_iff₀ hp, lt_div_iff₀ hp, he, or_false]
    refine ⟨fun H => ⟨⟨nn.trans ((div_le_iff₀ hp).mpr H.1),?_⟩, H⟩, fun H => H.2⟩
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact H.2.le.trans ub) hp

private theorem ch_disj {N : ℕ} {i j : Fin N} (lt : i < j) :
    Disjoint (chamber N i) (chamber N j) := by
  refine Set.disjoint_left.mpr fun x hi hj => ?_
  have lo := ((ch_mem j x).mp hj).2.1
  have le : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from lt)
  rcases ((ch_mem i x).mp hi).2.2 with hlt|he
  · exact hlt.not_ge (le.trans lo)
  · omega

private theorem ch_exists {N : ℕ} (hn : 0 < N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin N, x ∈ chamber N j := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  rcases hx.2.eq_or_lt with h|h
  · subst x
    let j : Fin N := ⟨N-1, by omega⟩
    refine ⟨j, (ch_mem j 1).mpr ⟨hx, ?_, Or.inr (by dsimp [j]; omega)⟩⟩
    rw [one_mul]
    exact_mod_cast j.isLt.le
  · have nn := mul_nonneg hx.1 hp.le
    have lt : x * N < (N : ℝ) := by simpa using mul_lt_mul_of_pos_right h hp
    have hlt : ⌊x * N⌋₊ < N := (Nat.floor_lt nn).mpr lt
    let j : Fin N := ⟨_,hlt⟩
    exact ⟨j, (ch_mem j x).mpr ⟨hx, Nat.floor_le nn, Or.inl (Nat.lt_floor_add_one _)⟩⟩

private theorem ch_vol {N : ℕ} (j : Fin N) :
    volume (chamber N j) = ENNReal.ofReal (1 / (N : ℝ)) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  unfold chamber
  split
  next he =>
    rw [Real.volume_Icc]
    congr 1
    have h : (j.val : ℝ) + 1 = N := by exact_mod_cast he
    field_simp
    linarith
  next =>
    rw [Real.volume_Ico]
    congr 1
    ring

end OMA.S_mo_90314_c2

theorem OMA.solution : type_of% @OMA.S_mo_90314_c2.main := by
  classical
  intro a b c n e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · intro H
      obtain ⟨h,hx⟩ := mem_iUnion.mp H
      exact fun i _ => in_cube e h hx i
    · intro H
      obtain ⟨g,hg⟩ := cover e x (fun i => H i (mem_univ _)) n le_rfl
      exact mem_iUnion.mpr ⟨g, fun i _ => hg i i.isLt⟩
  · intro h g ne
    exact Set.disjoint_left.mpr fun _ hx hy => ne (OMA.S_mo_90314_c2.unique e h hx hy)
  · intro x hx h
    exact ⟨fun H i => (side_mem e h i (hx i (mem_univ _))).mp (H i (mem_univ _)),
      fun H i _ => (side_mem e h i (hx i (mem_univ _))).mpr (H i)⟩
  · intro h
    refine ⟨MeasurableSet.pi (Set.to_countable _) ?_, vol e h⟩
    intro i _
    unfold side
    split_ifs <;> first | exact measurableSet_Icc | exact measurableSet_Ico
  · obtain ⟨r,hr⟩ := ranks e
    refine ⟨r,hr,?_,?_,?_⟩
    · ext x
      constructor
      · intro hx
        obtain ⟨h,H⟩ := mem_iUnion.mp hx
        exact ((ch_mem (r h) x).mp H).1
      · intro hx
        have pos : 0 < Fintype.card (PP a b c) :=
          Fintype.card_pos_iff.mpr ⟨⟨∅, by intro u v _ hv; exact hv⟩⟩
        obtain ⟨j,hj⟩ := ch_exists pos hx
        obtain ⟨h,rfl⟩ := r.surjective j
        exact mem_iUnion.mpr ⟨h,hj⟩
    · intro h g ne
      rcases lt_or_gt_of_ne (r.injective.ne ne) with lt|lt
      · exact ch_disj lt
      · exact (ch_disj lt).symm
    · exact fun h => ch_vol (r h)
