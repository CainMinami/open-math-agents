import OMAStatements.S_oeis_a299285_c2

/-
Adapted and reorganized from the-omega-institute/trureturing
https://github.com/the-omega-institute/trureturing/tree/687878cf845802aba2692eeb304cb960d1306431
D5/S3/StatisticalMechanics/TeaCoordinationSequence.lean
Apache License 2.0. OEIS A299285, Barker's formulas in Spezia's closed form.
-/
noncomputable section
namespace OMA.S_oeis_a299285_c2

open scoped BigOperators

private lemma potential_dist {V : Type} (G : SimpleGraph V) (f : V → ℕ)
    (hf : ∀ u v, G.Adj u v → f u ≤ f v + 1)
    {u v : V} (hr : G.Reachable u v) : f u ≤ f v + G.dist u v := by
  obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  clear hp hr
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    have := hf u w h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem symmetric_pair {T : Type*} [AddCommMonoid T] (f : ℤ → T) (K : ℕ) :
    (∑ j ∈ Finset.Icc (-(K : ℤ)) K, f j) =
      f 0 + ∑ k ∈ Finset.range K, (f (k + 1) + f (-(k : ℤ) - 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hs : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
        insert (-(K : ℤ) - 1) (insert ((K : ℤ) + 1) (Finset.Icc (-(K : ℤ)) K)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih]
    rw [Finset.sum_range_succ]
    ac_rfl

private theorem sum_Ico_id (a b : ℤ) (hab : a ≤ b) :
    ∑ x ∈ Finset.Ico a b, (x : ℂ) = ((a : ℂ)+b-1)*((b : ℂ)-a)/2 := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have hins : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]
    push_cast; ring

private def plusSlabs (k : ℤ) : ℤ :=
  if 0 ≤ k then (k + 3) / 4 else (-k + 2) / 4

private def minusSlabs (k : ℤ) : ℤ :=
  if 0 ≤ k then (k + 1) / 4 else (-k) / 4

def residual (i j p q : ℤ) : ℤ :=
  max 0 (max (i - p) (max (j - p) (max (i + j - p)
    (max (-q - i) (max (-q - j) (-q - i - j))))))

private def potential (v : ℤ × ℤ × ℤ) : ℕ :=
  v.2.2.natAbs + (residual v.1 v.2.1 (plusSlabs v.2.2) (minusSlabs v.2.2)).toNat

lemma residual_le_iff (i j p q d : ℤ) :
    residual i j p q ≤ d ↔
      0 ≤ d ∧ i ≤ p + d ∧ j ≤ p + d ∧ i + j ≤ p + d ∧
        -q - d ≤ i ∧ -q - d ≤ j ∧ -q - d ≤ i + j := by
  dsimp only [residual]
  simp only [max_le_iff]
  omega

private lemma slabs_nonneg (k : ℤ) : 0 ≤ plusSlabs k ∧ 0 ≤ minusSlabs k := by
  dsimp only [plusSlabs, minusSlabs]
  split <;> omega

private lemma potential_step (u v : ℤ × ℤ × ℤ) (h : teaGraph.Adj u v) :
    potential u ≤ potential v + 1 := by
  rcases u with ⟨i, j, k⟩
  rcases v with ⟨a, b, l⟩
  have hu := (residual_le_iff i j (plusSlabs k) (minusSlabs k)
    (residual i j (plusSlabs k) (minusSlabs k))).mp le_rfl
  have hv := (residual_le_iff a b (plusSlabs l) (minusSlabs l)
    (residual a b (plusSlabs l) (minusSlabs l))).mp le_rfl
  change _ ∨ _ ∨ _ at h
  dsimp only at h
  rcases h with ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩
  · subst l
    have hr : residual i j (plusSlabs k) (minusSlabs k) ≤
        residual a b (plusSlabs k) (minusSlabs k) + 1 := by
      rw [residual_le_iff]
      rcases h with h | h | h | h | h | h <;> omega
    dsimp only [potential]
    omega
  · subst l
    have hr : residual i j (plusSlabs k) (minusSlabs k) ≤
        residual a b (plusSlabs (k + 1)) (minusSlabs (k + 1)) +
          (if 0 ≤ k then 2 else 0) := by
      rw [residual_le_iff]
      dsimp only [plusSlabs, minusSlabs] at hv ⊢
      by_cases hk : 0 ≤ k
      · simp only [if_pos hk, if_pos (show 0 ≤ k + 1 by omega)] at hv ⊢
        rcases h with h | ⟨hm, h | h⟩ | ⟨hm, h | h⟩ <;> omega
      · simp only [if_neg hk] at hv ⊢
        by_cases hk' : 0 ≤ k + 1
        · have he : k = -1 := by omega
          subst k
          norm_num at hv ⊢
          rcases h with h | ⟨hm, h⟩ | ⟨hm, h⟩ <;> omega
        · simp only [if_neg hk'] at hv ⊢
          rcases h with h | ⟨hm, h | h⟩ | ⟨hm, h | h⟩ <;> omega
    dsimp only [potential]
    split at hr <;> omega
  · subst k
    have hr : residual i j (plusSlabs (l + 1)) (minusSlabs (l + 1)) ≤
        residual a b (plusSlabs l) (minusSlabs l) + (if 0 ≤ l then 0 else 2) := by
      rw [residual_le_iff]
      dsimp only [plusSlabs, minusSlabs] at hv ⊢
      by_cases hl : 0 ≤ l
      · simp only [if_pos hl, if_pos (show 0 ≤ l + 1 by omega)] at hv ⊢
        rcases h with h | ⟨hm, h | h⟩ | ⟨hm, h | h⟩ <;> omega
      · simp only [if_neg hl] at hv ⊢
        by_cases hl' : 0 ≤ l + 1
        · have he : l = -1 := by omega
          subst l
          norm_num at hv ⊢
          rcases h with h | ⟨hm, h⟩ | ⟨hm, h⟩ <;> omega
        · simp only [if_neg hl'] at hv ⊢
          rcases h with h | ⟨hm, h | h⟩ | ⟨hm, h | h⟩ <;> omega
    dsimp only [potential]
    split at hr <;> omega

private lemma residual_descent (i j k p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < residual i j p q) :
    ∃ a b, teaGraph.Adj (a, b, k) (i, j, k) ∧
      residual a b p q + 1 = residual i j p q := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · by_cases hi' : 0 < i
      · refine ⟨i - 1, j, Or.inl ⟨rfl, Or.inl ⟨by omega, rfl⟩⟩, ?_⟩
        dsimp only [residual] at h ⊢; omega
      · refine ⟨i, j - 1, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only; omega⟩))⟩, ?_⟩
        dsimp only [residual] at h ⊢; omega
    · by_cases hi' : 0 < i
      · refine ⟨i - 1, j + 1,
          Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))⟩, ?_⟩
        dsimp only [residual] at h ⊢; omega
      · refine ⟨i, j + 1, Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, ?_⟩
        dsimp only [residual] at h ⊢; omega
  · by_cases hj : 0 < j
    · refine ⟨i + 1, j - 1,
        Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩))))⟩, ?_⟩
      dsimp only [residual] at h ⊢; omega
    · refine ⟨i + 1, j, Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
      dsimp only [residual] at h ⊢; omega

private lemma remove_plus (i j p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : residual i j (p + 1) q = 0) :
    ∃ a b, ((i = a ∧ j = b) ∨ (i = a + 1 ∧ j = b) ∨
      (i = a ∧ j = b + 1)) ∧ residual a b p q = 0 := by
  have hb := (residual_le_iff i j (p + 1) q 0).mp h.le
  by_cases h0 : residual i j p q = 0
  · exact ⟨i, j, Or.inl ⟨rfl, rfl⟩, h0⟩
  · by_cases hi : 0 < i
    · refine ⟨i - 1, j, Or.inr (Or.inl ⟨by omega, rfl⟩), ?_⟩
      dsimp only [residual] at h0 ⊢; omega
    · refine ⟨i, j - 1, Or.inr (Or.inr ⟨rfl, by omega⟩), ?_⟩
      dsimp only [residual] at h0 ⊢; omega

private lemma remove_minus (i j p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : residual i j p (q + 1) = 0) :
    ∃ a b, ((i = a ∧ j = b) ∨ (i = a - 1 ∧ j = b) ∨
      (i = a ∧ j = b - 1)) ∧ residual a b p q = 0 := by
  have hb := (residual_le_iff i j p (q + 1) 0).mp h.le
  by_cases h0 : residual i j p q = 0
  · exact ⟨i, j, Or.inl ⟨rfl, rfl⟩, h0⟩
  · by_cases hi : i < 0
    · refine ⟨i + 1, j, Or.inr (Or.inl ⟨by omega, rfl⟩), ?_⟩
      dsimp only [residual] at h0 ⊢; omega
    · refine ⟨i, j + 1, Or.inr (Or.inr ⟨rfl, by omega⟩), ?_⟩
      dsimp only [residual] at h0 ⊢; omega

private lemma inside_descent (i j k : ℤ) (hk : k ≠ 0)
    (h : residual i j (plusSlabs k) (minusSlabs k) = 0) :
    ∃ u, teaGraph.Adj u (i, j, k) ∧ potential u + 1 = potential (i, j, k) := by
  by_cases hk' : 0 < k
  · have hpq := slabs_nonneg (k - 1)
    by_cases h0 : (k - 1) % 4 = 0
    · have hp : plusSlabs k = plusSlabs (k - 1) + 1 := by
        dsimp only [plusSlabs]
        split <;> split <;> omega
      have hq : minusSlabs k = minusSlabs (k - 1) := by
        dsimp only [minusSlabs]
        split <;> split <;> omega
      have hr := h
      rw [hp, hq] at hr
      obtain ⟨a, b, hab, hr⟩ := remove_plus i j _ _ hpq.1 hpq.2 hr
      refine ⟨(a, b, k - 1), ?_, ?_⟩
      · refine Or.inr (Or.inl ⟨by dsimp only; omega, ?_⟩)
        rcases hab with hab | hab | hab
        · exact Or.inl hab
        · exact Or.inr (Or.inl ⟨h0, Or.inl hab⟩)
        · exact Or.inr (Or.inl ⟨h0, Or.inr hab⟩)
      · dsimp only [potential]
        rw [hr, h]
        omega
    · by_cases h2 : (k - 1) % 4 = 2
      · have hp : plusSlabs k = plusSlabs (k - 1) := by
          dsimp only [plusSlabs]
          split <;> split <;> omega
        have hq : minusSlabs k = minusSlabs (k - 1) + 1 := by
          dsimp only [minusSlabs]
          split <;> split <;> omega
        have hr := h
        rw [hp, hq] at hr
        obtain ⟨a, b, hab, hr⟩ := remove_minus i j _ _ hpq.1 hpq.2 hr
        refine ⟨(a, b, k - 1), ?_, ?_⟩
        · refine Or.inr (Or.inl ⟨by dsimp only; omega, ?_⟩)
          rcases hab with hab | hab | hab
          · exact Or.inl hab
          · exact Or.inr (Or.inr ⟨h2, Or.inl hab⟩)
          · exact Or.inr (Or.inr ⟨h2, Or.inr hab⟩)
        · dsimp only [potential]
          rw [hr, h]
          omega
      · have hp : plusSlabs k = plusSlabs (k - 1) := by
          dsimp only [plusSlabs]
          split <;> split <;> omega
        have hq : minusSlabs k = minusSlabs (k - 1) := by
          dsimp only [minusSlabs]
          split <;> split <;> omega
        refine ⟨(i, j, k - 1), ?_, ?_⟩
        · exact Or.inr (Or.inl ⟨by dsimp only; omega, Or.inl ⟨rfl, rfl⟩⟩)
        · dsimp only [potential]
          rw [← hp, ← hq, h]
          omega
  · have hpq := slabs_nonneg (k + 1)
    by_cases h0 : k % 4 = 0
    · have hp : plusSlabs k = plusSlabs (k + 1) := by
        dsimp only [plusSlabs]
        split <;> split <;> omega
      have hq : minusSlabs k = minusSlabs (k + 1) + 1 := by
        dsimp only [minusSlabs]
        split <;> split <;> omega
      have hr := h
      rw [hp, hq] at hr
      obtain ⟨a, b, hab, hr⟩ := remove_minus i j _ _ hpq.1 hpq.2 hr
      refine ⟨(a, b, k + 1), ?_, ?_⟩
      · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl ⟨ha.symm, hb.symm⟩
        · exact Or.inr (Or.inl ⟨h0, Or.inl ⟨by dsimp only; omega, hb.symm⟩⟩)
        · exact Or.inr (Or.inl ⟨h0, Or.inr ⟨ha.symm, by dsimp only; omega⟩⟩)
      · dsimp only [potential]
        rw [hr, h]
        omega
    · by_cases h2 : k % 4 = 2
      · have hp : plusSlabs k = plusSlabs (k + 1) + 1 := by
          dsimp only [plusSlabs]
          split <;> split <;> omega
        have hq : minusSlabs k = minusSlabs (k + 1) := by
          dsimp only [minusSlabs]
          split <;> split <;> omega
        have hr := h
        rw [hp, hq] at hr
        obtain ⟨a, b, hab, hr⟩ := remove_plus i j _ _ hpq.1 hpq.2 hr
        refine ⟨(a, b, k + 1), ?_, ?_⟩
        · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
          rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨ha.symm, hb.symm⟩
          · exact Or.inr (Or.inr ⟨h2, Or.inl ⟨by dsimp only; omega, hb.symm⟩⟩)
          · exact Or.inr (Or.inr ⟨h2, Or.inr ⟨ha.symm, by dsimp only; omega⟩⟩)
        · dsimp only [potential]
          rw [hr, h]
          omega
      · have hp : plusSlabs k = plusSlabs (k + 1) := by
          dsimp only [plusSlabs]
          split <;> split <;> omega
        have hq : minusSlabs k = minusSlabs (k + 1) := by
          dsimp only [minusSlabs]
          split <;> split <;> omega
        refine ⟨(i, j, k + 1), ?_, ?_⟩
        · exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
        · dsimp only [potential]
          rw [← hp, ← hq, h]
          omega

private lemma potential_descent (v : ℤ × ℤ × ℤ) (h : 0 < potential v) :
    ∃ u, teaGraph.Adj u v ∧ potential u + 1 = potential v := by
  rcases v with ⟨i, j, k⟩
  have hpq := slabs_nonneg k
  have hr : 0 ≤ residual i j (plusSlabs k) (minusSlabs k) := le_max_left _ _
  by_cases hz : residual i j (plusSlabs k) (minusSlabs k) = 0
  · apply inside_descent i j k (by
      intro hk
      subst k
      dsimp only [potential] at h
      rw [hz] at h
      norm_num at h) hz
  · obtain ⟨a, b, hab, he⟩ := residual_descent i j k _ _ hpq.1 hpq.2 (by omega)
    refine ⟨(a, b, k), hab, ?_⟩
    have hr' : 0 ≤ residual a b (plusSlabs k) (minusSlabs k) := le_max_left _ _
    dsimp only [potential]
    omega

private lemma geodesic (v : ℤ × ℤ × ℤ) :
    ∃ w : teaGraph.Walk (0, 0, 0) v, w.length = potential v := by
  suffices ∀ m, ∀ v, potential v = m →
      ∃ w : teaGraph.Walk (0, 0, 0) v, w.length = potential v from
    this (potential v) v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v hv
    by_cases hm : m = 0
    · have hz : v = (0, 0, 0) := by
        rcases v with ⟨i, j, k⟩
        dsimp only [potential] at hv
        have hk : k = 0 := by omega
        subst k
        have hr := (residual_le_iff i j 0 0 0)
        have hb : residual i j 0 0 ≤ 0 := by
          have hn : 0 ≤ residual i j 0 0 := le_max_left _ _
          change (0 : ℕ) + (residual i j 0 0).toNat = m at hv
          omega
        have hb' := hr.mp hb
        have hi : i = 0 := by omega
        have hj : j = 0 := by omega
        subst i; subst j; rfl
      subst v
      refine ⟨.nil, ?_⟩
      dsimp only [potential, plusSlabs, minusSlabs, residual]
      norm_num
    · obtain ⟨u, hu, he⟩ := potential_descent v (by omega)
      obtain ⟨w, hw⟩ := ih (potential u) (by omega) u rfl
      refine ⟨w.append hu.toWalk, ?_⟩
      rw [SimpleGraph.Walk.length_append, hw, SimpleGraph.Adj.length_toWalk, he]

private lemma distance_formula (v : ℤ × ℤ × ℤ) :
    teaGraph.dist (0, 0, 0) v = potential v := by
  obtain ⟨w, hw⟩ := geodesic v
  refine le_antisymm (hw ▸ SimpleGraph.dist_le w) ?_
  have hl := potential_dist
    teaGraph potential potential_step w.reachable.symm
  have hz : potential (0, 0, 0) = 0 := by rfl
  simpa only [hz, zero_add, SimpleGraph.dist_comm] using hl

private def regionShell (p q : ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-q - d) (p + d)).product (Finset.Icc (-q - d) (p + d))).filter
    (fun z => residual z.1 z.2 p q = d)

private lemma region_shell_mem (p q i j : ℤ) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (d : ℕ) :
    (i, j) ∈ regionShell p q d ↔ residual i j p q = d := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hb := (residual_le_iff i j p q d).mp h.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
       Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, h⟩

def hexagon (p q : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-q) p).product (Finset.Icc (-q) p)).filter
    (fun z => -q ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ p)

lemma hexagon_mem (p q i j : ℤ) :
    (i, j) ∈ hexagon p q ↔
      -q ≤ i ∧ i ≤ p ∧ -q ≤ j ∧ j ≤ p ∧ -q ≤ i + j ∧ i + j ≤ p := by
  constructor
  · intro h
    obtain ⟨hbox, hsum⟩ := Finset.mem_filter.mp h
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hbox
    obtain ⟨hi0, hi1⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj0, hj1⟩ := Finset.mem_Icc.mp hj
    exact ⟨hi0, hi1, hj0, hj1, hsum⟩
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩,
       Finset.mem_Icc.mpr ⟨h.2.2.1, h.2.2.2.1⟩⟩, h.2.2.2.2⟩

private lemma twice_sum_interval (a b : ℤ) :
    2 * (∑ i ∈ Finset.Icc a b, i) = (a + b) * (Finset.Icc a b).card := by
  by_cases hab : a ≤ b
  · have h := sum_Ico_id a (b + 1) (by omega)
    rw [Finset.Ico_add_one_right_eq_Icc] at h
    have hcard := Int.card_Icc_of_le a b (by omega)
    have hcardC : ((Finset.Icc a b).card : ℂ) = (b : ℂ) + 1 - a := by
      exact_mod_cast hcard
    have hh : (2 : ℂ) * (∑ i ∈ Finset.Icc a b, (i : ℂ)) =
        ((a : ℂ) + b) * ((Finset.Icc a b).card : ℂ) := by
      push_cast at h
      rw [hcardC, h]
      ring
    apply Int.cast_injective (α := ℂ)
    push_cast
    exact hh
  · rw [Finset.Icc_eq_empty_of_lt (by omega)]
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, mul_zero]

lemma hexagon_card (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * ((hexagon p q).card : ℤ) = p^2 + 4*p*q + q^2 + 3*p + 3*q + 2 := by
  let r := fun i : ℤ => Finset.Icc (max (-q) (-q - i)) (min p (p - i))
  have hc : (hexagon p q).card = ((Finset.Icc (-q) p).sigma r).card := by
    apply Finset.card_bij (fun z _ => (⟨z.1, z.2⟩ : Σ _ : ℤ, ℤ))
    · rintro ⟨i, j⟩ hz
      have hb := (hexagon_mem p q i j).mp hz
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨hb.1, hb.2.1⟩, ?_⟩
      change j ∈ Finset.Icc _ _
      rw [Finset.mem_Icc]
      dsimp only
      omega
    · intro z hz w hw he
      exact (Equiv.sigmaEquivProd ℤ ℤ).symm.injective he
    · rintro ⟨i, j⟩ hz
      obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp hz
      change i ∈ Finset.Icc (-q) p at hi
      change j ∈ r i at hj
      have hi' := Finset.mem_Icc.mp hi
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨(i, j), (hexagon_mem p q i j).mpr ?_, rfl⟩
      omega
  rw [Finset.card_sigma] at hc
  have hneg : Finset.Ico (-q) 0 = Finset.Icc (-q) (-1) := by
    simpa only [neg_add_cancel] using (Finset.Ico_add_one_right_eq_Icc (-q) (-1))
  have hu : Finset.Icc (-q) p = Finset.Icc (-q) (-1) ∪ Finset.Icc 0 p := by
    simpa only [hneg, Finset.Ico_add_one_right_eq_Icc] using
      (Finset.Ico_union_Ico_eq_Ico (a := -q) (b := 0) (c := p + 1)
        (by omega) (by omega)).symm
  have hd : Disjoint (Finset.Icc (-q) (-1)) (Finset.Icc (0 : ℤ) p) := by
    simpa only [hneg, Finset.Ico_add_one_right_eq_Icc] using
      (Finset.Ico_disjoint_Ico_consecutive (-q) 0 (p + 1))
  have hs : ((hexagon p q).card : ℤ) =
      ∑ i ∈ Finset.Icc (-q) (-1), (p + q + 1 + i) +
      ∑ i ∈ Finset.Icc 0 p, (p + q + 1 - i) := by
    rw [hc, Nat.cast_sum, hu, Finset.sum_union hd]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      dsimp only [r]
      rw [Int.card_Icc_of_le (max (-q) (-q - i)) (min p (p - i)) (by omega)]
      omega
    · apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_Icc.mp hi
      dsimp only [r]
      rw [Int.card_Icc_of_le (max (-q) (-q - i)) (min p (p - i)) (by omega)]
      omega
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const] at hs
  simp only [nsmul_eq_mul] at hs
  have hn := twice_sum_interval (-q) (-1)
  have hp' := twice_sum_interval 0 p
  have cn := Int.card_Icc_of_le (-q) (-1) (by omega)
  have cp := Int.card_Icc_of_le 0 p (by omega)
  simp only [cn, cp] at hs hn hp'
  nlinarith

private lemma region_shell_zero (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    2 * ((regionShell p q 0).card : ℤ) = p ^ 2 + 4 * p * q + q ^ 2 + 3*p + 3*q + 2 := by
  have he : regionShell p q 0 = hexagon p q := by
    ext z
    rcases z with ⟨i, j⟩
    rw [region_shell_mem p q i j hp hq, hexagon_mem]
    have hn : 0 ≤ residual i j p q := le_max_left _ _
    rw [show residual i j p q = (0 : ℕ) ↔ residual i j p q ≤ 0 by omega,
      residual_le_iff]
    omega
  rw [he]
  exact hexagon_card p q hp hq

private lemma region_shell_pos (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (d : ℕ) (hd : 0 < d) :
    ((regionShell p q d).card : ℤ) = 3 * (p + q) + 6 * d := by
  have he : regionShell p q d =
      hexagon (p + d) (q + d) \ hexagon (p + d - 1) (q + d - 1) := by
    ext z
    rcases z with ⟨i, j⟩
    rw [region_shell_mem p q i j hp hq, Finset.mem_sdiff, hexagon_mem, hexagon_mem]
    have h0 := (residual_le_iff i j p q (d : ℤ))
    have h1 := (residual_le_iff i j p q ((d : ℤ) - 1))
    omega
  have hsub : hexagon (p + d - 1) (q + d - 1) ⊆ hexagon (p + d) (q + d) := by
    rintro ⟨i, j⟩ hz
    have hb := (hexagon_mem _ _ _ _).mp hz
    apply (hexagon_mem _ _ _ _).mpr
    omega
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hc' := congrArg (fun t : ℕ => (t : ℤ)) hc
  rw [← he, Nat.cast_add] at hc'
  have hbig := hexagon_card (p + d) (q + d) (by omega) (by omega)
  have hsmall := hexagon_card (p + d - 1) (q + d - 1) (by omega) (by omega)
  nlinarith

private lemma layer_sum (n : ℕ) :
    shell n = ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card := by
  let t := (Finset.Icc (-(n : ℤ)) n).sigma
    (fun k => regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs))
  let f : (Σ _ : ℤ, ℤ × ℤ) → ℤ × ℤ × ℤ := fun z => (z.2.1, z.2.2, z.1)
  have hf : Function.Injective f :=
    ((Equiv.sigmaEquivProd ℤ (ℤ × ℤ)).trans
      ((Equiv.prodComm ℤ (ℤ × ℤ)).trans (Equiv.prodAssoc ℤ ℤ ℤ))).injective
  have hs : {v | teaGraph.dist (0, 0, 0) v = n} = (↑(t.image f) : Set _) := by
    ext v
    rcases v with ⟨i, j, k⟩
    change teaGraph.dist (0, 0, 0) (i, j, k) = n ↔ (i, j, k) ∈ t.image f
    rw [distance_formula]
    constructor
    · intro h
      have hpq := slabs_nonneg k
      have hr : 0 ≤ residual i j (plusSlabs k) (minusSlabs k) := le_max_left _ _
      have hb : k.natAbs ≤ n := by dsimp only [potential] at h; omega
      refine Finset.mem_image.mpr ⟨⟨k, i, j⟩, ?_, rfl⟩
      apply Finset.mem_sigma.mpr
      change k ∈ Finset.Icc (-(n : ℤ)) n ∧
        (i, j) ∈ regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      apply (region_shell_mem _ _ _ _ hpq.1 hpq.2 _).mpr
      dsimp only [potential] at h
      omega
    · intro h
      obtain ⟨⟨l, a, b⟩, ht, he⟩ := Finset.mem_image.mp h
      have he' : (a, b, l) = (i, j, k) := he
      have hi := congrArg (fun z : ℤ × ℤ × ℤ => z.1) he'
      have hj := congrArg (fun z : ℤ × ℤ × ℤ => z.2.1) he'
      have hk := congrArg (fun z : ℤ × ℤ × ℤ => z.2.2) he'
      dsimp only at hi hj hk
      subst a; subst b; subst l
      obtain ⟨hk, hr⟩ := Finset.mem_sigma.mp ht
      change k ∈ Finset.Icc (-(n : ℤ)) n at hk
      change (i, j) ∈ regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs) at hr
      have hk' := Finset.mem_Icc.mp hk
      have hpq := slabs_nonneg k
      have hr' := (region_shell_mem _ _ _ _ hpq.1 hpq.2 _).mp hr
      dsimp only [potential]
      omega
  change Set.ncard _ = _
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective t hf]
  exact Finset.card_sigma _ _

private lemma paired_slabs (m : ℕ) :
    plusSlabs m + minusSlabs m + plusSlabs (-(m : ℤ)) + minusSlabs (-(m : ℤ)) = m := by
  by_cases hm : m = 0
  · subst m; rfl
  · dsimp only [plusSlabs, minusSlabs]
    simp only [if_pos (Nat.cast_nonneg m),
      if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hm))))]
    have h : (m : ℤ) % 4 = 0 ∨ (m : ℤ) % 4 = 1 ∨ (m : ℤ) % 4 = 2 ∨ (m : ℤ) % 4 = 3 := by omega
    rcases h with h | h | h | h <;> omega

private lemma weighted_layer_sum (n : ℕ) (hn : 0 < n) :
    8 * ((∑ k ∈ Finset.Icc (-(n : ℤ)) n,
      (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card : ℕ) : ℤ) =
      60*(n : ℤ)^2 + 4 *
        ((plusSlabs n)^2 + 4 * plusSlabs n * minusSlabs n + (minusSlabs n)^2 +
         (plusSlabs (-(n : ℤ)))^2 +
         4 * plusSlabs (-(n : ℤ)) * minusSlabs (-(n : ℤ)) +
         (minusSlabs (-(n : ℤ)))^2) + 16 := by
  let f : ℤ → ℤ := fun k =>
    ((regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card : ℤ)
  let w : ℕ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card
  let a := plusSlabs (n : ℤ)
  let b := minusSlabs (n : ℤ)
  let c := plusSlabs (-(n : ℤ))
  let e := minusSlabs (-(n : ℤ))
  let Q := a^2 + 4*a*b + b^2 + c^2 + 4*c*e + e^2
  have hs : ∀ m : ℕ, (∑ k ∈ Finset.Icc (-(m : ℤ)) m, f k) + f 0 =
      ∑ r ∈ Finset.range (m + 1), (f (r : ℤ) + f (-(r : ℤ))) := by
    intro m
    rw [symmetric_pair,
      Finset.sum_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg,
      Nat.cast_zero, neg_zero]
    ac_rfl
  have hsmall : ∀ m ∈ Finset.range n, f (m : ℤ) + f (-(m : ℤ)) =
      12 * (n : ℤ) - 9 * m := by
    intro m hm
    have hm' := Finset.mem_range.mp hm
    have hp := slabs_nonneg (m : ℤ)
    have hq := slabs_nonneg (-(m : ℤ))
    dsimp only [f]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [region_shell_pos _ _ hp.1 hp.2 _ (by omega),
      region_shell_pos _ _ hq.1 hq.2 _ (by omega)]
    have hd : ((n - m : ℕ) : ℤ) = (n : ℤ) - m := Nat.cast_sub (by omega)
    rw [hd]
    have hsl := paired_slabs m
    omega
  have hzero : f 0 = 6 * n := by
    change ((regionShell 0 0 n).card : ℤ) = 6 * n
    simpa only [zero_add, mul_zero] using region_shell_pos 0 0 (by omega) (by omega) n hn
  have hend : 2 * (f (n : ℤ) + f (-(n : ℤ))) = Q + 3 * n + 4 := by
    have hp := slabs_nonneg (n : ℤ)
    have hq := slabs_nonneg (-(n : ℤ))
    have hp' := region_shell_zero _ _ hp.1 hp.2
    have hq' := region_shell_zero _ _ hq.1 hq.2
    have hsl := paired_slabs n
    dsimp only [f, Q, a, b, c, e]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.sub_self]
    nlinarith only [hp', hq', hsl]
  have hsmallSum : (∑ m ∈ Finset.range n, (f (m : ℤ) + f (-(m : ℤ)))) =
      ∑ m ∈ Finset.range n, (12 * (n : ℤ) - 9 * m) := Finset.sum_congr rfl hsmall
  have hsum := hs n
  rw [Finset.sum_range_succ, hsmallSum, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.mul_sum, hzero] at hsum
  simp only [Finset.card_range, nsmul_eq_mul] at hsum
  have hgauss : 2 * (∑ m ∈ Finset.range n, (m : ℤ)) = (n : ℤ) * (n - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_of_lt hn), Nat.cast_one, mul_comm] using
      congrArg (fun t : ℕ => (t : ℤ)) (Finset.sum_range_id_mul_two n)
  have hmain : 2 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k) = 15*(n : ℤ)^2 + Q + 4 := by
    nlinarith only [hsum, hend, hgauss]
  have hw : 8 * (w : ℤ) = 60*(n : ℤ)^2 + 4*Q + 16 := by
    dsimp only [w]
    rw [Nat.cast_sum]
    change 8 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n, f k) = _
    nlinarith only [hmain]
  exact hw

private lemma period_four_sum (n : ℕ) (hn : 0 < n) :
    (n % 4 = 0 →
      8 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card) = 63*n^2+16) ∧
    (n % 4 = 1 →
      8 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card) = 63*n^2+17) ∧
    (n % 4 = 2 →
      8 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card) = 63*n^2+12) ∧
    (n % 4 = 3 →
      8 * (∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card) = 63*n^2+17) := by
  let w : ℕ := ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
    (regionShell (plusSlabs k) (minusSlabs k) (n - k.natAbs)).card
  let a := plusSlabs (n : ℤ)
  let b := minusSlabs (n : ℤ)
  let c := plusSlabs (-(n : ℤ))
  let e := minusSlabs (-(n : ℤ))
  have hw := weighted_layer_sum n hn
  change 8 * (w : ℤ) = 60*(n : ℤ)^2 +
    4*(a^2 + 4*a*b + b^2 + c^2 + 4*c*e + e^2) + 16 at hw
  change (n % 4 = 0 → 8*w = 63*n^2+16) ∧
    (n % 4 = 1 → 8*w = 63*n^2+17) ∧
    (n % 4 = 2 → 8*w = 63*n^2+12) ∧
    (n % 4 = 3 → 8*w = 63*n^2+17)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    have hm : (n : ℤ) % 4 = 0 := by exact_mod_cast hr
    let t : ℤ := (n : ℤ) / 4
    have ha : a = t + 0 := by
      dsimp only [a, t, plusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hb : b = t + 0 := by
      dsimp only [b, t, minusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hc : c = t + 0 := by
      dsimp only [c, t, plusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have he : e = t + 0 := by
      dsimp only [e, t, minusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have hn' : (n : ℤ) = 4*t + 0 := by dsimp only [t]; omega
    rw [ha, hb, hc, he] at hw
    have hgoal : 8 * (w : ℤ) = 63*(n : ℤ)^2 + 16 := by
      nlinarith only [hw, congrArg (fun z : ℤ => z^2) hn']
    exact_mod_cast hgoal
  · intro hr
    have hm : (n : ℤ) % 4 = 1 := by exact_mod_cast hr
    let t : ℤ := (n : ℤ) / 4
    have ha : a = t + 1 := by
      dsimp only [a, t, plusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hb : b = t + 0 := by
      dsimp only [b, t, minusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hc : c = t + 0 := by
      dsimp only [c, t, plusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have he : e = t + 0 := by
      dsimp only [e, t, minusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have hn' : (n : ℤ) = 4*t + 1 := by dsimp only [t]; omega
    rw [ha, hb, hc, he] at hw
    have hgoal : 8 * (w : ℤ) = 63*(n : ℤ)^2 + 17 := by
      nlinarith only [hw, congrArg (fun z : ℤ => z^2) hn']
    exact_mod_cast hgoal
  · intro hr
    have hm : (n : ℤ) % 4 = 2 := by exact_mod_cast hr
    let t : ℤ := (n : ℤ) / 4
    have ha : a = t + 1 := by
      dsimp only [a, t, plusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hb : b = t + 0 := by
      dsimp only [b, t, minusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hc : c = t + 1 := by
      dsimp only [c, t, plusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have he : e = t + 0 := by
      dsimp only [e, t, minusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have hn' : (n : ℤ) = 4*t + 2 := by dsimp only [t]; omega
    rw [ha, hb, hc, he] at hw
    have hgoal : 8 * (w : ℤ) = 63*(n : ℤ)^2 + 12 := by
      nlinarith only [hw, congrArg (fun z : ℤ => z^2) hn']
    exact_mod_cast hgoal
  · intro hr
    have hm : (n : ℤ) % 4 = 3 := by exact_mod_cast hr
    let t : ℤ := (n : ℤ) / 4
    have ha : a = t + 1 := by
      dsimp only [a, t, plusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hb : b = t + 1 := by
      dsimp only [b, t, minusSlabs]
      rw [if_pos (Nat.cast_nonneg n)]
      omega
    have hc : c = t + 1 := by
      dsimp only [c, t, plusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have he : e = t + 0 := by
      dsimp only [e, t, minusSlabs]
      rw [if_neg (not_le.mpr (Int.neg_neg_of_pos (Int.natCast_pos.mpr hn)))]
      omega
    have hn' : (n : ℤ) = 4*t + 3 := by dsimp only [t]; omega
    rw [ha, hb, hc, he] at hw
    have hgoal : 8 * (w : ℤ) = 63*(n : ℤ)^2 + 17 := by
      nlinarith only [hw, congrArg (fun z : ℤ => z^2) hn']
    exact_mod_cast hgoal

end OMA.S_oeis_a299285_c2

open OMA.S_oeis_a299285_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a299285_c2.main := by
  intro n hn
  rw [layer_sum n]
  exact period_four_sum n hn

/-
Additional adapted proofs from HannaThetaFourModFour and LatticeHalfFockVirasoroSpectrum.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
