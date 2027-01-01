import OMAStatements.S_mo_150567_c2

open OMA.S_mo_150567_c2
variable {V : Type} [Fintype V] {G : SimpleGraph V} {v : V} {n : ℤ}

private lemma minLap (f : V → ℤ) (x : V) (hx : ∀ y, f x ≤ f y) :
    lap G f x ≤ 0 := by
  classical
  unfold lap
  apply Finset.sum_nonpos
  intro y _
  split
  · exact sub_nonpos.mpr (hx y)
  · exact le_rfl

private lemma lowerBound (hc : G.Connected) (hd : (G.induce {v}ᶜ).Connected)
    (hr : rankAtLeastOne G v n) : 1 ≤ valency G v ∧ valency G v ≤ n := by
  classical
  let S := ({v}ᶜ : Set V)
  obtain ⟨w⟩ := hd.nonempty
  constructor
  · obtain ⟨p⟩ := hc.preconnected v w
    have ne : w.val ≠ v := w.property
    have adj : ∃ y, G.Adj v y := by
      generalize hw : w.val = z at p ne
      cases p with
      | nil => exact (ne rfl).elim
      | cons h _ => exact ⟨_, h⟩
    obtain ⟨y, hy⟩ := adj
    unfold valency
    exact le_trans (by rw [if_pos hy])
      (Finset.single_le_sum (f := fun z => if G.Adj v z then (1 : ℤ) else 0)
        (fun z _ => by split <;> omega) (Finset.mem_univ y))
  obtain ⟨f, hf⟩ := hr w
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f ⟨v, Finset.mem_univ _⟩
  have hmin (x : V) := hm x (Finset.mem_univ _)
  have step (x y : V) (hx : x ≠ v) (hxy : G.Adj x y) (hy : f m < f y) :
      f m < f x := by
    by_contra! h
    have neg : lap G f x < 0 := by
      unfold lap
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset V)) (M := ℤ)]
      apply Finset.sum_lt_sum
      · intro z _
        split
        · exact sub_nonpos.mpr (h.trans (hmin z))
        · simp
      · exact ⟨y, Finset.mem_univ _, by rw [if_pos hxy]; exact sub_neg.mpr (h.trans_lt hy)⟩
    have hh := hf x
    rw [if_neg hx] at hh
    split at hh <;> omega
  have hw : f m < f w := by
    by_contra! h
    have h0 := minLap (G := G) f w (fun z => h.trans (hmin z))
    have hh := hf w
    rw [if_pos rfl, if_neg (show w.val ≠ v from w.property)] at hh
    omega
  have along {a b : S} (p : (G.induce S).Walk a b) (hb : f m < f b) : f m < f a := by
    induction p with
    | nil => exact hb
    | @cons a b c hab _ ih =>
      exact step a b a.property (SimpleGraph.induce_adj.mp hab) (ih hb)
  have strict (x : V) (hx : x ≠ v) : f m < f x := by
    obtain ⟨p⟩ := hd.preconnected (⟨x, hx⟩ : S) w
    exact along p hw
  have em : m = v := by
    by_contra h
    exact lt_irrefl _ (strict m h)
  subst m
  have bound : lap G f v ≤ -valency G v := by
    unfold lap valency
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : G.Adj v y
    · rw [if_pos h, if_pos h]
      have := strict y h.ne.symm
      omega
    · simp [h]
  have hh := hf v
  rw [if_pos rfl] at hh
  split at hh <;> omega

private lemma completeDegree (x : V) :
    valency (⊤ : SimpleGraph V) x = (Fintype.card V : ℤ) - 1 := by
  classical
  calc
    _ = ∑ y : V, ((1 : ℤ) - if x = y then 1 else 0) := by
      unfold valency
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp [SimpleGraph.top_adj, h]
    _ = _ := by simp [Finset.sum_sub_distrib]

private lemma fullConnected {W : Type} (H : SimpleGraph W) (x : W)
    (h : ∀ a b, a ≠ b → H.Adj a b) : H.Connected := by
  have : Nonempty W := ⟨x⟩
  constructor
  intro a b
  by_cases e : a = b
  · subst b
    exact ⟨.nil⟩
  · exact ⟨.cons (h a b e) .nil⟩

private lemma completeRank (v : V) (n : ℤ) :
    rankAtLeastOne (⊤ : SimpleGraph V) v n ↔
      (Fintype.card V : ℤ) - 1 ≤ n ∧ 1 ≤ n := by
  classical
  constructor
  · intro hr
    by_cases h : ∃ w, w ≠ v
    · obtain ⟨w, hw⟩ := h
      have hc := fullConnected (⊤ : SimpleGraph V) v (fun a b => (SimpleGraph.top_adj a b).mpr)
      have hd := fullConnected ((⊤ : SimpleGraph V).induce {v}ᶜ) ⟨w, hw⟩ (fun a b e =>
        SimpleGraph.induce_adj.mpr ((SimpleGraph.top_adj _ _).mpr (mt Subtype.ext e)))
      obtain ⟨hp, hb⟩ := lowerBound hc hd hr
      rw [← completeDegree v]
      exact ⟨hb, hp.trans hb⟩
    · push Not at h
      have : Unique V := ⟨⟨v⟩, h⟩
      obtain ⟨f, hf⟩ := hr v
      have hh := hf v
      simp [lap, h (default : V)] at hh
      rw [Fintype.card_unique]
      omega
  · rintro ⟨hc, hn⟩ w
    by_cases hw : w = v
    · subst w
      refine ⟨fun _ => 0, ?_⟩
      intro x
      by_cases e : x = v <;> simp [lap, e, hn]
    refine ⟨fun y => if y = v then 0 else 1, ?_⟩
    intro x
    by_cases e : x = v
    · subst x
      have eq : lap (⊤ : SimpleGraph V) (fun y => if y = v then 0 else 1) v =
          -valency (⊤ : SimpleGraph V) v := by
        unfold lap valency
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = v <;> simp [SimpleGraph.top_adj, hy, Ne.symm]
      rw [eq, completeDegree, if_neg (Ne.symm hw), if_pos rfl]
      omega
    · have eq : lap (⊤ : SimpleGraph V) (fun y => if y = v then 0 else 1) x = 1 := by
        unfold lap
        rw [Finset.sum_eq_single v]
        · simp [SimpleGraph.top_adj, e]
        · intro y _ hy
          simp [hy, e]
        · simp
      rw [eq, if_neg e]
      split <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_150567_c2.main := by
  intro V _ v
  refine ⟨fun _ hc hd _ hr => lowerBound hc hd hr, completeRank v, ?_⟩
  unfold Weierstrass genus
  rw [completeRank]
  simp only [completeDegree, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  constructor
  · intro h
    by_contra! he
    have : Nonempty V := ⟨v⟩
    have hp := Fintype.card_pos (α := V)
    interval_cases Fintype.card V <;> simp at h
  · intro h
    have h4 : (4 : ℤ) ≤ Fintype.card V := by exact_mod_cast h
    have : 4 * (Fintype.card V : ℤ) - 4 ≤ (Fintype.card V : ℤ) * (Fintype.card V - 1) := by
      nlinarith
    omega
