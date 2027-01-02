import OMAStatements.S_arxiv_2311_09685

open OMA.S_arxiv_2311_09685 Finset Relation in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_09685.main := by
  classical
  intro n G hI k β _
  have main : ∀ D, IsOrientation G D → LeftCoeff G D β = RightCoeff G D β := by
    rintro D ⟨r, hr⟩
    have loop : ∀ x, D x x = false := fun x => by simp [Bool.eq_false_iff, hr]
    have arc : ∀ a b, G.Adj a b → D b a = false → D a b = true := fun a b h h' => by
      refine (hr a b).2 ⟨h, lt_of_not_ge fun hl => Bool.eq_false_iff.1 h' ?_⟩
      exact (hr b a).2 ⟨h.symm, hl.lt_of_ne (r.injective.ne h.ne')⟩
    have words : ∀ s w, w ∈ BlockWords G D s ↔
        (w : Multiset (Fin n)) = s.1 ∧ Respects D w ∧ NoDescents G w := by
      simp [BlockWords, ← Multiset.coe_eq_coe]
    have mem : ∀ {w : List (Fin n)} {s : Finset (Fin n)}, (w : Multiset (Fin n)) = s.1 →
        ∀ x, x ∈ w ↔ x ∈ s := fun h x => by rw [← mem_val, ← h, Multiset.mem_coe]
    let P (s : Finset (Fin n)) := ReflTransGen fun a b => a ∈ s ∧ b ∈ s ∧ D a b
    have mP : ∀ s x c, P s x c → x ∈ s → c ∈ s := fun s x c h hx => by
      rcases h.cases_tail with rfl | ⟨_, _, _, h, _⟩ <;> assumption
    have src : ∀ s x a w, Respects D (a :: w) → (∀ c, P s x c → c ∈ a :: w) → P s x a → x = a := by
      intro s x a w hR hs h
      rcases h.cases_tail with rfl | ⟨c, h, _, _, hc⟩
      · rfl
      rcases List.mem_cons.1 (hs c h) with rfl | h
      · simp [loop] at hc
      · simp [(List.pairwise_cons.1 hR).1 c h] at hc
    have key : ∀ s m y q, y ≤ q → Respects D (y :: m) → NoDescents G (q :: m) →
        (∀ z ∈ y :: m, z ∈ s) → ∀ x ∈ m, x < y → P s y x := by
      intro s m
      induction m with
      | nil => simp
      | cons p m ih =>
        intro y q hyq hR hc hs x hx hxy
        obtain ⟨hyp, hR'⟩ := List.pairwise_cons.1 hR
        obtain ⟨hqp, hc'⟩ := List.isChain_cons_cons.1 hc
        have hs' : ∀ z ∈ p :: m, z ∈ s := fun z hz => hs z (List.mem_cons_of_mem _ hz)
        rcases le_or_gt y p with h | h
        · have hsub : (y :: m).Sublist (y :: p :: m) := by simp
          exact ih y p h (hR.sublist hsub) hc' (fun z hz => hs z (hsub.subset hz)) x
            ((List.mem_cons.1 hx).resolve_left (hxy.trans_le h).ne) hxy
        replace hqp := hqp.resolve_left (h.trans_le hyq).not_ge
        have step : P s y p := .single ⟨hs y List.mem_cons_self, hs' p List.mem_cons_self,
          arc y p (hyq.lt_or_eq.elim (fun h' => (hI h h' hqp.symm).symm) fun h' => h' ▸ hqp)
            (hyp p List.mem_cons_self)⟩
        rcases lt_trichotomy x p with h' | rfl | h'
        · exact step.trans (ih p p le_rfl hR' hc' hs' x ((List.mem_cons.1 hx).resolve_left h'.ne) h')
        · exact step
        · exact step.tail ⟨hs' p List.mem_cons_self, hs' x hx, arc p x (hI h' (hxy.trans_le hyq) hqp.symm)
            ((List.pairwise_cons.1 hR').1 x ((List.mem_cons.1 hx).resolve_left h'.ne'))⟩
    have le : ∀ a u b v, (a :: u).Perm (b :: v) → Respects D (a :: u) → NoDescents G (a :: u) →
        Respects D (b :: v) → a ≤ b := by
      intro a u b v h hu hc hv
      by_contra! hab
      exact hab.ne' (src _ a b v hv
        (fun c hc => h.mem_iff.1 (List.mem_toFinset.1 (mP _ _ _ hc (by simp))))
        (key (a :: u).toFinset u a a le_rfl hu hc (fun z => List.mem_toFinset.2) b
          ((List.mem_cons.1 (h.mem_iff.2 List.mem_cons_self)).resolve_left hab.ne) hab))
    have uniq : ∀ u v : List (Fin n), u.Perm v → Respects D u → NoDescents G u → Respects D v →
        NoDescents G v → u = v := by
      intro u
      induction u with
      | nil => exact fun v h _ _ _ _ => h.nil_eq
      | cons a u ih =>
        rintro (_ | ⟨b, v⟩) h hu hc hv hd
        · exact h.eq_nil
        obtain rfl : a = b := le_antisymm (le _ _ _ _ h hu hc hv) (le _ _ _ _ h.symm hv hd hu)
        rw [ih v h.cons_inv (List.pairwise_cons.1 hu).2 hc.tail (List.pairwise_cons.1 hv).2 hd.tail]
    have ex : ∀ s, ∃ w, w ∈ BlockWords G D s := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        rcases s.eq_empty_or_nonempty with rfl | hs
        · exact ⟨[], (words _ _).2 (by simp [Respects, NoDescents])⟩
        obtain ⟨x, hx, hmin⟩ := s.exists_min_image r hs
        obtain ⟨a, ha, hle⟩ := (s.filter (IsSource D s)).exists_min_image id
          ⟨x, mem_filter.2 ⟨hx, hx, fun y hy =>
            Bool.eq_false_iff.2 fun h => (hmin y hy).not_gt ((hr y x).1 h).2⟩⟩
        obtain ⟨ha, -, hsrc⟩ := mem_filter.1 ha
        obtain ⟨w, hw⟩ := ih _ (erase_ssubset ha)
        obtain ⟨hm, hR, hc⟩ := (words _ _).1 hw
        refine ⟨a :: w, (words _ _).2 ⟨?_, List.pairwise_cons.2
            ⟨fun y hy => hsrc y (mem_of_mem_erase ((mem hm y).1 hy)), hR⟩,
          List.isChain_cons.2 ⟨fun b hb => or_iff_not_imp_right.2 fun hab => ?_, hc⟩⟩⟩
        · rw [← Multiset.cons_coe, hm, erase_val, Multiset.cons_erase ha]
        obtain ⟨w', rfl⟩ := List.head?_eq_some_iff.1 hb
        have hb' := mem_of_mem_erase ((mem hm b).1 List.mem_cons_self)
        refine hle b (mem_filter.2 ⟨hb', hb', fun y hy => ?_⟩)
        rcases eq_or_ne y a with rfl | h
        · exact Bool.eq_false_iff.2 fun h => hab ((hr _ _).1 h).1
        rcases List.mem_cons.1 ((mem hm y).2 (mem_erase.2 ⟨h, hy⟩)) with rfl | h
        · exact loop _
        · exact (List.pairwise_cons.1 hR).1 y h
    have one : ∀ s, (BlockWords G D s).card = 1 := fun s => by
      obtain ⟨w, hw⟩ := ex s
      refine card_eq_one.2 ⟨w, eq_singleton_iff_unique_mem.2 ⟨hw, fun v hv => ?_⟩⟩
      obtain ⟨hv, hR, hc⟩ := (words _ _).1 hv
      obtain ⟨hw, hR', hc'⟩ := (words _ _).1 hw
      exact uniq _ _ (Multiset.coe_eq_coe.1 (hv.trans hw.symm)) hR hc hR' hc'
    have blocks : ∀ s : Finset (Fin n), s.powerset.filter (IsLastBlock G D s) = s.image fun x => s.filter (P s x) := by
      intro s
      ext t
      rw [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hts, ⟨x, hx⟩, hcl, w, hw, hno⟩
        obtain ⟨hm, hR, hc⟩ := (words _ _).1 hw
        obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem hm x).2 hx))
        have ha := (mem hm a).1 List.mem_cons_self
        refine ⟨a, hts ha, Subset.antisymm (fun z hz => ?_) fun z hz => mem_filter.2 ⟨hts hz, ?_⟩⟩
        · replace hz := (mem_filter.1 hz).2
          induction hz with
          | refl => exact ha
          | tail _ h ih => exact hcl _ ih _ h.2.1 h.2.2
        have reach : ∀ l z m, a :: w = l ++ z :: m → P s a z := by
          intro l
          induction h : l.length using Nat.strong_induction_on generalizing l with
          | _ k ih =>
            intro z m e
            rcases l with _ | ⟨b, l⟩
            · obtain ⟨rfl, -⟩ := List.cons.inj e
              exact .refl
            have := hno _ _ _ e (List.cons_ne_nil _ _)
            push Not at this
            obtain ⟨y, hy, hadj⟩ := this
            obtain ⟨l₁, l₂, e'⟩ := List.append_of_mem hy
            rw [e', List.append_assoc, List.cons_append] at e
            have hay := ih l₁.length (by rw [← h, e']; simp) l₁ rfl _ _ e
            have suf : y :: (l₂ ++ z :: m) <:+ a :: w := ⟨l₁, e.symm⟩
            have hin : ∀ c ∈ y :: (l₂ ++ z :: m), c ∈ s := fun c h => hts ((mem hm c).1 (suf.subset h))
            have hR' := hR.sublist suf.sublist
            have hz : z ∈ l₂ ++ z :: m := by simp
            rcases lt_trichotomy z y with h' | rfl | h'
            · exact hay.trans (key s _ y y le_rfl hR' (hc.suffix suf) hin z hz h')
            · exact hay
            · exact hay.tail ⟨hin y List.mem_cons_self, hin z (List.mem_cons_of_mem _ hz),
                arc y z (hadj h') ((List.pairwise_cons.1 hR').1 z hz)⟩
        obtain ⟨l, m, e⟩ := List.append_of_mem ((mem hm z).2 hz)
        exact reach l z m e
      · rintro ⟨x, hx, rfl⟩
        refine ⟨filter_subset _ _, ⟨x, mem_filter.2 ⟨hx, .refl⟩⟩, fun y hy z hz h => mem_filter.2
          ⟨hz, (mem_filter.1 hy).2.tail ⟨filter_subset _ _ hy, hz, h⟩⟩, ?_⟩
        obtain ⟨w, hw⟩ := ex (s.filter (P s x))
        obtain ⟨hm, hR, -⟩ := (words _ _).1 hw
        refine ⟨w, hw, fun l m z e hl h => ?_⟩
        obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
        subst e
        have inU : ∀ c, P s x c → c ∈ a :: l ++ z :: m := fun c h =>
          (mem hm c).2 (mem_filter.2 ⟨mP _ _ _ h hx, h⟩)
        have outU : ∀ c ∈ a :: l ++ z :: m, P s x c := fun c h => (mem_filter.1 ((mem hm c).1 h)).2
        obtain rfl := src s x a _ hR inU (outU a (by simp))
        rcases (outU z (by simp)).cases_tail with rfl | ⟨c, hc, -, -, hcz⟩
        · exact (h _ List.mem_cons_self).1.false
        rcases List.mem_append.1 (inU c hc) with h' | h'
        · exact (h c h').2 ((hr c z).1 hcz).1
        rcases List.mem_cons.1 h' with rfl | h'
        · simp [loop] at hcz
        · simp [(List.pairwise_cons.1 (List.pairwise_append.1 hR).2.1).1 c h'] at hcz
    have inj : ∀ s : Finset (Fin n), Set.InjOn (fun x => s.filter (P s x)) s := by
      intro s x hx y hy h
      have : ∀ x y, y ∈ s → s.filter (P s x) = s.filter (P s y) → r x ≤ r y := fun x y hy h => by
        have h' : y ∈ s.filter (P s x) := h ▸ mem_filter.2 ⟨hy, .refl⟩
        replace h' := (mem_filter.1 h').2
        clear h hy
        induction h' with
        | refl => exact le_rfl
        | tail _ h ih => exact ih.trans ((hr _ _).1 h.2.2).2.le
      exact r.injective (le_antisymm (this x y hy h) (this y x hx h.symm))
    have wt : ∀ k s, s.card ≤ k → RefinementWeight G D k s = 1 := by
      intro k
      induction k with
      | zero => exact fun s hs => by simp [RefinementWeight, card_eq_zero.1 (Nat.le_zero.1 hs)]
      | succ k ih =>
        intro s hs
        rw [RefinementWeight]
        split_ifs with he
        · rfl
        rw [sum_congr rfl (g := fun _ => (1 : ℚ) / s.card), blocks, sum_const, card_image_of_injOn (inj s),
          nsmul_eq_mul, mul_one_div_cancel]
        · exact_mod_cast card_ne_zero.2 (nonempty_iff_ne_empty.2 he)
        intro t ht
        obtain ⟨hts, hne, -⟩ := mem_filter.1 ht
        have := card_lt_card (sdiff_ssubset (mem_powerset.1 hts) hne)
        rw [ih _ (by omega)]
    exact sum_congr rfl fun c _ => prod_congr rfl fun i _ => by
      rw [one, Nat.cast_one, wt n _ ((card_le_univ _).trans_eq (Fintype.card_fin n))]
  exact ⟨main, fun e => sum_congr rfl fun D hD => main D (mem_filter.1 (mem_filter.1 hD).1).2⟩
