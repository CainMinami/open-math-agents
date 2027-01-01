import OMAStatements.S_mo_315352_c2

open OMA.S_mo_315352_c2

private theorem shift_spec (a : ℤ) (es : List Entry) :
    (shift a es).1 = es.map (extend a) ∧ (shift a es).2 = es.length + 1 := by
  induction es with
  | nil => simp [shift]
  | cons e es ih => simp [shift, ih.1, ih.2]

private theorem combine_spec (xs ys : List Entry) :
    (combine xs ys).1 = xs.merge ys earlier ∧
    (combine xs ys).2 ≤ xs.length + ys.length + 1 := by
  induction xs generalizing ys with
  | nil => simp [combine]
  | cons x xs ih =>
    induction ys with
    | nil => simp [combine]
    | cons y ys jh =>
      have h := ih (y :: ys)
      simp only [List.length_cons] at h jh
      rw [combine, List.merge]
      split <;> simp only [List.length_cons, h.1, jh.1, true_and] <;> omega

private theorem emit_spec (es : List Entry) :
    (emit es).1 = (es.map Prod.snd).filter (· ≠ []) ∧
    (emit es).2 = es.length + 1 := by
  induction es with
  | nil => simp [emit]
  | cons e es ih =>
    rcases e with ⟨s, l⟩
    cases l <;> simp [emit, ih.1, ih.2]

private def tag (l : List ℤ) : Entry := (l.sum, l)

private theorem build_spec (xs : List ℤ) :
    (build xs).1.Perm (xs.sublists.map tag) ∧
    (build xs).1.Pairwise (fun x y => earlier x y = true) ∧
    (build xs).2 + 3 ≤ 6 * 2 ^ xs.length := by
  induction xs with
  | nil => simp [build, tag]
  | cons a xs ih =>
    obtain ⟨hp, hs, hc⟩ := ih
    have hl := hp.length_eq
    rw [List.length_map, List.length_sublists] at hl
    obtain ⟨he, hn⟩ := shift_spec a (build xs).1
    obtain ⟨hm, hb⟩ := combine_spec (build xs).1 (shift a (build xs).1).1
    rw [he] at hm
    simp only [build, hm, he, hn]
    refine ⟨?_, ?_, ?_⟩
    · apply (List.merge_perm_append earlier).trans
      apply List.Perm.trans _ ((List.sublists_cons_perm_append a xs).symm.map tag)
      rw [List.map_append]
      refine hp.append ?_
      have ht : extend a ∘ tag = tag ∘ List.cons a := by
        funext l
        simp [Function.comp, tag, extend]
      simpa only [List.map_map, ht] using hp.map (extend a)
    · refine List.pairwise_merge (le := earlier) ?_ ?_ _ _ hs ?_
      · intro x y z
        simp only [earlier, decide_eq_true_eq]
        exact fun h k => le_trans h k
      · intro x y
        simpa only [earlier, Bool.or_eq_true, decide_eq_true_eq] using le_total x.1 y.1
      · rw [List.pairwise_map]
        exact hs.imp fun {x y} h => by
          simpa [earlier, extend] using h
    · rw [he, List.length_map, hl] at hb
      rw [hl, List.length_cons, pow_succ]
      omega

private theorem count_nonempty (xs : List ℤ) :
    (xs.sublists.filter (· ≠ [])).length + 1 = 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have keep : ((xs.sublists.map (List.cons a)).filter (· ≠ [])) =
        xs.sublists.map (List.cons a) := by
      apply List.filter_eq_self.mpr
      intro l h
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
      simp
    rw [((List.sublists_cons_perm_append a xs).filter (fun l => decide (l ≠ []))).length_eq,
      List.filter_append, List.length_append, keep, List.length_map, List.length_sublists,
      List.length_cons, pow_succ]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_315352_c2.main := by
  intro xs
  obtain ⟨hp, hs, hc⟩ := build_spec xs
  obtain ⟨he, hn⟩ := emit_spec (build xs).1
  have hl := hp.length_eq
  rw [List.length_map, List.length_sublists] at hl
  have hproj : ((build xs).1.map Prod.snd).Perm xs.sublists := by
    simpa [List.map_map, Function.comp_def, tag] using hp.map Prod.snd
  have hout := hproj.filter (fun l => decide (l ≠ []))
  have hlen := count_nonempty xs
  rw [← hout.length_eq] at hlen
  simp only [selections, he, hn]
  refine ⟨hout, List.Pairwise.filter _ ?_, hlen, ?_⟩
  · rw [List.pairwise_map]
    have valid : ∀ e ∈ (build xs).1, e.2.sum = e.1 := by
      intro e h
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp h)
      rfl
    exact hs.imp_of_mem fun {x y} hx hy h => by
      rw [valid x hx, valid y hy]
      exact of_decide_eq_true h
  · rw [hlen, hl]
    omega
