import OMAStatements.S_mo_324117_c2

namespace OMA.S_mo_324117_c2

private def tab : ℕ → ℕ → List (List ℕ)
  | 0, i => [[i]]
  | n+1, i => (tab n 1).map (List.cons i) ++ tab n (i+1)

private theorem sizeTab (n i : ℕ) : (tab n i).length = 2^n := by
  induction n generalizing i with
  | zero => simp [tab]
  | succ n ih => simp [tab, ih, pow_succ, Nat.mul_two]

private theorem entry (w : List Bool) (i : ℕ) :
    (tab w.length i)[rank w]? = some (run w i) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h := (List.getElem?_eq_some_iff.mp (ih 1)).choose
      simp only [List.length_cons, tab, rank, run]
      rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, ih]
      rfl
    · simp only [List.length_cons, tab, rank, run]
      rw [List.getElem?_append_right (by simp [sizeTab])]
      simp [sizeTab, ih]

private theorem spec (n i : ℕ) (hi : 0 < i) (c : List ℕ) :
    c ∈ tab n i ↔ (∀ x ∈ c, 0 < x) ∧ c.sum = n+i ∧
      ∃ a t, c = a :: t ∧ i ≤ a := by
  induction n generalizing i c with
  | zero =>
    simp only [tab, List.mem_singleton, zero_add]
    constructor
    · rintro rfl
      exact ⟨by simp [hi], by simp, i, [], rfl, le_rfl⟩
    · rintro ⟨hp, hs, a, t, rfl, ha⟩
      cases t with
      | nil => simp at hs; rw [hs]
      | cons b t =>
        have hb := hp b (by simp)
        simp only [List.sum_cons] at hs
        omega
  | succ n ih =>
    cases c with
    | nil => simp [tab, ih (i+1) (by omega)]
    | cons a t =>
      simp only [tab, List.mem_append, List.mem_map, List.cons.injEq]
      constructor
      · rintro (⟨u, hu, rfl, rfl⟩ | h)
        · obtain ⟨hp, hs, _⟩ := (ih 1 (by decide) u).mp hu
          exact ⟨by simp [hi]; exact hp, by simp only [List.sum_cons]; omega, i, u, ⟨rfl, rfl⟩, le_rfl⟩
        · obtain ⟨hp, hs, b, s, he, hb⟩ := (ih (i+1) (by omega) _).mp h
          exact ⟨hp, by omega, b, s, List.cons.inj he, by omega⟩
      · rintro ⟨hp, hs, b, s, ⟨rfl, rfl⟩, ha⟩
        by_cases e : i = a
        · subst a
          left
          refine ⟨t, (ih 1 (by decide) t).mpr ?_, rfl, rfl⟩
          rw [List.sum_cons] at hs
          refine ⟨fun x hx => hp x (by simp [hx]), by omega, ?_⟩
          cases t with
          | nil => simp at hs
          | cons d t => exact ⟨d, t, rfl, hp d (by simp)⟩
        · exact Or.inr ((ih (i+1) (by omega) _).mpr
            ⟨hp, by omega, a, t, rfl, by omega⟩)

private theorem ordered (n i : ℕ) : (tab n i).Pairwise (· < ·) := by
  induction n generalizing i with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab, List.pairwise_append, List.pairwise_map]
    refine ⟨(ih 1).imp (fun h => List.Lex.cons h), ih _, ?_⟩
    intro a ha b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, d, s, rfl, hd⟩ := (spec n (i+1) (by omega) b).mp hb
    exact List.Lex.rel (show i < d by omega)

private theorem covers (n i : ℕ) (c : List ℕ) (h : c ∈ tab n i) :
    ∃ w : List Bool, w.length = n ∧ run w i = c := by
  induction n generalizing i c with
  | zero =>
    simp [tab] at h
    exact ⟨[], rfl, h.symm⟩
  | succ n ih =>
    rw [tab, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · obtain ⟨w, hw, rfl⟩ := ih _ _ ht
      exact ⟨false :: w, by simp [hw], rfl⟩
    · obtain ⟨w, hw, rfl⟩ := ih _ _ h
      exact ⟨true :: w, by simp [hw], rfl⟩

end OMA.S_mo_324117_c2

namespace OMA.S_mo_324117_c2

private theorem sep (w v : List Bool) (i : ℕ) :
    i :: run w 1 ≠ run v (i+1) := by
  obtain ⟨_, _, a, t, he, ha⟩ :=
    (spec v.length (i+1) (by omega) _).mp (List.mem_of_getElem? (entry v (i+1)))
  rw [he]
  simp [show i ≠ a by omega]

private theorem uniqueRun (u v : List Bool) (i : ℕ) (hl : u.length = v.length)
    (he : run u i = run v i) : u = v := by
  induction u generalizing v i with
  | nil => cases v <;> simp_all
  | cons b u ih =>
    cases v with
    | nil => simp at hl
    | cons d v =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases b <;> cases d
      · exact congrArg (List.cons false) (ih v 1 hl (List.cons.inj he).2)
      · exact (sep u v i he).elim
      · exact (sep v u i he.symm).elim
      · exact congrArg (List.cons true) (ih v (i+1) hl he)

private theorem memTab (n : ℕ) (c : List ℕ) : c ∈ tab n 1 ↔ c ∈ comps n := by
  rw [spec n 1 (by decide)]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  cases c with
  | nil => have hs := h.2; simp at hs
  | cons a t => exact ⟨a, t, rfl, h.1 a (by simp)⟩

end OMA.S_mo_324117_c2

open OMA.S_mo_324117_c2

theorem OMA.solution : type_of% @OMA.S_mo_324117_c2.main := by
  intro n
  let B := (tab n 1).toFinset
  have hB : (↑B : Set (List ℕ)) = comps n := by
    ext c
    simp [B, memTab]
  have hs : B.sort (· ≤ ·) = tab n 1 :=
    (List.toFinset_sort _ (ordered n 1).nodup).mpr ((ordered n 1).imp le_of_lt)
  have hm : ∀ w ∈ words n, run w 1 ∈ comps n := by
    intro w hw
    change w.length = n at hw
    rw [← memTab, ← hw]
    exact List.mem_of_getElem? (entry w 1)
  have eq : ∀ w ∈ words n, lookup B w = scan B w := by
    intro w hw
    change w.length = n at hw
    unfold lookup scan
    rw [hs, ← hw, entry]
  let C := B.image (List.cons 0)
  have diff : ∀ w ∈ words n, lookup C w ≠ lookup B w := by
    intro w hw
    rw [eq w hw]
    intro e
    have hc : run w 1 ∈ C := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_getElem? e)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hc
    exact lt_irrefl 0 ((hm w hw).1 0 (by rw [← ht]; simp))
  have blind : Ignorant (words n) scan := fun _ _ _ _ => rfl
  have dep : ¬ Ignorant (words n) lookup := by
    intro h
    have hw : List.replicate n false ∈ words n := List.length_replicate
    exact diff _ hw (h _ hw C B)
  refine ⟨⟨hm, ?_, ?_⟩, blind, dep, B, hB, eq, ⟨C, ?_, diff⟩, ?_⟩
  · intro u hu v hv he
    exact uniqueRun u v 1 (Eq.trans (show u.length = n from hu)
      (show v.length = n from hv).symm) he
  · intro c hc
    exact covers n 1 c ((memTab n c).mpr hc)
  · exact Finset.card_image_of_injective B (fun _ _ h => (List.cons.inj h).2)
  · rintro ⟨P, hP⟩
    apply dep
    apply (hP lookup).mp
    have e : (fun w : ↥(words n) => lookup B w.val) =
        (fun w : ↥(words n) => scan B w.val) := funext fun w => eq _ w.property
    rw [e]
    exact (hP scan).mpr blind
