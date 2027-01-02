import OMAStatements.S_mo_360793_c2

open OMA.S_mo_360793_c2

private theorem cut_spec {α : Type} (xs p t : List α) :
    (p, t) ∈ cuts xs ↔ p ++ t = xs := by
  induction xs generalizing p with
  | nil => simp [cuts]
  | cons a xs ih =>
    cases p with
    | nil => simp [cuts]
    | cons b bs => simp [cuts, ih, and_comm, eq_comm]

private theorem guard_spec (b : Bool) :
    (∃ u, u ∈ (guard (b = true) : List Unit)) ↔ b = true := by
  cases b <;> decide

private theorem recover (f : Wire → Wire) (xs : List Wire) (w : Wire) (hw : w ∈ xs) :
    substWire xs (xs.map f) w = f w := by
  induction xs with
  | nil => simp at hw
  | cons a xs ih =>
    by_cases h : w = a
    · subst w
      simp [substWire]
    · have ht := ih ((List.mem_cons.mp hw).resolve_left h)
      simpa [substWire, List.lookup_cons, show (w == a) = false from beq_eq_false_iff_ne.mpr h] using ht

private theorem born_map (f : Wire → Wire) (vs : List Vertex) :
    born (vs.map (relabel f)) = (born vs).map f := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [born, relabel] at ih ⊢; exact ih

private theorem port_spec {s : Signature} {a : Net} (ha : valid s a = true)
    (i : List Wire) (m : List Vertex) (o : List Wire) :
    MatchPorts a i m o ↔ fits a i m = true ∧ boundary a i m = o := by
  simp only [fits, boundary, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc,f,rfl,rfl,rfl⟩
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hp := ha.1.1.2
    rw [born_map, ← List.map_append]
    let src := a.dom ++ born a.nodes
    let r := substWire src (src.map f)
    have he (w : Wire) (hw : w ∈ src) : r w = f w := recover f src w hw
    refine ⟨⟨⟨hc, List.map_congr_left fun w hw => he w (List.mem_append_left _ hw)⟩,
      List.map_congr_left ?_⟩, List.map_congr_left ?_⟩
    · intro v hv
      have hin : v.ins.map r = v.ins.map f := by
        apply List.map_congr_left
        intro w hw
        exact he w (hp.mem_iff.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hw⟩)))
      have hout : v.outs.map r = v.outs.map f := by
        apply List.map_congr_left
        intro w hw
        exact he w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hw⟩))
      change relabel r v = relabel f v
      simp only [relabel, hin, hout]
    · intro w hw
      exact he w (hp.mem_iff.mpr (List.mem_append_right _ hw))
  · rintro ⟨⟨⟨hc,hi⟩,hm⟩,ho⟩
    exact ⟨hc,_,hi,hm,ho⟩

private theorem rule_ok {s : Signature} {e : Rules}
    (he : ∀ q ∈ e, parallel s q.1 q.2 = true) {a b : Net}
    (hq : (a,b) ∈ oriented e) : parallel s a b = true := by
  rcases List.mem_append.mp hq with h | h
  · exact he _ h
  · obtain ⟨⟨c,d⟩,hcd,hs⟩ := List.mem_map.mp h
    change (d,c) = (a,b) at hs
    cases hs
    have h' := he _ hcd
    simp [parallel] at h' ⊢
    exact ⟨⟨⟨h'.1.1.2,h'.1.1.1⟩,h'.1.2.symm⟩,h'.2.symm⟩

private theorem moves_spec (s : Signature) (e : Rules)
    (he : ∀ q ∈ e, parallel s q.1 q.2 = true) (x y : Net) :
    y ∈ moves s e x ↔ Step s e x y := by
  simp [moves, bind, pure, guard_spec, cut_spec]
  constructor
  · rintro ⟨a,b,hq,hpar,p,m,t,hv,hok,i,⟨d,hw⟩,hfit,hy⟩
    simp only [parallel, Bool.and_eq_true] at hpar
    exact ⟨(a,b), hq, p, m, t, i, d, boundary a i m, by simpa [List.append_assoc] using hv,
      by simpa [List.append_assoc] using hok, hw,
      (port_spec hpar.1.1.1 i m _).mpr ⟨hfit,rfl⟩, hy⟩
  · rintro ⟨⟨a,b⟩,hq,p,m,t,i,d,o,hv,hok,hw,hmatch,hy⟩
    have hpar := rule_ok he hq
    refine ⟨a,b,hq,hpar,p,m,t,by simpa [List.append_assoc] using hv,
      by simpa [List.append_assoc] using hok,i,⟨d,hw⟩,?_⟩
    simp only [parallel, Bool.and_eq_true] at hpar
    obtain ⟨hfit,ho⟩ := (port_spec hpar.1.1.1 i m o).mp hmatch
    subst o
    exact ⟨hfit,hy⟩

private theorem same_spec {s : Signature} {y : Net} (hy : valid s y = true) (x : Net) :
    same x y = true ↔ Iso x y := by
  simp [same, Iso, port_spec hy]

theorem OMA.solution : type_of% @OMA.S_mo_360793_c2.main := by
  intro s e x goal hx he n
  simp only [parallel, Bool.and_eq_true] at hx
  have hg := hx.1.1.2
  clear hx
  induction n generalizing x with
  | zero =>
    intro path
    cases path <;> simp [search, Trace, same_spec hg]
  | succ n ih =>
    intro path
    cases path <;> simp [search, Trace, moves_spec s e he, ih, and_assoc, and_left_comm, and_comm]

