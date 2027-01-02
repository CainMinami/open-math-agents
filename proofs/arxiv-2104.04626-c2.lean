import OMAStatements.S_arxiv_2104_04626_c2

open OMA.S_arxiv_2104_04626_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_04626_c2.main := by
  classical
  have wf {V : Type} {E : V → V → Prop} (hr : ¬ HasRay E) :
      WellFounded (fun a b => E b a) := by
    refine ⟨fun v => ?_⟩
    by_contra hv
    have step (a : {a : V // ¬ Acc (fun x y => E y x) a}) :
        ∃ b : {b : V // ¬ Acc (fun x y => E y x) b}, E a.val b.val := by
      by_contra hn
      apply a.property
      refine Acc.intro a.val (fun b hb => ?_)
      by_contra hnb
      exact hn ⟨⟨b, hnb⟩, hb⟩
    let p : ℕ → {a : V // ¬ Acc (fun x y => E y x) a} :=
      Nat.rec ⟨v, hv⟩ (fun _ a => Classical.choose (step a))
    exact hr ⟨fun n => (p n).val, fun n => Classical.choose_spec (step (p n))⟩
  have fixed (V : Type) (E : V → V → Prop) (hr : ¬ HasRay E)
      (f : (V → Bool) → V → Bool) (hf : Respects E f) : ∃! x, f x = x := by
    let rule (v : V) (h : ∀ w, E v w → Bool) : Bool :=
      f (fun w => if hw : E v w then h w hw else false) v
    let x : V → Bool := (wf hr).fix rule
    have hx : f x = x := by
      funext v
      change f x v = (wf hr).fix rule v
      rw [WellFounded.fix_eq]
      apply hf
      intro w hw
      simp only [dif_pos hw]
      rfl
    refine ⟨x, hx, fun y hy => ?_⟩
    funext v
    induction v using (wf hr).induction with
    | h v ih =>
      calc
        y v = f y v := (congrFun hy v).symm
        _ = f x v := hf v y x ih
        _ = x v := congrFun hx v
  have danger {V : Type} {E : V → V → Prop}
      (ht : ∀ a b c, E a b → E b c → E a c) (hr : HasRay E) :
      Dangerous E := by
    obtain ⟨p, hp⟩ := hr
    let f (x : V → Bool) (v : V) : Bool :=
      if ∀ w ∈ Set.range p, E v w → x w = false then true else false
    refine ⟨f, ?_, ?_⟩
    · intro v x y he
      have eqv : (∀ w ∈ Set.range p, E v w → x w = false) ↔
          (∀ w ∈ Set.range p, E v w → y w = false) := by
        constructor
        · intro h w hw hew
          exact (he w hew).symm.trans (h w hw hew)
        · intro h w hw hew
          exact (he w hew).trans (h w hw hew)
      simp only [f, eqv]
    · intro x hx
      have characterize (v : V) :
          x v = true ↔ ∀ w ∈ Set.range p, E v w → x w = false := by
        rw [← congrFun hx v]
        by_cases h : ∀ w ∈ Set.range p, E v w → x w = false <;> simp [f, h]
      have zeros (n : ℕ) : x (p n) = false := by
        cases h : x (p n) with
        | false => rfl
        | true =>
          have hall := (characterize (p n)).mp h
          have hn := hall (p (n + 1)) ⟨n + 1, rfl⟩ (hp n)
          have hn' := (characterize (p (n + 1))).mpr
            (fun w hw he => hall w hw (ht _ _ _ (hp n) he))
          rw [hn] at hn'
          contradiction
      have hone := (characterize (p 0)).mpr (by
        rintro w ⟨n, rfl⟩ _
        exact zeros n)
      rw [zeros 0] at hone
      contradiction
  refine ⟨?_, fixed, ?_, danger (fun _ _ _ => Nat.lt_trans) ⟨id, Nat.lt_succ_self⟩⟩
  · intro V E ht
    refine ⟨fun hd => ?_, danger ht⟩
    by_contra hr
    obtain ⟨f, hf, hn⟩ := hd
    obtain ⟨x, hx, _⟩ := fixed V E hr f hf
    exact hn x hx
  · intro V W E D i hi he ht hr
    obtain ⟨f, hf, hn⟩ := danger ht hr
    let g (x : V → Bool) (v : V) : Bool :=
      if h : ∃ w, i w = v then f (x ∘ i) (Classical.choose h) else false
    have eval (x : V → Bool) (w : W) : g x (i w) = f (x ∘ i) w := by
      have h : ∃ a, i a = i w := ⟨w, rfl⟩
      exact (dif_pos h).trans (congrArg (f (x ∘ i)) (hi (Classical.choose_spec h)))
    refine ⟨g, ?_, ?_⟩
    · intro v x y hxy
      by_cases h : ∃ w, i w = v
      · obtain ⟨w, rfl⟩ := h
        rw [eval, eval]
        exact hf w _ _ (fun a ha => hxy (i a) (he w a ha))
      · simp [g, h]
    · intro x hx
      apply hn (x ∘ i)
      funext w
      exact (eval x w).symm.trans (congrFun hx (i w))
