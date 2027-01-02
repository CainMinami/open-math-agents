import OMAStatements.S_mse_122690_c2
open OMA.S_mse_122690_c2

abbrev P (a b : Machine) (f : Bool → Bool → Bool) : Machine :=
  haveI := a.fq; haveI := b.fq; haveI := a.fi; haveI := b.fi; haveI := a.fd; haveI := b.fd
  { Q := a.Q × b.Q
    I := a.I ⊕ b.I
    D := a.D × b.D
    fq := inferInstance
    fi := inferInstance
    fd := inferInstance
    defaultChoice := (a.defaultChoice, b.defaultChoice)
    start := (a.start, b.start)
    next := fun q h d =>
      let r := a.next q.1 (h ∘ .inl) d.1
      let s := b.next q.2 (h ∘ .inr) d.2
      ((r.1, s.1), Sum.elim r.2 s.2)
    accept := fun q => f (a.accept q.1) (b.accept q.2) }

theorem sim (a b : Machine) (f : Bool → Bool → Bool) (x : Bits) (d : ℕ → a.D × b.D) (n : ℕ) :
    (P a b f).run x d n =
      (((a.run x (fun k => (d k).1) n).1, (b.run x (fun k => (d k).2) n).1),
        Sum.elim (a.run x (fun k => (d k).1) n).2 (b.run x (fun k => (d k).2) n).2) := by
  induction n with
  | zero =>
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl
  | succ n ih =>
    rw [Machine.run, ih]
    apply Prod.ext
    · rfl
    · funext i; cases i <;> rfl

theorem comb {L M : Bits → Prop} (hl : NP L) (hm : NP M) (f : Bool → Bool → Bool)
    (R : Prop → Prop → Prop)
    (law : ∀ {U V : Type} [Nonempty U] [Nonempty V] (u : U → Bool) (v : V → Bool),
      R (∃ i, u i = true) (∃ j, v j = true) ↔ ∃ i j, f (u i) (v j) = true) :
    NP fun x => R (L x) (M x) := by
  obtain ⟨a, p, ha⟩ := hl
  obtain ⟨b, q, hb⟩ := hm
  have : Nonempty (ℕ → a.D) := ⟨fun _ => a.defaultChoice⟩
  have : Nonempty (ℕ → b.D) := ⟨fun _ => b.defaultChoice⟩
  refine ⟨P a b f, p + q, fun x n hn => ?_⟩
  rw [Polynomial.eval_add] at hn
  simp only [ha x n (by omega), hb x n (by omega)]
  rw [law]
  constructor
  · rintro ⟨u, v, h⟩
    exact ⟨fun k => (u k, v k), by rw [sim]; exact h⟩
  · rintro ⟨d, h⟩
    exact ⟨_, _, by rwa [sim] at h⟩

theorem andNP {L M : Bits → Prop} (h : NP L) (k : NP M) : NP fun x => L x ∧ M x :=
  comb h k (· && ·) And fun u v => by simp [Bool.and_eq_true]

theorem orNP {L M : Bits → Prop} (h : NP L) (k : NP M) : NP fun x => L x ∨ M x :=
  comb h k (· || ·) Or fun {U V} ⟨i⟩ ⟨j⟩ u v => by
    simp [Bool.or_eq_true]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨a, j, .inl ha⟩
      · exact ⟨i, b, .inr hb⟩
    · rintro ⟨a, b, ha | hb⟩
      · exact .inl ⟨a, ha⟩
      · exact .inr ⟨b, hb⟩

theorem OMA.solution : type_of% @OMA.S_mse_122690_c2.main := by
  rintro L M ⟨l, nl⟩ ⟨m, nm⟩
  refine ⟨orNP (andNP l nm) (andNP m nl), ?_⟩
  change NP fun x => ¬((L x ∧ ¬M x) ∨ (M x ∧ ¬L x))
  convert orNP (andNP l m) (andNP nl nm) using 1
  ext x
  tauto
