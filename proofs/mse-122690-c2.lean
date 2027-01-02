import OMAStatements.S_mse_122690_c2

namespace OMA.S_mse_122690_c2


private abbrev productMachine (a b : Machine) (f : Bool → Bool → Bool) : Machine where
  Q := a.Q × b.Q
  I := Sum a.I b.I
  D := a.D × b.D
  fq := by have := a.fq; have := b.fq; exact inferInstance
  fi := by have := a.fi; have := b.fi; exact inferInstance
  fd := by have := a.fd; have := b.fd; exact inferInstance
  defaultChoice := (a.defaultChoice, b.defaultChoice)
  start := (a.start, b.start)
  next := fun q h d =>
    let r := a.next q.1 (fun i => h (.inl i)) d.1
    let s := b.next q.2 (fun i => h (.inr i)) d.2
    ((r.1, s.1), Sum.elim r.2 s.2)
  accept := fun q => f (a.accept q.1) (b.accept q.2)

private theorem simulate (a b : Machine) (f : Bool → Bool → Bool)
    (x : Bits) (d : ℕ → a.D × b.D) (n : ℕ) :
    (productMachine a b f).run x d n =
      (((a.run x (fun k => (d k).1) n).1, (b.run x (fun k => (d k).2) n).1),
       Sum.elim (a.run x (fun k => (d k).1) n).2 (b.run x (fun k => (d k).2) n).2) := by
  induction n with
  | zero =>
    apply Prod.ext
    · rfl
    · funext i
      change Sum a.I b.I at i
      cases i <;> rfl
  | succ n ih =>
    rw [Machine.run, ih]
    apply Prod.ext
    · rfl
    · funext i
      change Sum a.I b.I at i
      cases i <;> rfl

private theorem combine {L M : Bits → Prop} (hl : NP L) (hm : NP M)
    (f : Bool → Bool → Bool) (R : Prop → Prop → Prop)
    (law : ∀ (U V : Type) (_ : Nonempty U) (_ : Nonempty V)
      (u : U → Bool) (v : V → Bool),
      R (∃ i, u i = true) (∃ j, v j = true) ↔ ∃ i j, f (u i) (v j) = true) :
    NP (fun x => R (L x) (M x)) := by
  obtain ⟨a,p,ha⟩ := hl
  obtain ⟨b,q,hb⟩ := hm
  refine ⟨productMachine a b f, p + q, ?_⟩
  intro x n hn
  rw [Polynomial.eval_add] at hn
  dsimp only
  rw [ha x n (by omega), hb x n (by omega), law _ _
    ⟨fun _ => a.defaultChoice⟩ ⟨fun _ => b.defaultChoice⟩]
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨fun k => (u k, v k), ?_⟩
    rw [simulate]
    exact h
  · rintro ⟨d,h⟩
    rw [simulate] at h
    exact ⟨fun k => (d k).1, fun k => (d k).2, h⟩

private theorem interNP {L M : Bits → Prop} (h : NP L) (k : NP M) :
    NP (fun x => L x ∧ M x) := by
  apply combine h k (· && ·) And
  intro U V _ _ u v
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨⟨i,hi⟩,⟨j,hj⟩⟩ => ⟨i,j,hi,hj⟩,
    fun ⟨i,j,hi,hj⟩ => ⟨⟨i,hi⟩,⟨j,hj⟩⟩⟩

private theorem unionNP {L M : Bits → Prop} (h : NP L) (k : NP M) :
    NP (fun x => L x ∨ M x) := by
  apply combine h k (· || ·) Or
  rintro U V ⟨i⟩ ⟨j⟩ u v
  simp only [Bool.or_eq_true]
  constructor
  · rintro (⟨a,ha⟩ | ⟨b,hb⟩)
    · exact ⟨a,j,.inl ha⟩
    · exact ⟨i,b,.inr hb⟩
  · rintro ⟨a,b,ha | hb⟩
    · exact .inl ⟨a,ha⟩
    · exact .inr ⟨b,hb⟩

end OMA.S_mse_122690_c2

open OMA.S_mse_122690_c2

theorem OMA.solution : type_of% @OMA.S_mse_122690_c2.main := by
  rintro L M ⟨l,nl⟩ ⟨m,nm⟩
  unfold coNP at nl nm
  constructor
  · exact unionNP (interNP l nm) (interNP m nl)
  · unfold coNP
    have e : (fun x => ¬ ((L x ∧ ¬ M x) ∨ (M x ∧ ¬ L x))) =
        (fun x => (L x ∧ M x) ∨ (¬ L x ∧ ¬ M x)) := by
      funext x
      apply propext
      tauto
    dsimp only
    rw [e]
    exact unionNP (interNP l m) (interNP nl nm)
