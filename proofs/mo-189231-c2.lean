import OMAStatements.S_mo_189231_c2

namespace OMA.S_mo_189231_c2
open Term Relation
variable {X Y : ℕ → ℕ} {a b c : Term}

private theorem same (t : Term) : Step X t t := by
  induction t with
  | k => exact .k
  | s => exact .s
  | ask => exact .ask
  | num n => exact .num n
  | ap _ _ i j => exact .ap i j

/- Complete development of the redexes present in the input. -/
private def dev (X : ℕ → ℕ) : Term → Term
  | ap (ap k a) _ => dev X a
  | ap (ap (ap s a) b) c =>
    ap (ap (dev X a) (dev X c)) (ap (dev X b) (dev X c))
  | ap ask (num n) => num (X n)
  | ap a b => ap (dev X a) (dev X b)
  | t => t

private theorem triangle (h : Step X a b) : Step X b (dev X a) := by
  induction h with
  | k => exact .k
  | s => exact .s
  | ask => exact .ask
  | num n => exact .num n
  | K _ i => exact i
  | S _ _ _ i j l => exact .ap (.ap i l) (.ap j l)
  | query n => exact .num _
  | ap ha hb i j =>
    rw [dev.eq_def]
    split
    all_goals rename_i heq
    all_goals first | exact (heq _ _ rfl).elim | cases heq
    · cases ha with
      | ap hk hx =>
        cases hk
        cases i with
        | ap _ ix => exact .K ix
    · cases ha with
      | ap hs hy =>
        cases hs with
        | ap hs hx =>
          cases hs
          cases i with
          | ap is' iy =>
            cases is' with
            | ap _ ix => exact .S ix iy j
    · cases ha
      cases hb
      exact .query _
    · exact .ap i j

private abbrev Red (X : ℕ → ℕ) := ReflTransGen (Step X)

private def conv (X : ℕ → ℕ) : Setoid Term where
  r := Join (Red X)
  iseqv := equivalence_join_reflTransGen fun a _ _ h g =>
    ⟨dev X a, .single (triangle h), .single (triangle g)⟩

private theorem redApp {d : Term} (h : Red X a b) (g : Red X c d) :
    Red X (ap a c) (ap b d) := by
  apply ReflTransGen.trans (b := ap b c)
  · exact ReflTransGen.lift (p := Step X) (fun t => ap t c)
      (fun _ _ e => Step.ap e (same c)) _ _ h
  · exact ReflTransGen.lift (p := Step X) (ap b)
      (fun _ _ e => Step.ap (same b) e) _ _ g

private abbrev cls (X : ℕ → ℕ) := Quotient.mk (conv X)

private def act (X : ℕ → ℕ) : Quotient (conv X) → Quotient (conv X) → Quotient (conv X) :=
  Quotient.lift₂ (fun a b => cls X (ap a b)) (by
    rintro a b c d ⟨u, ha, hc⟩ ⟨v, hb, hd⟩
    exact Quotient.sound (s := conv X) ⟨ap u v, redApp ha hb, redApp hc hd⟩)

private theorem eqStep (h : Step X a b) : cls X a = cls X b :=
  Quotient.sound (s := conv X) ⟨b, .single h, .refl⟩

private theorem normal {n : ℕ} (h : Red X (num n) a) : a = num n := by
  induction h with
  | refl => rfl
  | tail _ e ih => subst_vars; cases e; rfl

private def model (X : ℕ → ℕ) : Model X where
  A := Quotient (conv X)
  countable := (show Function.Surjective (cls X) from Quotient.mk_surjective).countable
  app := act X
  val := cls X
  onto := Quotient.mk_surjective
  exactEq _ _ := ⟨Quotient.exact, Quotient.sound (s := conv X)⟩
  applyTerm _ _ := rfl
  lawK := by
    rintro ⟨a⟩ ⟨b⟩
    exact eqStep (X := X) (.K (b := b) (same a))
  lawS := by
    rintro ⟨a⟩ ⟨b⟩ ⟨c⟩
    exact eqStep (X := X) (.S (same a) (same b) (same c))
  distinct := by
    intro n m h
    obtain ⟨u, h₁, h₂⟩ := Quotient.exact (s := conv X) h
    exact Term.num.inj ((normal h₁).symm.trans (normal h₂))
  read n := eqStep (X := X) (.query n)

private theorem pureStep (h : Step X a b) (p : PureTerm a) :
    PureTerm b ∧ Step Y a b := by
  induction h with
  | k => exact ⟨.k, .k⟩
  | s => exact ⟨.s, .s⟩
  | num n => exact ⟨.num n, .num n⟩
  | ask => cases p
  | query n =>
    cases p with
    | ap q _ => cases q
  | ap _ _ i j =>
    cases p with
    | ap x y => exact ⟨.ap (i x).1 (j y).1, .ap (i x).2 (j y).2⟩
  | K _ i =>
    cases p with
    | ap q _ =>
      cases q with
      | ap _ x => exact ⟨(i x).1, .K (i x).2⟩
  | S _ _ _ i j l =>
    cases p with
    | ap q z =>
      cases q with
      | ap r y =>
        cases r with
        | ap _ x =>
          exact ⟨.ap (.ap (i x).1 (l z).1) (.ap (j y).1 (l z).1),
            .S (i x).2 (j y).2 (l z).2⟩

private theorem pureRed (h : Red X a b) (p : PureTerm a) : PureTerm b ∧ Red Y a b := by
  induction h with
  | refl => exact ⟨p, .refl⟩
  | tail _ e ih =>
    obtain ⟨q, g⟩ := pureStep (Y := Y) e ih.1
    exact ⟨q, ih.2.tail g⟩

private theorem transfer (p : PureTerm a) (q : PureTerm b)
    (h : (model X).val a = (model X).val b) :
    (model Y).val a = (model Y).val b := by
  obtain ⟨u, l, r⟩ := ((model X).exactEq a b).mp h
  exact ((model Y).exactEq a b).mpr
    ⟨u, (pureRed (Y := Y) l p).2, (pureRed (Y := Y) r q).2⟩

private theorem diagonal (M : Model X) : ∃ Y, ¬ ∃ a, Represents M a Y := by
  classical
  let : Countable M.A := M.countable
  let : Nonempty M.A := ⟨M.val k⟩
  obtain ⟨e, he⟩ := exists_surjective_nat M.A
  let test := fun n => M.app (e n) (M.val (num n)) = M.val (num 0)
  refine ⟨fun n => if test n then 1 else 0, ?_⟩
  rintro ⟨a, h⟩
  obtain ⟨n, rfl⟩ := he a
  specialize h n
  dsimp only at h
  by_cases p : test n
  · rw [if_pos p] at h
    exact Nat.zero_ne_one (M.distinct (Eq.trans (Eq.symm p) h))
  · rw [if_neg p] at h
    exact p h

end OMA.S_mo_189231_c2

open OMA.S_mo_189231_c2 OMA.S_mo_189231_c2.Term

theorem OMA.solution : type_of% @OMA.S_mo_189231_c2.main := by
  refine ⟨model, fun X Y a b p q => ⟨transfer p q, transfer p q⟩, ?_⟩
  intro X
  obtain ⟨Y, h⟩ := diagonal (model X)
  refine ⟨Y, h, (model Y).read, ?_⟩
  rintro ⟨t, p, g⟩
  apply h
  refine ⟨(model X).val t, ?_⟩
  intro n
  rw [← (model X).applyTerm]
  apply transfer (X := Y) (.ap p (.num n)) (.num (Y n))
  rw [(model Y).applyTerm]
  exact g n
