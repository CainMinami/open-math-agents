import OMAStatements.S_mo_415228_c2
namespace OMA.S_mo_415228_c2
open Primrec
abbrev S (k : ℕ) {X : Type} [Primcodable X] (p : X → Prop) :=
  level (fun p => ∃ y, p y) k p
abbrev U (k : ℕ) {X : Type} [Primcodable X] (p : X → Prop) :=
  level (fun p => ∃! y, p y) k p
variable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}
  {P Q : α → Prop}

omit [Primcodable α] in
lemma changeP {F : (α → Prop) → Prop} (h : F P) (e : ∀ x, Q x ↔ P x) : F Q :=
  (show P = Q from funext fun x => propext (e x).symm) ▸ h

lemma pull (h : S n P) {f : β → α} (hf : Primrec f) : S n (fun x => P (f x)) := by
  induction n generalizing α β with
  | zero => exact PrimrecPred.comp h hf
  | succ n ih =>
    obtain ⟨R,hR,e⟩ := h
    exact ⟨_,ih hR ((hf.comp fst).pair snd),fun x => e (f x)⟩

lemma dualUp (h : S n P) : S (n+1) (fun x => ¬ P x) :=
  ⟨_,pull h fst,fun _ => ⟨fun a => ⟨0,a⟩,fun ⟨_,a⟩ => a⟩⟩

lemma up (h : S n P) : S (n+1) P := by
  induction n generalizing α with
  | zero => exact changeP (dualUp (n := 0) (PrimrecPred.not h)) (by simp)
  | succ n ih =>
    obtain ⟨R,hR,e⟩ := h
    exact ⟨R,ih hR,e⟩

lemma base (n : ℕ) (h : PrimrecPred P) : S n P := by
  induction n with
  | zero => exact h
  | succ _ ih => exact up ih

lemma both (h : S n P) (k : S n Q) :
    S n (fun x => P x ∧ Q x) ∧ S n (fun x => P x ∨ Q x) := by
  induction n generalizing α with
  | zero => exact ⟨PrimrecPred.and h k, PrimrecPred.or h k⟩
  | succ n ih =>
    obtain ⟨A,a,e⟩ := h
    obtain ⟨B,b,d⟩ := k
    have t := ih (pull a (fst.pair (fst.comp (unpair.comp snd))))
      (pull b (fst.pair (snd.comp (unpair.comp snd))))
    constructor
    · refine ⟨_,t.2,fun x => ?_⟩
      simp only [e,d]
      constructor
      · rintro ⟨⟨i,u⟩,j,v⟩
        exact ⟨Nat.pair i j,by simpa using not_or_intro u v⟩
      · intro ⟨z,u⟩
        exact ⟨⟨_,fun p => u (.inl p)⟩,⟨_,fun p => u (.inr p)⟩⟩
    · refine ⟨_,t.1,fun x => ?_⟩
      simp only [e,d]
      constructor
      · rintro (⟨i,u⟩|⟨j,v⟩)
        · exact ⟨Nat.pair i 0,by simp [u]⟩
        · exact ⟨Nat.pair 0 j,by simp [v]⟩
      · intro ⟨z,u⟩
        by_cases p : A (x,z.unpair.1)
        · exact .inr ⟨_,fun q => u ⟨p,q⟩⟩
        · exact .inl ⟨_,p⟩

lemma project {R : α × ℕ → Prop} (h : S (n+1) R) :
    S (n+1) (fun x => ∃ y, R (x,y)) := by
  obtain ⟨A,a,e⟩ := h
  refine ⟨_,pull a ((fst.pair (fst.comp (unpair.comp snd))).pair
    (snd.comp (unpair.comp snd))),fun x => ?_⟩
  constructor
  · intro ⟨i,u⟩
    obtain ⟨j,v⟩ := (e _).mp u
    exact ⟨Nat.pair i j,by simpa using v⟩
  · intro ⟨z,u⟩
    exact ⟨z.unpair.1,(e _).mpr ⟨_,u⟩⟩

lemma boundedEx {R : α × ℕ → Prop} (h : S n R) {f : α → ℕ} (hf : Primrec f) :
    S n (fun x => ∃ i < f x, R (x,i)) := by
  cases n with
  | zero =>
    have t : PrimrecRel (fun i x => R (x,i)) := PrimrecPred.comp h (snd.pair fst)
    exact (t.exists_mem_list.comp (list_range.comp hf) Primrec.id).of_eq (by simp)
  | succ n => exact project (both (base _ (nat_lt.comp snd (hf.comp fst))) h).1

def readAt (k i : ℕ) := ((Encodable.decode (α := List ℕ) k).getD [])[i]?.getD 0

lemma boundedAll {R : α × ℕ → Prop} (h : S n R) {f : α → ℕ} (hf : Primrec f) :
    S n (fun x => ∀ i < f x, R (x,i)) := by
  cases n with
  | zero =>
    have t : PrimrecRel (fun i x => R (x,i)) := PrimrecPred.comp h (snd.pair fst)
    exact (t.forall_mem_list.comp (list_range.comp hf) Primrec.id).of_eq (by simp)
  | succ n =>
    obtain ⟨A,a,e⟩ := h
    have g : Primrec₂ readAt :=
      Primrec.to₂ <| option_getD.comp (list_getElem?.comp
        (option_getD.comp (Primrec.decode.comp fst) (const [])) snd) (const 0)
    have b : S n (fun z : (α × ℕ) × ℕ => A ((z.1.1,z.2), readAt z.1.2 z.2)) :=
      pull a (((fst.comp fst).pair snd).pair (g.comp (snd.comp fst) snd))
    refine ⟨_,boundedEx b (hf.comp fst),fun x => ?_⟩
    constructor
    · intro u
      have v : ∀ i : Fin (f x), ∃ y, ¬ A ((x,i.val),y) :=
        fun i => (e _).mp (u _ i.isLt)
      choose w hw using v
      refine ⟨Encodable.encode (List.ofFn w),?_⟩
      rintro ⟨i,hi,p⟩
      exact hw ⟨i,hi⟩ (by simpa [readAt,List.getElem?_ofFn,hi] using p)
    · intro ⟨k,u⟩ i hi
      exact (e _).mpr ⟨readAt k i,fun p => u ⟨i,hi,p⟩⟩



-- Certificates for the failure of all smaller candidates are themselves
-- unique by induction at the preceding level.
lemma normalize (h : S (n+1) P) : ∃ R : α × ℕ → Prop, S n R ∧
    (∀ x, P x ↔ ∃ i, ¬ R (x,i)) ∧
    ∀ x i j, ¬ R (x,i) → ¬ R (x,j) → i = j := by
  classical
  induction n generalizing α with
  | zero =>
    obtain ⟨A,a,e⟩ := h
    have b : S 0 (fun z : α × ℕ => ∀ i < z.2, A (z.1,i)) :=
      boundedAll (pull a ((fst.comp fst).pair snd)) snd
    refine ⟨_,PrimrecPred.or a (PrimrecPred.not b),?_,?_⟩
    · intro x
      rw [e]
      constructor
      · intro v
        exact ⟨Nat.find v,not_or_intro (Nat.find_spec v)
          (not_not.mpr fun i hi => not_not.mp (Nat.find_min v hi))⟩
      · exact fun ⟨k,hk⟩ => ⟨k,fun p => hk (.inl p)⟩
    · intro x i j hi hj
      simp only [not_or,not_not] at hi hj
      exact le_antisymm (le_of_not_gt fun l => hj.1 (hi.2 _ l))
        (le_of_not_gt fun l => hi.1 (hj.2 _ l))
  | succ n ih =>
    obtain ⟨A,a,e⟩ := h
    have earlier : S (n+1) (fun z : α × ℕ => ∀ i < z.2, A (z.1,i)) :=
      boundedAll (pull a ((fst.comp fst).pair snd)) snd
    obtain ⟨C,c,d,u⟩ := ih earlier
    let R := fun z : α × ℕ => A (z.1,z.2.unpair.1) ∨ C ((z.1,z.2.unpair.1),z.2.unpair.2)
    have r : S (n+1) R := (both (pull a (fst.pair (fst.comp (unpair.comp snd))))
      (pull (up c) ((fst.pair (fst.comp (unpair.comp snd))).pair (snd.comp (unpair.comp snd))))).2
    refine ⟨R,r,?_,?_⟩
    · intro x
      rw [e]
      constructor
      · intro v
        let i := Nat.find v
        have p : ¬ A (x,i) := Nat.find_spec v
        have q : ∀ j < i, A (x,j) := fun j hj => not_not.mp (Nat.find_min v hj)
        obtain ⟨k,hk⟩ := (d (x,i)).mp q
        exact ⟨Nat.pair i k,by simp [R,p,hk]⟩
      · exact fun ⟨k,hk⟩ => ⟨_,fun p => hk (.inl p)⟩
    · intro x i j hi hj
      obtain ⟨pi,qi⟩ := not_or.mp hi
      obtain ⟨pj,qj⟩ := not_or.mp hj
      have eq : i.unpair.1 = j.unpair.1 := by
        rcases lt_trichotomy i.unpair.1 j.unpair.1 with l|l|l
        · exact (pi ((d _).mpr ⟨_,qj⟩ _ l)).elim
        · exact l
        · exact (pj ((d _).mpr ⟨_,qi⟩ _ l)).elim
      change ¬ C ((x,i.unpair.1),i.unpair.2) at qi
      rw [eq] at qi
      have eq' := u _ _ _ qi qj
      simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2)
        (show i.unpair = j.unpair from Prod.ext eq eq')

def diffClass (n : ℕ) (P : α → Prop) :=
  ∃ A B : α → Prop, S n A ∧ S n B ∧ ∀ x, P x ↔ A x ∧ ¬ B x

lemma single (h : S n P) : diffClass n P :=
  ⟨P,fun _ => False,h,base n ((Primrec.eq.comp (const (0:ℕ)) (const 1)).of_eq
    (by simp)),by simp⟩

lemma lower (h : diffClass n P) : U n P := by
  induction n generalizing α with
  | zero =>
    obtain ⟨A,B,a,b,e⟩ := h
    exact PrimrecPred.of_eq (PrimrecPred.and a (PrimrecPred.not b)) fun x => (e x).symm
  | succ n ih =>
    obtain ⟨A,B,a,b,e⟩ := h
    obtain ⟨R,r,d,u⟩ := normalize a
    obtain ⟨T,t,f⟩ := b
    -- Tag zero selects the unique A-certificate. Each B-witness gives
    -- at least two extra candidates, with tags one and two.
    let F := fun z : α × ℕ => (z.2.unpair.1 = 0 ∧ R (z.1,z.2.unpair.2)) ∨
      (z.2.unpair.1 ≠ 0 ∧ T (z.1,z.2.unpair.2))
    have g : PrimrecPred (fun z : α × ℕ => z.2.unpair.1 = 0) :=
      Primrec.eq.comp (fst.comp (unpair.comp snd)) (const 0)
    have m : S n F := (both
      (both (base n g) (pull r (fst.pair (snd.comp (unpair.comp snd))))).1
      (both (base n g.not) (pull t (fst.pair (snd.comp (unpair.comp snd))))).1).2
    refine ⟨F,ih (single m),fun x => ?_⟩
    rw [e,d,f]
    constructor
    · rintro ⟨⟨i,p⟩,q⟩
      refine ⟨Nat.pair 0 i,by simp [F,p],fun j hj => ?_⟩
      have z : j.unpair.1 = 0 := by
        by_contra ne
        exact q ⟨j.unpair.2,fun v => hj (.inr ⟨ne,v⟩)⟩
      have w := u x j.unpair.2 i (fun v => hj (.inl ⟨z,v⟩)) p
      rw [← z,← w,Nat.pair_unpair]
    · intro v
      have q : ¬ ∃ j, ¬ T (x,j) := by
        intro ⟨j,p⟩
        have bad := v.unique (y₁ := Nat.pair 1 j) (y₂ := Nat.pair 2 j)
          (by simp [F,p]) (by simp [F,p])
        have := congrArg (fun k => (Nat.unpair k).1) bad
        simp at this
      obtain ⟨j,hj,_⟩ := v
      refine ⟨⟨j.unpair.2,fun p => hj ?_⟩,q⟩
      by_cases z : j.unpair.1 = 0
      · exact .inl ⟨z,p⟩
      · exact .inr ⟨z,not_not.mp fun v => q ⟨_,v⟩⟩

lemma upper (h : U n P) : diffClass n P := by
  induction n generalizing α with
  | zero => exact single (n := 0) h
  | succ n ih =>
    obtain ⟨R,r,e⟩ := h
    obtain ⟨A,B,a,b,d⟩ := ih r
    have t : S (n+1) (fun z => ¬ R z) :=
      changeP (both (dualUp a) (up b)).2 (by intro z; rw [d]; tauto)
    have ne : S (n+1) (fun z : (α × ℕ) × ℕ => z.1.2 ≠ z.2) :=
      base _ (Primrec.eq.comp (snd.comp fst) snd).not
    have two := project (project (both (both (pull t fst)
      (pull t ((fst.comp fst).pair snd))).1 ne).1)
    refine ⟨_,_,project t,two,fun x => ?_⟩
    rw [e]
    constructor
    · intro v
      exact ⟨v.exists,fun ⟨i,j,⟨p,q⟩,ne'⟩ => ne' (v.unique p q)⟩
    · rintro ⟨⟨i,p⟩,q⟩
      exact ⟨i,p,fun j v => by_contra fun ne' => q ⟨j,i,⟨v,p⟩,ne'⟩⟩


open Nat.Partrec Nat.Partrec.Code Denumerable Encodable

-- A universal relation at every positive classical level.
lemma universal (n : ℕ) : ∃ V : ℕ × ℕ → Prop, S (n+1) V ∧
    ∀ P : ℕ → Prop, S (n+1) P → ∃ e, ∀ x, P x ↔ V (e,x) := by
  classical
  induction n with
  | zero =>
    let V := fun z : ℕ × ℕ => (eval (ofNat Code z.1) z.2).Dom
    refine ⟨V,?_,?_⟩
    · have g : Primrec (fun z : (ℕ × ℕ) × ℕ =>
          evaln z.2.unpair.1 (ofNat Code z.1.1) z.1.2) :=
        primrec_evaln.comp (((fst.comp (unpair.comp snd)).pair
          ((Primrec.ofNat Code).comp (fst.comp fst))).pair (snd.comp fst))
      refine ⟨_,(Primrec.eq.comp g (option_some.comp (snd.comp (unpair.comp snd)))).not,
        fun z => ?_⟩
      simp only [V,Part.dom_iff_mem,evaln_complete,not_not]
      constructor
      · intro ⟨i,j,p⟩
        exact ⟨Nat.pair j i,by simpa using p⟩
      · intro ⟨k,p⟩
        exact ⟨k.unpair.2,k.unpair.1,p⟩
    · intro P h
      obtain ⟨R,r,d⟩ := h
      let f := fun x y : ℕ => Part.some (decide (¬ R (x,y)))
      have hf : Partrec₂ f := (PrimrecPred.not r).decide.to_comp
      obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfind hf))
      refine ⟨encode c,fun x => ?_⟩
      simp only [V,ofNat_encode,hc,d x]
      rw [Nat.rfind_dom (p := f x)]
      simp [f]
  | succ n ih =>
    obtain ⟨V,v,u⟩ := ih
    refine ⟨fun z => ∃ y, ¬ V (z.1,Nat.pair z.2 y),
      ⟨_,pull v ((fst.comp fst).pair (Primrec₂.natPair.comp (snd.comp fst) snd)),
        fun _ => Iff.rfl⟩,?_⟩
    intro P h
    obtain ⟨R,r,d⟩ := h
    obtain ⟨k,t⟩ := u _ (pull r unpair)
    refine ⟨k,fun x => ?_⟩
    rw [d]
    exact exists_congr fun y => not_congr (by simpa using t (Nat.pair x y))


lemma within {P : ℕ → Prop} (h : diffClass n P) : P ∈ delta (n+1) := by
  obtain ⟨A,B,a,b,e⟩ := h
  exact ⟨changeP (both (up a) (dualUp b)).1 e,
    changeP (both (dualUp a) (up b)).2 (by intro x; rw [e]; tauto)⟩

lemma strict (n : ℕ) :
    delta n ⊂ uniqueClass (n+1) ∧ uniqueClass (n+1) ⊂ delta (n+2) := by
  obtain ⟨V,v,u⟩ := universal n
  constructor
  · constructor
    · intro P h
      exact lower (single (up h.1))
    · intro sub
      let D := fun x => V (x,x)
      have d : S (n+1) D := pull v (Primrec.id.pair Primrec.id)
      have a : D ∈ delta n := sub (show D ∈ uniqueClass (n+1) from lower (single d))
      obtain ⟨k,e⟩ := u _ (up a.2)
      exact (iff_not_self (e k).symm)
  · constructor
    · intro P h
      exact within (upper h)
    · intro sub
      let D := fun x : ℕ => V (x.unpair.1,x) ∧ ¬ V (x.unpair.2,x)
      have d : diffClass (n+1) D :=
        ⟨_,_,pull v ((fst.comp unpair).pair Primrec.id),
          pull v ((snd.comp unpair).pair Primrec.id),fun _ => Iff.rfl⟩
      have m := within d
      have a : (fun x => ¬ D x) ∈ delta (n+2) :=
        ⟨m.2,changeP m.1 (by simp)⟩
      obtain ⟨A,B,ha,hb,e⟩ := upper (P := fun x => ¬ D x) (n := n+1) (sub a)
      obtain ⟨i,p⟩ := u _ ha
      obtain ⟨j,q⟩ := u _ hb
      have bad : ¬ D (Nat.pair i j) ↔ D (Nat.pair i j) := by
        simpa only [D,Nat.unpair_pair,p,q] using e (Nat.pair i j)
      exact iff_not_self bad.symm

end OMA.S_mo_415228_c2

open OMA.S_mo_415228_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415228_c2.main := by
  intro n
  exact ⟨fun _ => ⟨upper,lower⟩,strict n⟩

