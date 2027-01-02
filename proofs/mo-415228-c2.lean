import OMAStatements.S_mo_415228_c2
namespace OMA.S_mo_415228_c2
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β] {n : ℕ}
  {P Q : α → Prop}
abbrev S (k : ℕ) (p : α → Prop) := level Exists k p

lemma changeP {F : (α → Prop) → Prop} (h : F P) (e : ∀ x, Q x ↔ P x) : F Q :=
  funext (propext <| e ·) ▸ h

lemma pull (h : S n P) {f : β → α} (hf : Primrec f) : S n (fun x => P (f x)) := by
  induction n generalizing α β with
  | zero => exact h.comp hf
  | succ n ih =>
    obtain ⟨R,hR,e⟩ := h
    exact ⟨_,ih hR ((hf.comp fst).pair snd),fun x => e (f x)⟩

lemma dualUp (h : S n P) : S (n+1) (fun x => ¬ P x) :=
  ⟨_,pull h fst,fun _ => (exists_const _).symm⟩

lemma up (h : S n P) : S (n+1) P := by
  induction n generalizing α with
  | zero => exact changeP (dualUp (n := 0) h.not) (by simp)
  | succ n ih =>
    obtain ⟨R,hR,e⟩ := h
    exact ⟨R,ih hR,e⟩

lemma base (n : ℕ) (h : PrimrecPred P) : S n P := by
  induction n; exacts [h,up ‹_›]

lemma project {R : α × ℕ → Prop} (h : S (n+1) R) :
    S (n+1) (fun x => ∃ y, R (x,y)) := by
  obtain ⟨A,a,e⟩ := h
  refine ⟨_,pull a ((fst.pair (fst.comp (unpair.comp snd))).pair
    (snd.comp (unpair.comp snd))),fun x => ?_⟩
  simp only [e]
  exact Prod.exists'.symm.trans Nat.surjective_unpair.exists

lemma both (h : S n P) (k : S n Q) :
    S n (fun x => P x ∧ Q x) ∧ S n (fun x => P x ∨ Q x) := by
  induction n generalizing α with
  | zero => exact ⟨h.and k,h.or k⟩
  | succ n ih =>
    obtain ⟨A,a,e⟩ := h
    obtain ⟨B,b,d⟩ := k
    have t := ih (pull a fst) (pull b ((fst.comp fst).pair snd))
    exact ⟨changeP (project (project (dualUp t.2))) (by simp [e,d]),
      changeP (project (project (dualUp t.1))) (by simp [e,d,imp_iff_not_or,exists_or])⟩

lemma boundedEx {R : α × ℕ → Prop} (h : S n R) {f : α → ℕ} (hf : Primrec f) :
    S n (fun x => ∃ i < f x, R (x,i)) := by
  cases n with
  | zero =>
    have t : PrimrecRel (fun i x => R (x,i)) := h.comp (snd.pair fst)
    exact (t.exists_mem_list.comp (list_range.comp hf) .id).of_eq (by simp)
  | succ n => exact project (both (base _ (nat_lt.comp snd (hf.comp fst))) h).1

lemma boundedAll {R : α × ℕ → Prop} (h : S n R) {f : α → ℕ} (hf : Primrec f) :
    S n (fun x => ∀ i < f x, R (x,i)) := by
  cases n with
  | zero =>
    have t : PrimrecRel (fun i x => R (x,i)) := h.comp (snd.pair fst)
    exact (t.forall_mem_list.comp (list_range.comp hf) .id).of_eq (by simp)
  | succ n =>
    obtain ⟨A,a,e⟩ := h
    have b := pull a (((fst.comp fst).pair snd).pair
      ((list_getD 0).comp ((Primrec.ofNat (List ℕ)).comp (snd.comp fst)) snd))
    refine ⟨_,boundedEx b (hf.comp fst),fun x => ⟨fun u => ?_,
      fun ⟨k,u⟩ i hi => (e _).mpr ⟨_,fun p => u ⟨i,hi,p⟩⟩⟩⟩
    choose w hw using fun i : Fin (f x) => (e _).mp (u _ i.2)
    exact ⟨Encodable.encode (List.ofFn w),fun ⟨i,hi,p⟩ => hw ⟨i,hi⟩ (by simpa [hi] using p)⟩

-- Certificates for the failure of all smaller candidates are themselves
-- unique by induction at the preceding level.
lemma normalize (h : S n P) : ∃ R : α × ℕ → Prop, S (n-1) R ∧
    (∀ x, P x ↔ ∃ i, ¬ R (x,i)) ∧
    ∀ x i j, ¬ R (x,i) → ¬ R (x,j) → i = j := by
  classical
  induction n generalizing α with
  | zero =>
    exact ⟨fun z => ¬ (P z.1 ∧ z.2 = 0),((h.comp fst).and (Primrec.eq.comp snd (const 0))).not,
      by simp,by simp_all⟩
  | succ n ih =>
    obtain ⟨A,a,e⟩ := h
    obtain ⟨C,c,d,u⟩ := ih (boundedAll (pull a ((fst.comp fst).pair snd)) snd :
      S n (fun z : α × ℕ => ∀ i < z.2, A (z.1,i)))
    replace c : S n C := by cases n; exacts [c,up c]
    let R := fun z : α × ℕ => A (z.1,z.2.unpair.1) ∨ C ((z.1,z.2.unpair.1),z.2.unpair.2)
    have r : S n R := (both (pull a (fst.pair (fst.comp (unpair.comp snd))))
      (pull c ((fst.pair (fst.comp (unpair.comp snd))).pair (snd.comp (unpair.comp snd))))).2
    refine ⟨R,r,fun x => (e x).trans ⟨fun v => ?_,fun ⟨k,hk⟩ => ⟨_,fun p => hk (.inl p)⟩⟩,
      fun x i j hi hj => ?_⟩
    · obtain ⟨k,hk⟩ := (d (x,Nat.find v)).mp fun j hj => not_not.mp (Nat.find_min v hj)
      exact ⟨Nat.pair (Nat.find v) k,by simp [R,Nat.find_spec v,hk]⟩
    · obtain ⟨pi,qi⟩ := not_or.mp hi
      obtain ⟨pj,qj⟩ := not_or.mp hj
      have eq : i.unpair.1 = j.unpair.1 := le_antisymm
        (le_of_not_gt fun l => pj ((d _).mpr ⟨_,qi⟩ _ l))
        (le_of_not_gt fun l => pi ((d _).mpr ⟨_,qj⟩ _ l))
      change ¬ C ((x,i.unpair.1),i.unpair.2) at qi
      rw [eq] at qi
      exact Nat.pairEquiv.symm.injective (Prod.ext eq (u _ _ _ qi qj))

def diffClass (n : ℕ) (P : α → Prop) :=
  ∃ A B : α → Prop, S n A ∧ S n B ∧ ∀ x, P x ↔ A x ∧ ¬ B x

lemma single (h : S n P) : diffClass n P :=
  ⟨P,fun _ => False,h,base n ⟨inferInstance,const false⟩,by simp⟩

lemma lower (h : diffClass n P) : level ExistsUnique n P := by
  induction n generalizing α with
  | zero =>
    obtain ⟨A,B,a,b,e⟩ := h
    exact (a.and b.not).of_eq fun x => (e x).symm
  | succ n ih =>
    obtain ⟨A,B,a,b,e⟩ := h
    obtain ⟨R,r,d,u⟩ := normalize a
    obtain ⟨T,t,f⟩ := b
    -- An A-certificate is counted once, with tag zero; each B-witness is counted at least twice.
    let F := fun z : α × ℕ => (z.2.unpair.1 ≠ 0 ∨ R (z.1,z.2.unpair.2)) ∧ T (z.1,z.2.unpair.2)
    have v := fst.pair (snd.comp (unpair.comp (snd (α := α))))
    have m : S n F := (both (both (base n (Primrec.eq.comp (fst.comp (unpair.comp snd)) (const 0)).not)
      (pull r v)).2 (pull t v)).1
    refine ⟨F,ih (single m),fun x => ?_⟩
    rw [e,d,f]
    constructor
    · rintro ⟨⟨i,p⟩,q⟩
      refine ⟨Nat.pair 0 i,by simp [F,p],fun j hj => ?_⟩
      have h := not_or.mp fun h => hj ⟨h,not_not.mp fun v => q ⟨_,v⟩⟩
      rw [← u x _ _ h.2 p,← not_not.mp h.1,Nat.pair_unpair]
    · intro v
      have q : ¬ ∃ j, ¬ T (x,j) := fun ⟨j,p⟩ => by
        simpa using v.unique (y₁ := Nat.pair 0 j) (y₂ := Nat.pair 1 j) (by simp [F,p]) (by simp [F,p])
      obtain ⟨j,hj,-⟩ := v
      exact ⟨⟨_,fun p => hj ⟨.inr p,not_not.mp fun h => q ⟨_,h⟩⟩⟩,q⟩

lemma upper (h : level ExistsUnique n P) : diffClass n P := by
  induction n generalizing α with
  | zero => exact single (n := 0) h
  | succ n ih =>
    obtain ⟨R,r,e⟩ := h
    obtain ⟨A,B,a,b,d⟩ := ih r
    have t : S (n+1) (fun z => ¬ R z) :=
      changeP (both (dualUp a) (up b)).2 (by intro z; rw [d]; tauto)
    refine ⟨_,_,project t,project (project (both (both (pull t fst) (pull t ((fst.comp fst).pair snd))).1
      (base _ (Primrec.eq.comp (snd.comp fst) snd).not)).1),fun x => (e x).trans
      ⟨fun v => ⟨v.exists,fun ⟨i,j,⟨p,q⟩,ne⟩ => ne (v.unique p q)⟩,
        fun ⟨⟨i,p⟩,q⟩ => ⟨i,p,fun j v => by_contra fun ne => q ⟨j,i,⟨v,p⟩,ne⟩⟩⟩⟩


open Nat.Partrec Nat.Partrec.Code Denumerable Encodable

-- A universal relation at every positive classical level.
lemma universal (n : ℕ) : ∃ V : ℕ × ℕ → Prop, S (n+1) V ∧
    ∀ P : ℕ → Prop, S (n+1) P → ∃ e, ∀ x, P x ↔ V (e,x) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun z => (eval (ofNat Code z.1) z.2).Dom,
      ⟨fun z => evaln z.2 (ofNat Code z.1.1) z.1.2 = .none,Primrec.eq.comp (primrec_evaln.comp
        ((snd.pair ((Primrec.ofNat Code).comp (fst.comp fst))).pair (snd.comp fst))) (const _),
        fun z => ?_⟩,fun P ⟨R,r,d⟩ => ?_⟩
    · simp only [Part.dom_iff_mem,evaln_complete,← ne_eq,Option.ne_none_iff_exists']
      exact exists_comm
    · obtain ⟨c,hc⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfind
        (p := fun x y => Part.some (decide (¬ R (x,y)))) r.not.decide.to_comp))
      exact ⟨encode c,fun x => by simp [hc,d x]; exact (Nat.rfind_dom.trans (by simp)).symm⟩
  | succ n ih =>
    obtain ⟨V,v,u⟩ := ih
    refine ⟨fun z => ∃ y, ¬ V (z.1,Nat.pair z.2 y),
      ⟨_,pull v ((fst.comp fst).pair (Primrec₂.natPair.comp (snd.comp fst) snd)),
        fun _ => Iff.rfl⟩,fun P ⟨R,r,d⟩ => ?_⟩
    obtain ⟨k,t⟩ := u _ (pull r unpair)
    exact ⟨k,fun x => (d x).trans (exists_congr fun y => not_congr (by simpa using t (Nat.pair x y)))⟩


lemma within {P : ℕ → Prop} (h : diffClass n P) : P ∈ delta (n+1) := by
  obtain ⟨A,B,a,b,e⟩ := h
  exact ⟨changeP (both (up a) (dualUp b)).1 e,
    changeP (both (dualUp a) (up b)).2 (by intro x; rw [e]; tauto)⟩

lemma strict (n : ℕ) :
    delta n ⊂ uniqueClass (n+1) ∧ uniqueClass (n+1) ⊂ delta (n+2) := by
  obtain ⟨V,v,u⟩ := universal n
  refine ⟨⟨fun P h => lower (single (up h.1)),fun sub => ?_⟩,fun P h => within (upper h),fun sub => ?_⟩
  · have a : (fun x => V (x,x)) ∈ delta n := sub (lower (single (pull v (Primrec.id.pair .id))))
    obtain ⟨k,e⟩ := u _ (up a.2)
    exact iff_not_self (e k).symm
  · let D := fun x : ℕ => V (x.unpair.1,x) ∧ ¬ V (x.unpair.2,x)
    have m := within (show diffClass (n+1) D from ⟨_,_,pull v ((fst.comp unpair).pair .id),
      pull v ((snd.comp unpair).pair .id),fun _ => Iff.rfl⟩)
    obtain ⟨A,B,ha,hb,e⟩ := upper (n := n+1) (sub ⟨m.2,changeP m.1 (by simp)⟩)
    obtain ⟨i,p⟩ := u _ ha
    obtain ⟨j,q⟩ := u _ hb
    exact iff_not_self (show ¬ D (Nat.pair i j) ↔ D (Nat.pair i j) by
      simpa only [D,Nat.unpair_pair,p,q] using e (Nat.pair i j)).symm

end OMA.S_mo_415228_c2

open OMA.S_mo_415228_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_415228_c2.main := by
  exact fun n => ⟨fun _ => ⟨upper,lower⟩,strict n⟩
