import OMAStatements.S_mo_40866_c2

open OMA.S_mo_40866_c2 Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_complete primrec_evaln)

namespace Lyndon40866

abbrev S := Code × Bool × ℕ

def pack (s : S) : Word := List.replicate (encode s) false
def read (w : Word) : S := (decode (α := S) w.length).getD default

@[simp] lemma unpack (s : S) : read (pack s) = s := by
  simp [read, pack]

lemma pp : Primrec pack := by
  have h : Primrec (fun n : ℕ => List.replicate n false) := by
    refine (Primrec.nat_rec₁ (f := fun _ l => false :: l) ([] : Word)
      (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons false) ih
  exact h.comp Primrec.encode

lemma pr : Primrec read :=
  Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.list_length)

-- Two matchings cover the successive edges of each ray.
def walk (i t : ℕ) := if t % 2 = i then t + 1 else t - 1

def step (i : Fin 3) (s : S) : S :=
  if i.val = 2 then
    bif (evaln s.2.2 s.1 0).isSome then (s.1, !s.2.1, s.2.2) else s
  else (s.1, s.2.1, walk i.val s.2.2)

lemma ps (i : Fin 3) : Primrec (step i) := by
  have c : Primrec (fun s : S => s.1) := Primrec.fst
  have b : Primrec (fun s : S => s.2.1) := Primrec.fst.comp Primrec.snd
  have t : Primrec (fun s : S => s.2.2) := Primrec.snd.comp Primrec.snd
  unfold step
  by_cases hi : i.val = 2
  · simp only [if_pos hi]
    exact Primrec.cond (Primrec.option_isSome.comp
      (primrec_evaln.comp ((t.pair c).pair (Primrec.const 0))))
      (c.pair ((Primrec.not.comp b).pair t)) Primrec.id
  · simp only [if_neg hi]
    exact c.pair (b.pair (Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp t (Primrec.const 2)) (Primrec.const i.val))
      (Primrec.nat_add.comp t (Primrec.const 1)) (Primrec.nat_sub.comp t (Primrec.const 1))))

lemma twice (i : Fin 3) (s : S) : step i (step i s) = s := by
  obtain ⟨c,b,t⟩ := s
  by_cases h : i.val = 2
  · cases he : (evaln t c 0).isSome <;> simp [step, h, he]
  · simp only [step, if_neg h, Prod.mk.injEq, true_and]
    unfold walk
    split_ifs <;> omega

def move (i : Fin 3) (w : Word) : Word :=
  if pack (read w) = w then pack (step i (read w)) else w

@[simp] lemma onPack (i : Fin 3) (s : S) : move i (pack s) = pack (step i s) := by
  simp [move]

lemma invol (i : Fin 3) : Function.Involutive (move i) := by
  intro w
  by_cases h : pack (read w) = w
  · rw [show move i w = pack (step i (read w)) from if_pos h, onPack, twice, h]
  · simp [move, h]

def swapPerm (f : Word → Word) (h : Function.Involutive f) : Equiv.Perm Word :=
  ⟨f, f, h, h⟩

lemma swapApply (f : Word → Word) (h : Function.Involutive f) (w : Word) :
    swapPerm f h w = f w := rfl

def gen (i : Fin 3) : Equiv.Perm Word := swapPerm (move i) (invol i)
def act : Action := FreeGroup.lift gen

lemma effective (i : Fin 3) : Primrec (move i) :=
  Primrec.ite (Primrec.eq.comp (pp.comp pr) Primrec.id)
    (pp.comp ((ps i).comp pr)) Primrec.id

lemma stable (P : Word → Prop) (h : ∀ i w, P w → P (move i w))
    (g : FreeGroup (Fin 3)) : ∀ w, P w → P (act g w) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of i => rw [act, FreeGroup.lift_apply_of]; exact h i
  | inv_of i _ => rw [map_inv, act, FreeGroup.lift_apply_of]; exact h i
  | mul x y hx hy =>
    rw [map_mul]
    exact fun w hw => hx _ (hy w hw)

lemma unaryMono {m n : ℕ} (h : m ≤ n) :
    List.replicate m false ≤ List.replicate n false := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  apply le_of_lt
  change List.Lex (· < ·) _ _
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [List.replicate_succ]; exact .nil
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ]
      exact .cons (ih (by omega) (by omega))

lemma selfMem (w : Word) : w ∈ orbit act w := ⟨1, by simp⟩

lemma minimum (w : Word) : ∃ u, IsFirst act w u := by
  classical
  by_cases hw : pack (read w) = w
  · have closed : ∀ v ∈ orbit act w, ∃ s, v = pack s := by
      rintro _ ⟨g,rfl⟩
      apply stable (fun v => ∃ s, v = pack s) _ g w ⟨_,hw.symm⟩
      rintro i _ ⟨s,rfl⟩
      exact ⟨_, onPack i s⟩
    have ex : ∃ n, List.replicate n false ∈ orbit act w :=
      ⟨encode (read w), by change pack (read w) ∈ orbit act w; rw [hw]; exact selfMem w⟩
    refine ⟨List.replicate (Nat.find ex) false, Nat.find_spec ex, ?_⟩
    intro v hv
    obtain ⟨s,rfl⟩ := closed v hv
    exact unaryMono (Nat.find_min' ex (m := encode s) hv)
  · refine ⟨w, selfMem w, ?_⟩
    rintro _ ⟨g,rfl⟩
    have he : act g w = w := by
      apply stable (· = w) _ g w rfl
      rintro i _ rfl
      simp [move, hw]
    exact le_of_eq he.symm

def start (c : Code) (b : Bool) := pack (c,b,0)

lemma genPack (i : Fin 3) (s : S) :
    act (FreeGroup.of i) (pack s) = pack (step i s) := by
  rw [act, FreeGroup.lift_apply_of, gen, swapApply, onPack]

lemma along (c : Code) (b : Bool) (t : ℕ) :
    pack (c,b,t) ∈ orbit act (start c b) := by
  induction t with
  | zero => exact selfMem _
  | succ t ih =>
    obtain ⟨g,hg⟩ := ih
    let i : Fin 3 := ⟨t % 2, by omega⟩
    refine ⟨FreeGroup.of i * g, ?_⟩
    simp only [map_mul, Equiv.Perm.mul_apply] at hg ⊢
    rw [hg, genPack]
    have hi : i.val ≠ 2 := by dsimp [i]; omega
    have ht : walk i.val t = t + 1 := if_pos rfl
    simp only [step, if_neg hi, ht]

lemma infinite (c : Code) (b : Bool) : (orbit act (start c b)).Infinite := by
  refine Set.infinite_of_injective_forall_mem ?_ (along c b)
  intro m n h
  simpa using congrArg read h

lemma same {w v u : Word} (hu : u ∈ orbit act w) (hv : u ∈ orbit act v) :
    orbit act w = orbit act v := by
  have aux : ∀ x, u ∈ orbit act x → orbit act x = orbit act u := by
    rintro x ⟨g,rfl⟩
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k * g⁻¹, by simp⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k * g, by simp⟩
  exact (aux w hu).trans (aux v hv).symm

lemma connected (c : Code) (hc : (eval c 0).Dom) :
    orbit act (start c true) = orbit act (start c false) := by
  obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hc
  obtain ⟨t,ht⟩ := evaln_complete.mp hx
  obtain ⟨g,hg⟩ := along c true t
  refine same ?_ (along c false t)
  refine ⟨FreeGroup.of (2 : Fin 3) * g, ?_⟩
  simp only [map_mul, Equiv.Perm.mul_apply] at hg ⊢
  rw [hg, genPack]
  change evaln t c 0 = some x at ht
  simp only [step, if_pos (show (2 : Fin 3).val = 2 from rfl), ht, Option.isSome_some, cond_true, Bool.not_true]

lemma separate (c : Code) (hc : ¬ (eval c 0).Dom) (b : Bool) (u : Word)
    (hu : u ∈ orbit act (start c b)) : (read u).2.1 = b := by
  obtain ⟨g,rfl⟩ := hu
  have h : ∃ t, act g (start c b) = pack (c,b,t) := by
    apply stable (fun v => ∃ t, v = pack (c,b,t)) _ g _ ⟨0,rfl⟩
    rintro i _ ⟨t,rfl⟩
    have ht : evaln t c 0 = none := by
      cases he : evaln t c 0 with
      | none => rfl
      | some x => exact (hc (Part.dom_iff_mem.mpr ⟨x, evaln_complete.mpr ⟨t,he⟩⟩)).elim
    rw [onPack]
    by_cases hi : i.val = 2
    · exact ⟨t, by simp [step, hi, ht]⟩
    · exact ⟨walk i.val t, by simp [step, hi]⟩
  obtain ⟨t,ht⟩ := h
  change (read (act g (start c b))).2.1 = b
  rw [ht, unpack]

lemma impossible (f : Word → Word) (hf : Computable f)
    (first : ∀ w, (orbit act w).Infinite → IsFirst act w (f w)) : False := by
  have comp (b : Bool) : Computable (fun c => f (start c b)) :=
    hf.comp (pp.comp (Primrec.id.pair (Primrec.const (b, (0 : ℕ))))).to_comp
  have test : ComputablePred (fun c => f (start c true) = f (start c false)) :=
    ⟨inferInstance, Primrec.eq.decide.to_comp.comp (comp true) (comp false)⟩
  apply ComputablePred.halting_problem 0
  apply test.of_eq
  intro c
  have a := first _ (infinite c true)
  have b := first _ (infinite c false)
  constructor
  · intro he
    by_contra hn
    have ha := separate c hn true _ a.1
    rw [he, separate c hn false _ b.1] at ha
    contradiction
  · intro hc
    unfold IsFirst at a b
    rw [connected c hc] at a
    exact a.unique b

end Lyndon40866

open Lyndon40866 in
theorem OMA.solution : type_of% @OMA.S_mo_40866_c2.main := by
  refine ⟨act, ?_, minimum, ⟨_, infinite .zero false⟩, ?_⟩
  · intro i
    rw [map_inv, act, FreeGroup.lift_apply_of]
    exact ⟨effective i, effective i⟩
  · rintro ⟨f,hf,h⟩
    exact impossible f hf h
