import OMAStatements.S_mo_396109_c2
import Mathlib.Logic.Basic

open OMA.S_mo_396109_c2
namespace JointValidity

def shape (g : Pay) (p q : Q) : State → Prop
  | .win => All g p q True
  | .lose => All g p q False
  | .mixed => ¬ All g p q True ∧ ¬ All g p q False

theorem total (g : Pay) (p q : Q) : ∃ x, shape g p q x := by
  by_cases h : All g p q True
  · exact ⟨.win,h⟩
  by_cases l : All g p q False
  · exact ⟨.lose,l⟩
  exact ⟨.mixed,h,l⟩

theorem sep {g : Pay} {p q : Q} (h : All g p q True) (l : All g p q False) : False := by
  obtain ⟨s,hs⟩ := p.legal
  obtain ⟨t,ht⟩ := q.legal
  exact (l s t hs ht).mp ((h s t hs ht).mpr trivial)

def pureQ (s : Strat) : Q := ⟨fun h n => n = s h, s, fun _ => rfl⟩

theorem pureAll {g : Pay} {s t : Strat} {b : Prop} (h : g (run s t) ↔ b) :
    All g (pureQ s) (pureQ t) b := by
  intro a c ha hc
  have e : a = s := funext ha
  have f : c = t := funext hc
  exact e.symm ▸ f.symm ▸ h

theorem down {g : Pay} {p q r u : Q} {b : Prop} (h : All g p q b)
    (a : SubQ r p) (d : SubQ u q) : All g r u b :=
  fun s t hs ht => h s t (fun k => a k _ (hs k)) (fun k => d k _ (ht k))

theorem here (p : Q) : SubQ p p := fun _ _ h => h

theorem reach {g : Pay} {p q : Q} (h : shape g p q .mixed) (y : State) :
    ∃ r u, SubQ r p ∧ SubQ u q ∧ shape g r u y := by
  have single (s t : Strat) (hs : Fits p s) (ht : Fits q t)
      (hy : shape g (pureQ s) (pureQ t) y) :
      ∃ r u, SubQ r p ∧ SubQ u q ∧ shape g r u y :=
    ⟨pureQ s, pureQ t, fun k n (e : n = s k) => e.symm ▸ hs k,
      fun k n (e : n = t k) => e.symm ▸ ht k, hy⟩
  cases y with
  | mixed => exact ⟨p,q,here p,here q,h⟩
  | win =>
    apply Classical.byContradiction
    intro no
    apply h.2
    intro s t hs ht
    exact ⟨fun a => no (single s t hs ht (pureAll (iff_true_intro a))), False.elim⟩
  | lose =>
    apply Classical.byContradiction
    intro no
    apply h.1
    intro s t hs ht
    exact ⟨fun _ => trivial, fun _ => Classical.byContradiction fun n =>
      no (single s t hs ht (pureAll (iff_false_intro n)))⟩

theorem sound (a : Form) (g : Pay) (p q : Q) (x : State) (h : shape g p q x) :
    test a x = true ↔ Holds g a p q := by
  induction a generalizing p q x with
  | w =>
    cases x with
    | win => exact iff_of_true rfl h
    | lose => exact iff_of_false (by decide) (fun w => sep w h)
    | mixed => exact iff_of_false (by decide) h.1
  | l =>
    cases x with
    | win => exact iff_of_false (by decide) (fun l => sep h l)
    | lose => exact iff_of_true rfl h
    | mixed => exact iff_of_false (by decide) h.2
  | neg a ih => simp [test,Holds,← ih p q x h]
  | and a b ia ib => simp [test,Holds,ia p q x h,ib p q x h]
  | joint a ih =>
    cases x with
    | win =>
      exact ⟨fun v => ⟨p,q,here p,here q,(ih p q .win h).mp v⟩, by
        rintro ⟨r,u,d,e,v⟩
        exact (ih r u .win (down h d e)).mpr v⟩
    | lose =>
      exact ⟨fun v => ⟨p,q,here p,here q,(ih p q .lose h).mp v⟩, by
        rintro ⟨r,u,d,e,v⟩
        exact (ih r u .lose (down h d e)).mpr v⟩
    | mixed =>
      simp only [test,Holds,Bool.or_eq_true]
      have go (y : State) (v : test a y = true) : Holds g (.joint a) p q := by
        obtain ⟨r,u,d,e,k⟩ := reach h y
        exact ⟨r,u,d,e,(ih r u y k).mp v⟩
      constructor
      · rintro ((v|v)|v)
        · exact go .win v
        · exact go .lose v
        · exact go .mixed v
      · rintro ⟨r,u,d,e,v⟩
        obtain ⟨y,k⟩ := total g r u
        have z := (ih r u y k).mpr v
        cases y with
        | win => exact .inl (.inl z)
        | lose => exact .inl (.inr z)
        | mixed => exact .inr z

def freeQ : Q := ⟨fun _ _ => True, fun _ => 0, fun _ => trivial⟩

theorem model (x : State) : ∃ p q, shape (fun z => z 0 = 0) p q x := by
  have h : shape (fun z => z 0 = 0) freeQ freeQ .mixed := by
    constructor
    · intro w
      have e : 1 = (0 : Nat) := (w (fun _ => 1) (fun _ => 0)
        (fun _ => trivial) (fun _ => trivial)).mpr trivial
      contradiction
    · intro l
      exact (l (fun _ => 0) (fun _ => 0) (fun _ => trivial) (fun _ => trivial)).mp rfl
  obtain ⟨p,q,_,_,k⟩ := reach h x
  exact ⟨p,q,k⟩
end JointValidity

open JointValidity
theorem OMA.solution : type_of% @OMA.S_mo_396109_c2.main := by
  intro C hc a
  simp only [valid,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨w,l⟩,m⟩ g _ p q
    obtain ⟨x,k⟩ := total g p q
    apply (sound a g p q x k).mp
    cases x
    · exact w
    · exact l
    · exact m
  · intro h
    have each (x : State) : test a x = true := by
      obtain ⟨p,q,k⟩ := model x
      exact (sound a _ p q x k).mpr (h _ hc p q)
    exact ⟨⟨each .win,each .lose⟩,each .mixed⟩
