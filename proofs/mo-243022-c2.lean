import OMAStatements.S_mo_243022_c2

section
open OMA.S_mo_243022_c2

namespace CycloidWords

variable {X : Type} (p : X → X → X)

def row (x : X) : List X → List X
  | [] => []
  | y :: ys => p x y :: row (p y x) ys

def col : List X → X → X
  | [], x => x
  | y :: ys, x => col ys (p y x)

def act : List X → List X → List X
  | [], v => v
  | x :: u, v => act u (row p x v)

theorem act_nil (l : List X) : act p l [] = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

theorem act_append (u v w : List X) :
    act p (u ++ v) w = act p v (act p u w) := by
  induction u generalizing w with
  | nil => rfl
  | cons x u ih => exact ih _

theorem act_cons (v : List X) (x : X) (u : List X) :
    act p v (x :: u) = col p v x :: act p (row p x v) u := by
  induction v generalizing x u with
  | nil => rfl
  | cons y v ih => exact ih (p y x) (row p (p x y) u)

theorem row_append (x : X) (v w : List X) :
    row p x (v ++ w) = row p x v ++ row p (col p v x) w := by
  induction v generalizing x with
  | nil => rfl
  | cons y v ih => simp only [List.cons_append, row, col, ih]

theorem act_split (u v w : List X) :
    act p u (v ++ w) = act p u v ++ act p (act p v u) w := by
  induction u generalizing v w with
  | nil => simp only [act, act_nil]
  | cons x u ih => simp only [act, row_append, ih, act_cons]

theorem row_pair (hc : Cycloid p) (v : List X) (x y : X) :
    row p (p x y) (row p x v) = row p (p y x) (row p y v) := by
  induction v generalizing x y with
  | nil => rfl
  | cons z v ih =>
    simp only [row]
    rw [hc x y z, hc x z y, hc y z x, ih (p z x) (p z y)]

inductive R : FreeMonoid X → FreeMonoid X → Prop
  | swap (x y : X) : R (.ofList [x, p x y]) (.ofList [y, p y x])

theorem act_left (hc : Cycloid p) {u v : FreeMonoid X} (h : ConGen.Rel (R p) u v) (w : List X) :
    act p u w = act p v w := by
  induction h generalizing w with
  | of _ _ r => cases r; exact row_pair p hc w _ _
  | refl => rfl
  | symm _ ih => exact (ih _).symm
  | trans _ _ h₁ h₂ => exact (h₁ _).trans (h₂ _)
  | mul _ _ h₁ h₂ =>
    exact (act_append p ..).trans ((congrArg _ (h₁ _)).trans ((h₂ _).trans (act_append p ..).symm))

theorem act_right (hc : Cycloid p) {u v : List X} (h : ConGen.Rel (R p) u v) (w : List X) :
    ConGen.Rel (R p) (act p w u) (act p w v) := by
  induction h generalizing w with
  | of _ _ r =>
    obtain ⟨x, y⟩ := r
    induction w generalizing x y with
    | nil => exact .of _ _ ⟨x, y⟩
    | cons a w ih =>
      change ConGen.Rel (R p) (act p w (row p a [x, p x y])) (act p w (row p a [y, p y x]))
      simp only [row, hc x a y, hc y a x]
      exact ih _ _
  | refl => exact .refl _
  | symm _ ih => exact .symm (ih _)
  | trans _ _ h₁ h₂ => exact .trans (h₁ _) (h₂ _)
  | @mul a b c d h _ h₁ h₂ =>
    change ConGen.Rel (R p) (act p w (a ++ c)) (act p w (b ++ d))
    rw [act_split, act_split, act_left p hc h]
    exact .mul (h₁ w) (h₂ _)

theorem cross (u v : List X) :
    ConGen.Rel (R p) (u ++ act p u v) (v ++ act p v u) := by
  induction u generalizing v with
  | nil =>
    rw [act_nil, List.append_nil]
    exact .refl _
  | cons x u ih =>
    have hs (x : X) (v : List X) : ConGen.Rel (R p) (x :: row p x v) (v ++ [col p v x]) := by
      induction v generalizing x with
      | nil => exact .refl _
      | cons y v ih => exact .trans (.mul (.of _ _ (R.swap x y)) (.refl _)) (.mul (.refl (.of y)) (ih _))
    rw [act_cons, List.append_cons]
    exact .trans (.mul (.refl (.of x)) (ih _)) ((hs x v).mul (.refl _))

theorem singleton_eq {x y : X} (h : ConGen.Rel (R p) (.of x) (.of y)) : x = y := by
  have hr {u v : FreeMonoid X} (r : ConGen.Rel (R p) u v) : u = v ∨ 1 < u.length ∧ 1 < v.length := by
    induction r with
    | of _ _ r => cases r; exact .inr ⟨Nat.one_lt_two, Nat.one_lt_two⟩
    | refl => exact .inl rfl
    | symm _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ h₁ h₂ => grind
    | mul _ _ h₁ h₂ => grind [FreeMonoid.length_mul]
  exact (hr h).elim (fun e => FreeMonoid.of_injective e) fun e => absurd e.1 (lt_irrefl 1)

abbrev W := (PresentedMonoid (R p))ᵐᵒᵖ

def mk (u : List X) : W p := .op (.mk _ u)

def action (hc : Cycloid p) (a b : W p) : W p :=
  Con.liftOn₂ a.unop b.unop (fun u v => mk p (act p u v)) fun _ _ _ _ h₁ h₂ =>
    (congrArg _ (act_left p hc h₁ _)).trans (congrArg MulOpposite.op (Quotient.sound (act_right p hc h₂ _)))

theorem action_laws (hc : Cycloid p) : Laws (action p hc) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩
    exact congrArg (mk p) (act_append p b a c)
  · rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩
    exact congrArg MulOpposite.op (Quotient.sound (cross p a b))
  · rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩
    exact congrArg (mk p) (act_split p a c b)

end CycloidWords

theorem OMA.solution : type_of% @OMA.S_mo_243022_c2.main := by
  have cyc {G : Type} [Semigroup G] {a : G → G → G} (h : Laws a) :
      Cycloid a := fun x y z => by rw [← h.1, ← h.1, h.2.1]
  refine ⟨?_, ?_, ?_⟩
  · intro G _ a h
    dsimp
    refine ⟨cyc h, h.2.1, ?_, ?_⟩
    · intro x y z
      rw [h.1, ← mul_assoc, h.2.2 x (a y z) y, cyc h x y z]
    · intro x y z
      rw [h.2.2, cyc h]
  · intro X p
    constructor
    · intro hc
      open CycloidWords in
      refine ⟨W p, inferInstance, action p hc, fun x => mk p [x], action_laws p hc,
        ?_, ?_, ?_, fun x y => rfl⟩
      · rintro ⟨⟨a⟩⟩
        rfl
      · rintro ⟨⟨a⟩⟩
        exact congrArg (mk p) (act_nil p a)
      · intro x y h
        exact singleton_eq p (Quotient.exact (congrArg MulOpposite.unop h))
    · rintro ⟨M, inst, a, i, h, _, _, hi, he⟩ x y z
      apply hi
      simp only [he]
      exact cyc h _ _ _
  · intro M _ a
    constructor
    · rintro ⟨⟨A, H, S⟩, E⟩
      have norm₁ (x : M) : a 1 x = x := by
        have hp (y z : M) : a y (a 1 z) = a y z := by rw [← A, mul_one]
        have hh := H (a 1 x) x
        rw [← hp (a 1 x) x, E, hp, E, one_mul, one_mul] at hh
        exact hh
      have norm₂ (x : M) : a x 1 = 1 := by
        have hh := S x x 1
        rw [mul_one, norm₁, E, one_mul] at hh
        exact hh.symm
      refine ⟨E, A, H, fun x => ⟨?_, ?_⟩⟩
      · intro u v huv
        apply Subtype.ext
        have hu := H x u.val
        have hv := H x v.val
        change a x u.val = a x v.val at huv
        rw [u.property, one_mul, huv, hv, v.property, one_mul] at hu
        exact hu.symm
      · intro y
        refine ⟨⟨y * x, by rw [A, E, norm₂]⟩, ?_⟩
        change a x (y * x) = y
        rw [S, E, norm₁, mul_one]
    · rintro ⟨E, A, H, B⟩
      have cancel (x y : M) : a x (y * x) = y := by
        obtain ⟨u, hu⟩ := (B x).2 y
        have he := H x u.val
        change a x u.val = y at hu
        rw [hu, u.property, one_mul] at he
        rw [he, hu]
      refine ⟨⟨A, H, fun f h g => ?_⟩, E⟩
      have he : a f (h * g) * f = (a (a g f) h * a f g) * f := by
        rw [H f (h * g), A, mul_assoc, H f g, ← mul_assoc (a (a g f) h) (a g f) g, H (a g f) h, mul_assoc]
      simpa only [cancel] using congrArg (a f) he

end
