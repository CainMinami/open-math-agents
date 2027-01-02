import OMAStatements.S_mo_449195_c2

open OMA.S_mo_449195_c2

namespace HeisenbergModel

variable {E : Type}

theorem coords (x y : H E) (i : E) :
    lam x y i = ((y i).1, (y i).2.1, (y i).2.2 + (x i).1 * (y i).2.1) := by
  apply Prod.ext
  · change -(x i).1 + ((x i).1 + (y i).1) = (y i).1
    ring
  apply Prod.ext
  · change -(x i).2.1 + ((x i).2.1 + (y i).2.1) = (y i).2.1
    ring
  change -(x i).2.2 + ((x i).2.2 + (y i).2.2 + (x i).1 * (y i).2.1) =
    (y i).2.2 + (x i).1 * (y i).2.1
  ring

variable [DecidableEq E] (b : E → E)

def enc (a : E) : H E := fun i =>
  (if i = a ∨ i = b a then 0 else 1,
   if a ≠ b a ∧ (i = a ∨ i = b a) then 1 else 0,
   if i = a then 1 else 0)

theorem inj : Function.Injective (enc b) := by
  intro a c h
  have e := congrArg (fun x : H E => (x a).2.2) h
  by_contra ha
  simp [enc, ha] at e

def act (a c : E) := if a = c ∨ a = b c then c else b c

theorem action (hb : Function.Involutive b) (a c : E) :
    lam (enc b a) (enc b c) = enc b (act b a c) := by
  funext i
  rw [coords]
  have h1 := hb a
  have h2 := hb c
  have h3 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold act
  split <;> simp only [enc, h2] <;> grind

theorem matchPair (hb : Function.Involutive b) (a c : E) :
    braid (enc b a) (enc b c) =
      (enc b (tau b a c).1, enc b (tau b a c).2) := by
  unfold braid
  rw [action b hb, action b hb]
  have h1 := hb a
  have h2 := hb c
  unfold tau act
  grind

end HeisenbergModel

open HeisenbergModel

theorem OMA.solution : type_of% @OMA.S_mo_449195_c2.main := by
  intro E inst b hb
  refine ⟨?_, ?_, ?_, ?_, ⟨enc b, inj b⟩, ?_⟩
  · intro x y z
    funext i
    simp [circle] <;> ring_nf <;> simp
  · intro x
    refine ⟨?_, ?_, fun i => (-(x i).1, -(x i).2.1,
      -(x i).2.2 + (x i).1 * (x i).2.1), ?_, ?_⟩
    all_goals
      funext i
      have h : (2 : ZMod 2) = 0 := by decide
      simp [circle, Prod.ext_iff] <;> ring_nf <;> simp [h]
  · intro x y z
    funext i
    simp [circle, Prod.ext_iff] <;> ring_nf <;> simp
  · intro x y
    funext i
    rw [coords, coords]
    have h : (2 : ZMod 2) = 0 := by decide
    dsimp only
    rw [add_assoc, ← two_mul, h, zero_mul, add_zero]
  · intro n p q _ x
    funext j
    simp only [Function.comp_apply, adjacent, Function.Embedding.coeFn_mk, matchPair b hb]
    split_ifs <;> rfl
