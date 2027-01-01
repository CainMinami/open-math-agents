import OMAStatements.S_mo_84491_c2

namespace OMA.S_mo_84491_c2

def lookup : (n : ℕ) → Table n → (ℕ → Bool) → Bool
  | 0, p, _ => p
  | n+1, p, x => lookup n (if x 0 then p.2 else p.1) (fun i => x (i+1))

theorem bits (op : Bool → Bool → Bool) (n : ℕ) (p q : Table n) :
    (zipBits op n p q).2 = 2^n ∧ ∀ x,
    lookup n (zipBits op n p q).1 x = op (lookup n p x) (lookup n q x) := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · simp only [zipBits, (ih _ _).1, pow_succ, mul_two]
    · intro x
      cases h : x 0 <;> simp [lookup, zipBits, h, (ih _ _).2]

theorem fw (n : ℕ) (p : Table n) :
    2 * (forward n p).2 = n * 2^n ∧ ∀ x,
    lookup n (forward n p).1 x = eval n p x := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · simp only [forward, (bits _ _ _ _).1, mul_add, (ih _).1, pow_succ]
      ring
    · intro x
      cases h : x 0 <;> simp [lookup, forward, eval, h, (bits _ _ _ _).2, (ih _).2]

theorem inv (n : ℕ) (p : Table n) :
    2 * (inverse n p).2 = n * 2^n ∧ ∀ x,
    eval n (inverse n p).1 x = lookup n p x := by
  induction n with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · simp only [inverse, (bits _ _ _ _).1, mul_add, (ih _).1, pow_succ]
      ring
    · intro x
      have cancel (a b : Bool) : (a ^^ (a ^^ b)) = b := by cases a <;> cases b <;> rfl
      cases h : x 0 <;> simp [lookup, inverse, eval, h, (bits _ _ _ _).2, (ih _).2, cancel]

theorem plus (n : ℕ) (p q : Table n) (x : ℕ → Bool) :
    eval n (zipBits Bool.xor n p q).1 x = (eval n p x ^^ eval n q x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [zipBits, eval, ih]
    have rearrange (a b c d e : Bool) :
        ((a ^^ b) ^^ (e && (c ^^ d))) = ((a ^^ (e && c)) ^^ (b ^^ (e && d))) := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    exact rearrange _ _ _ _ _

end OMA.S_mo_84491_c2

open OMA.S_mo_84491_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_84491_c2.main := by
  intro n p q
  refine ⟨(bits _ _ _ _).1, ?_, fun x => ⟨plus n p q x, ?_⟩⟩
  · simp only [multiply, mul_add, (fw _ _).1, (bits _ _ _ _).1, (inv _ _).1]
    ring
  · simp only [multiply, (inv _ _).2, (bits _ _ _ _).2, (fw _ _).2]
