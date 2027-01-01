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
    refine ⟨by simp only [zipBits, ih, pow_succ, mul_two], fun x => ?_⟩
    cases h : x 0 <;> simp [lookup, zipBits, h, ih]

theorem fw (n : ℕ) (p : Table n) :
    2 * (forward n p).2 = n * 2^n ∧ 2 * (inverse n p).2 = n * 2^n ∧ ∀ x,
    lookup n (forward n p).1 x = eval n p x ∧ eval n (inverse n p).1 x = lookup n p x := by
  induction n with
  | zero => exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    refine ⟨?_, ?_, fun x => ?_⟩
    iterate 2
      simp only [forward, inverse, bits, mul_add, ih, pow_succ]
      ring
    cases h : x 0 <;> simp [lookup, forward, inverse, eval, h, bits, ih]

theorem plus (n : ℕ) (p q : Table n) (x : ℕ → Bool) :
    eval n (zipBits Bool.xor n p q).1 x = (eval n p x ^^ eval n q x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp [zipBits, eval, ih, Bool.and_xor_distrib_left, Bool.xor_left_comm]

end OMA.S_mo_84491_c2

open OMA.S_mo_84491_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_84491_c2.main := by
  intro n p q
  refine ⟨(bits _ _ _ _).1, ?_, fun x => ⟨plus n p q x, ?_⟩⟩
  · simp only [multiply, mul_add, fw, bits]
    ring
  · simp only [multiply, fw, bits]
