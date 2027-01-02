import OMAStatements.S_mo_344370_c2

open OMA.S_mo_344370_c2

namespace MaskProof

variable {n : ℕ}

private theorem eqBit (a b : Bool) : xor true (xor a b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem diffBit (a b : Bool) : xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem flipBit (a : Bool) : xor true a = true ↔ ¬ a = true := by
  cases a <;> decide

private theorem expansion (f : Cube n → Bool) (x : Cube n) (a : Term n) :
    value f (expand x a) = eval f x a := by
  induction a with
  | lit b => rfl
  | input i => rfl
  | add a b ha hb => simp only [expand, value, eval, ha, hb]
  | mul a b ha hb => simp only [expand, value, eval, ha, hb]
  | call args ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [expand, value, eval, decide_eq_true_eq, Bool.and_eq_true, same, ih, eqBit]
    constructor
    · rintro ⟨y, hy, he⟩
      rw [funext he]
      exact hy
    · intro h
      exact ⟨_, h, fun _ => rfl⟩

private theorem system (es : List (Term n × Term n)) (f : Cube n → Bool) :
    value f (constraints es) = true ↔ ∀ e ∈ es, ∀ x, eval f x e.1 = eval f x e.2 := by
  induction es with
  | nil => simp [constraints, value]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [constraints, value, Bool.and_eq_true, flipBit, decide_eq_true_eq,
      expansion, ih, List.forall_mem_cons]
    simp only [diffBit, not_exists, not_not]
    exact and_comm

private theorem off (m x : Cube n) : shift m x false = x := by
  funext i
  simp [shift]

private theorem twice (m x : Cube n) : shift m (shift m x true) true = x := by
  funext i
  simp [shift]

private theorem invariant (m : Cube n) (f : Cube n → Bool)
    (h : ∀ x, f x = f (shift m x (f x))) (x : Cube n) :
    f x = f (shift m x true) := by
  have a := h x
  have b := h (shift m x true)
  cases hx : f x with
  | true => rwa [hx] at a
  | false =>
    cases hy : f (shift m x true) with
    | false => rfl
    | true => rw [hy, twice, hx] at b; contradiction

end MaskProof

open MaskProof

theorem OMA.solution : type_of% @OMA.S_mo_344370_c2.main := by
  refine ⟨fun _ => system, ?_⟩
  intro n m f
  constructor
  · intro h p hp
    refine ⟨fun y => f y.val, ?_, ?_⟩
    · intro x
      change f x = f (shift m x (x p))
      cases x p
      · rw [off]
      · exact invariant m f h x
    · intro g hg
      funext y
      have e : repFace m p hp y.val = y := by
        apply Subtype.ext
        change shift m y.val (y.val p) = y.val
        rw [y.property, off]
      have hy := hg y.val
      rw [e] at hy
      exact hy.symm
  · intro h x
    by_cases hm : ∃ p, m p = true
    · obtain ⟨p,hp⟩ := hm
      obtain ⟨g,hg,_⟩ := h p hp
      have e : repFace m p hp (shift m x (f x)) = repFace m p hp x := by
        apply Subtype.ext
        change shift m (shift m x (f x)) (shift m x (f x) p) = shift m x (x p)
        cases f x
        · rw [off]
        · have t : shift m x true p = xor (x p) true := by simp [shift, hp]
          rw [t]
          cases x p <;> simp [off, twice]
      exact (hg x).trans ((congrArg g e.symm).trans (hg _).symm)
    · have e : shift m x (f x) = x := by
        funext i
        have hi : m i = false := Bool.eq_false_iff.mpr (fun ht => hm ⟨i,ht⟩)
        simp [shift, hi]
      rw [e]
