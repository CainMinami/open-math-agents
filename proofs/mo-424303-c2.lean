import OMAStatements.S_mo_424303_c2

namespace OMA.S_mo_424303_c2
open Form
variable {V W : Type} {n m : ℕ}

private theorem sub_eval (a : Bits W) (s : V → Form W) (r : Form V) :
    eval a (subst s r) = eval (fun i => eval a (s i)) r := by
  induction r <;> simp_all [subst, eval]

private theorem sub_size (s : V → Form W) (r : Form V) (h : ∀ i, nodes (s i) = 1) :
    nodes (subst s r) = nodes r := by
  induction r <;> simp_all [subst, nodes]

private theorem fixed (r : Rel (Fin (n+1)) V) (z : Bits V) (b : Bool) (x : Bits (Fin n)) :
    eval (Sum.elim x z) (subst (fixFirst b) r) =
      eval (Sum.elim (Fin.cons b x) z) r := by
  rw [sub_eval]
  congr 1
  funext i
  rcases i with i | i
  · cases i using Fin.cases <;> simp [fixFirst, eval]
  · rfl

private theorem correct (k : ℕ) (r : Rel (Fin k) V) (z : Bits V) :
    eval z (compileSAT k r) = true ↔ Missing r z := by
  induction k with
  | zero =>
    rw [compileSAT, eval, sub_eval]
    have e (x : Bits (Fin 0)) :
        (fun i => eval z (Sum.elim Fin.elim0 bit i)) = Sum.elim x z := by
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
    constructor
    · rintro h ⟨x,hx⟩
      rw [e x, hx] at h
      contradiction
    · intro h
      rw [e (fun _ => false)]
      have he : eval (Sum.elim (fun _ => false) z) r = false :=
        Bool.eq_false_iff.mpr (fun he => h ⟨_,he⟩)
      rw [he]
      rfl
  | succ k ih =>
    rw [compileSAT, eval, Bool.and_eq_true, ih, ih]
    simp only [Missing, not_exists, fixed]
    constructor
    · rintro ⟨hf, ht⟩ x
      have ex : Fin.cons (x 0) (fun i => x i.succ) = x := by
        funext i
        cases i using Fin.cases <;> simp
      rw [← ex]
      cases x 0
      · exact hf _
      · exact ht _
    · intro h
      exact ⟨fun _ => h _, fun _ => h _⟩

private theorem cost (k : ℕ) (r : Rel (Fin k) V) :
    nodes (compileSAT k r) + 1 = 2^k * (nodes r + 2) := by
  induction k with
  | zero =>
    rw [compileSAT, nodes, sub_size]
    · simp
    · rintro (i|i)
      · exact Fin.elim0 i
      · rfl
  | succ k ih =>
    have h (b : Bool) := ih (subst (fixFirst b) r)
    have hs (b : Bool) : nodes (subst (fixFirst b) r) = nodes r := by
      apply sub_size
      rintro (i|i)
      · cases i using Fin.cases <;> simp [fixFirst, nodes]
      · rfl
    simp only [hs] at h
    rw [compileSAT, nodes, pow_succ]
    linear_combination h false + h true

private theorem copies (a : Bits (Input n m)) (b : Bits (Output m)) (l : List (Fin m)) :
    eval (Sum.elim a b) (copyBits l) = true ↔
      ∀ i ∈ l, a (some (.inl i)) = b (some i) := by
  induction l <;> simp_all [copyBits, eval]

private theorem copy_size (l : List (Fin m)) :
    nodes (copyBits (n := n) l) = 4*l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [copyBits, List.foldr_cons, nodes, List.length_cons] at *
    omega

private theorem graph_size (p : Rel (Fin n) (Fin m)) :
    nodes (graph p) ≤ nodes p + 4*m + 7 := by
  unfold graph
  simp only [nodes, copy_size, List.length_finRange]
  rw [sub_size]
  · omega
  · rintro (i|i) <;> rfl

private def value (p : Rel (Fin n) (Fin m)) (a : Bits (Input n m)) : Bits (Output m)
  | none => a none && !(eval (Sum.elim (fun i => a (some (.inr i)))
      (fun i => a (some (.inl i)))) p)
  | some i => a (some (.inl i))

private theorem spec (p : Rel (Fin n) (Fin m)) (a : Bits (Input n m))
    (b : Bits (Output m)) :
    eval (Sum.elim a b) (graph p) = true ↔ b = value p a := by
  rw [graph, eval, Bool.and_eq_true, copies, eval, beq_iff_eq, eval, eval, eval, eval,
    sub_eval]
  have e : (fun i : Fin n ⊕ Fin m => eval (Sum.elim a b)
      (Sum.elim (fun i => bit (.inl (some (.inr i))))
        (fun j => bit (.inl (some (.inl j)))) i)) =
      Sum.elim (fun i => a (some (.inr i))) (fun i => a (some (.inl i))) := by
    funext i
    cases i <;> rfl
  rw [e]
  constructor
  · rintro ⟨h,t⟩
    funext i
    cases i with
    | none => exact t
    | some i => exact (h i (by simp)).symm
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl⟩

private def pack (c : Bool) (z : Bits (Fin m)) (x : Bits (Fin n)) : Bits (Input n m)
  | none => c
  | some (.inl i) => z i
  | some (.inr i) => x i

private theorem missing_spec (p : Rel (Fin n) (Fin m)) (b : Bits (Output m)) :
    Missing (graph p) b ↔ b none = true ∧
      ∀ x : Bits (Fin n), eval (Sum.elim x (fun i => b (some i))) p = true := by
  simp only [Missing, spec, not_exists]
  constructor
  · intro h
    constructor
    · cases hb : b none with
      | true => rfl
      | false =>
        exfalso
        apply h (pack false (fun i => b (some i)) (fun _ => false))
        funext i
        cases i
        · exact hb
        · rfl
    · intro x
      cases hx : eval (Sum.elim x (fun i => b (some i))) p with
      | true => rfl
      | false =>
        exfalso
        apply h (pack (b none) (fun i => b (some i)) x)
        funext i
        cases i
        · change b none = (b none && !(eval (Sum.elim x (fun i => b (some i))) p))
          simp [hx]
        · rfl
  · rintro ⟨hb,h⟩ a rfl
    specialize h (fun i => a (some (.inr i)))
    simp only [value] at h hb
    simp [h] at hb

end OMA.S_mo_424303_c2

open OMA.S_mo_424303_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_424303_c2.main := by
  refine ⟨fun n m r => ⟨correct n r, cost n r⟩, ?_⟩
  intro n m p
  refine ⟨graph_size p, ?_, ?_, ?_⟩
  · intro a
    exact ⟨value p a, (spec p a _).mpr rfl, fun b h => (spec p a b).mp h⟩
  · intro z
    rw [missing_spec]
    exact and_iff_right rfl
  · constructor
    · rintro ⟨b,hb⟩
      exact ⟨fun i => b (some i), ((missing_spec p b).mp hb).2⟩
    · rintro ⟨z,hz⟩
      exact ⟨tagged z, (missing_spec p _).mpr ⟨rfl,hz⟩⟩
