import OMAStatements.S_mo_31174_c2

namespace OMA.S_mo_31174_c2

abbrev Ops := {f : ℕ → ℕ → ℕ // Std.Associative f}

noncomputable def rep (P : partitions) (w : Word) :=
  Classical.choose (P.property.1 w).exists

lemma related (P : partitions) (w : Word) : P.val.r w (rep P w, []) :=
  Classical.choose_spec (P.property.1 w).exists

lemma unique (P : partitions) (w : Word) (n : ℕ) (h : P.val.r w (n, [])) :
    n = rep P w := (P.property.1 w).unique h (related P w)

noncomputable def decode (P : partitions) : Ops :=
  ⟨fun a b => rep P (a, [b]), by
    constructor
    intro a b c
    have l := P.property.2.2 _ _ (related P (a, [b])) c
    have r := P.property.2.1 _ _ (related P (b, [c])) a
    exact (unique P (a, [b,c]) _ (P.val.trans l (related P _))).trans
      (unique P (a, [b,c]) _ (P.val.trans r (related P _))).symm⟩

def eval (F : Ops) (w : Word) := w.2.foldl F.val w.1

lemma prefixEval (F : Ops) (a b : ℕ) (l : List ℕ) :
    l.foldl F.val (F.val a b) = F.val a (l.foldl F.val b) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih =>
    simp only [List.foldl_cons, F.property.assoc a b c]
    exact ih _

def encode (F : Ops) : partitions :=
  ⟨Setoid.ker (eval F), by
    refine ⟨fun w => ⟨eval F w, rfl, fun n h => Eq.symm h⟩, ?_, ?_⟩
    · intro x y h a
      change eval F x = eval F y at h
      change x.2.foldl F.val (F.val a x.1) = y.2.foldl F.val (F.val a y.1)
      rw [prefixEval, prefixEval]
      exact congrArg (F.val a) h
    · intro x y h a
      change eval F x = eval F y at h
      change (x.2 ++ [a]).foldl F.val x.1 = (y.2 ++ [a]).foldl F.val y.1
      rw [List.foldl_append, List.foldl_append]
      exact congrArg (fun n => F.val n a) h⟩

lemma normal (P : partitions) (a : ℕ) (l : List ℕ) :
    P.val.r (a,l) (eval (decode P) (a,l), []) := by
  induction l using List.reverseRecOn with
  | nil => exact P.val.refl _
  | append_singleton l b ih =>
    have h := P.property.2.2 _ _ ih b
    unfold eval at *
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact P.val.trans h (related P _)

end OMA.S_mo_31174_c2

open OMA.S_mo_31174_c2

theorem OMA.solution : type_of% @OMA.S_mo_31174_c2.main := by
  constructor
  · refine ⟨⟨decode, encode, ?_, ?_⟩, fun P a b => related P (a,[b])⟩
    · intro P
      apply Subtype.ext
      apply Setoid.ext
      intro x y
      change eval (decode P) x = eval (decode P) y ↔ P.val.r x y
      have hx := normal P x.1 x.2
      have hy := normal P y.1 y.2
      constructor
      · intro h
        change P.val.r x (eval (decode P) x, []) at hx
        rw [h] at hx
        exact P.val.trans hx (P.val.symm hy)
      · intro h
        exact (P.property.1 x).unique hx (P.val.trans h hy)
    · intro F
      apply Subtype.ext
      funext a b
      exact Eq.symm (related (encode F) (a,[b]))
  · intro g
    let f := fun a b : ℕ => if a % 2 = 1 ∧ b % 2 = 1 then 2 * (g a + 1) else 0
    have even (a b : ℕ) : f a b % 2 = 0 := by
      unfold f
      split <;> omega
    refine ⟨f, ⟨?_⟩, fun N => ⟨2*N+1, by omega, ?_⟩⟩
    · intro a b c
      have l := even a b
      have r := even b c
      change (if f a b % 2 = 1 ∧ c % 2 = 1 then 2 * (g (f a b) + 1) else 0) =
        (if a % 2 = 1 ∧ f b c % 2 = 1 then 2 * (g a + 1) else 0)
      simp [l, r]
    · unfold f
      rw [if_pos (by constructor <;> omega)]
      omega
