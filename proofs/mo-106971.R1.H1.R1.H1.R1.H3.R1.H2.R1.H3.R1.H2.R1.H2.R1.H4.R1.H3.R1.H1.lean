import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Step mo-106971.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction mo-106971.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.R1
-- Credit: @MonMothma1ABY
-- H1 := InnerGenerators

namespace GridComparison
noncomputable section

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Word
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave_perm
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.InnerGenerators
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle_perm
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.groupDifferential₁
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cube
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.cellDegree
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.augmentationMul
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

open OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
open OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

variable {A B V W : Type} [AddCommGroup V] [AddCommGroup W]

-- Evaluate a signed list against a test function. This keeps the argument
-- valid both on free chains and after mapping to a quotient.
private def E (xs : List (A × ℤ)) (f : A → V) : V :=
  (xs.map fun x => x.2 • f x.1).sum

private def S (l r : List A) (f : List A → V) : V :=
  E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle (fun _ : A => 0) l r) f

private def I (ls : List (List A)) (f : List A → V) : V :=
  E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave ls) f


private lemma E_cons (a : A) (c : ℤ) (xs : List (A × ℤ)) (f : A → V) :
    E ((a,c)::xs) f = c • f a + E xs f := by simp only [E, List.map_cons, List.sum_cons]

private lemma E_append (xs ys : List (A × ℤ)) (f : A → V) :
    E (xs ++ ys) f = E xs f + E ys f := by simp [E]

private lemma E_map (xs : List (A × ℤ)) (g : A → B) (f : B → V) :
    E (xs.map fun t => (g t.1, t.2)) f = E xs (fun x => f (g x)) := by
  simp [E, Function.comp_def]

private lemma E_scale (xs : List (A × ℤ)) (g : A → B) (c : ℤ) (f : B → V) :
    E (xs.map fun t => (g t.1, c * t.2)) f = c • E xs (fun x => f (g x)) := by
  induction xs with
  | nil => simp [E]
  | cons t xs ih =>
    rcases t with ⟨x,d⟩
    simp only [List.map_cons, E_cons, ih, smul_add, mul_smul]

private lemma E_bind (xs : List (A × ℤ)) (g : A → List (B × ℤ)) (f : B → V) :
    E (xs.flatMap fun t => (g t.1).map fun u => (u.1, u.2 * t.2)) f =
      E xs (fun x => E (g x) f) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    rcases t with ⟨x,c⟩
    rw [List.flatMap_cons, E_append, ih, E_cons]
    congr 1
    simpa only [mul_comm c, id_eq] using E_scale (g x) id c f

private lemma E_congr {xs : List (A × ℤ)} {f g : A → V}
    (h : ∀ x c, (x,c) ∈ xs → f x = g x) : E xs f = E xs g := by
  unfold E
  congr 1
  exact List.map_congr_left (fun ⟨x,c⟩ hx => congrArg (c • ·) (h x c hx))

private lemma E_add (xs : List (A × ℤ)) (f g : A → V) :
    E xs (fun x => f x + g x) = E xs f + E xs g := by
  induction xs with
  | nil => simp [E]
  | cons t xs ih =>
    rcases t with ⟨x,c⟩
    simp only [E_cons, smul_add, ih]
    abel

private lemma E_smul (xs : List (A × ℤ)) (c : ℤ) (f : A → V) :
    E xs (fun x => c • f x) = c • E xs f := by
  induction xs with
  | nil => simp [E]
  | cons t xs ih =>
    rcases t with ⟨x,d⟩
    simp only [E_cons, ih, smul_add, smul_comm d c]

private lemma E_zero (xs : List (A × ℤ)) : E xs (fun _ => (0 : V)) = 0 := by
  induction xs with
  | nil => rfl
  | cons t xs ih => rcases t with ⟨a,c⟩; rw [E_cons, ih, smul_zero, add_zero]

private lemma E_swap (xs : List (A × ℤ)) (ys : List (B × ℤ)) (f : A → B → V) :
    E xs (fun x => E ys (f x)) = E ys (fun y => E xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (E_zero ys).symm
  | cons t xs ih =>
    rcases t with ⟨x,c⟩
    simp only [E_cons, ih, E_add, E_smul]

private lemma E_linear (xs : List (A × ℤ)) (T : V →ₗ[ℤ] W) (f : A → V) :
    T (E xs f) = E xs (fun x => T (f x)) := by
  induction xs with
  | nil => exact map_zero T
  | cons t xs ih => rcases t with ⟨a,c⟩; rw [E_cons, map_add, ih, map_smul, E_cons]

private lemma I_nil (f : List A → V) : I [] f = f [] := by
  simp [I, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave, E]

private lemma I_cons (l : List A) (ls : List (List A)) (f : List A → V) :
    I (l :: ls) f = I ls (fun r => S l r f) := by
  unfold I S
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave]
  exact E_bind _ (fun r => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle (fun _ => 0) l r) _

private lemma S_nil (r : List A) (f : List A → V) : S [] r f = f r := by
  unfold S OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]
  simp [E]

private lemma S_nil' (l : List A) (f : List A → V) : S l [] f = f l := by
  cases l with
  | nil => exact S_nil _ _
  | cons a as =>
    unfold S OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]
    simp [E]

private lemma S_cons (a b : A) (l r : List A) (f : List A → V) :
    S (a :: l) (b :: r) f =
      S l (b :: r) (fun x => f (a::x)) +
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length + 1) • S (a :: l) r (fun x => f (b::x)) := by
  unfold S OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle, E_append]
  have hw : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight (fun _ : A => 0) (a :: l) = l.length + 1 := by
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight, List.map_const', List.sum_replicate, add_comm]
  simp only [hw, zero_add, mul_one, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]
  congr 1
  · exact E_map _ (List.cons a) _
  · exact E_scale _ (List.cons b) _ _

private lemma S_congr {l r : List A} {f g : List A → V}
    (h : ∀ x, x.Perm (l ++ r) → f x = g x) : S l r f = S l r g :=
  E_congr (fun x c hm => h x (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle_perm _ _ (x,c) hm))

private lemma I_congr {ls : List (List A)} {f g : List A → V}
    (h : ∀ x, x.Perm ls.flatten → f x = g x) : I ls f = I ls g :=
  E_congr (fun x c hm => h x (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave_perm _ (x,c) hm))

private lemma sign_add (n m : ℕ) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (n + m) = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign n * OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign m :=
  pow_add _ n m

private lemma sign_succ (n : ℕ) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (n + 1) = -OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign n := by
  simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign, pow_succ]

private lemma sign_sq (n : ℕ) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign n * OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign n = 1 := by
  simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign, ← mul_pow]

private lemma sign_zero : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign 0 = 1 := by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]

private lemma S_add (l r : List A) (f g : List A → V) :
    S l r (fun x => f x + g x) = S l r f + S l r g := E_add _ _ _

private lemma S_neg (l r : List A) (f : List A → V) :
    S l r (fun x => -f x) = -S l r f := by
  simpa only [S, neg_smul, one_smul] using
    E_smul (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.shuffle (fun _ : A => 0) l r) (-1) f

private lemma S_sub (l r : List A) (f g : List A → V) :
    S l r (fun x => f x - g x) = S l r f - S l r g := by
  simp only [sub_eq_add_neg, S_add, S_neg]

private lemma S_smul (l r : List A) (c : ℤ) (f : List A → V) :
    S l r (fun x => c • f x) = c • S l r f := E_smul _ _ _

private lemma S_zero (l r : List A) : S l r (fun _ => (0 : V)) = 0 := E_zero _

private lemma S_len (l r : List A) (f : List A → V) :
    S l r (fun x => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (x.length + 1) • f x) =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length + r.length + 1) • S l r f := by
  rw [← S_smul]
  apply S_congr
  intro x h
  rw [h.length_eq, List.length_append]

private lemma S_map (g : A → B) (l r : List A) (f : List B → V) :
    S (l.map g) (r.map g) f = S l r (fun x => f (x.map g)) := by
  induction l generalizing r f with
  | nil => simp only [List.map_nil, S_nil]
  | cons a l il =>
    induction r generalizing f with
    | nil => simp only [List.map_nil, S_nil']
    | cons b r ir =>
      rw [List.map_cons, List.map_cons, S_cons, List.length_map, S_cons a b]
      simp only [List.map_cons]
      congr 1
      · exact il (b::r) _
      · exact congrArg (_ • ·) (ir _)

private lemma I_map (g : A → B) (ls : List (List A)) (f : List B → V) :
    I (ls.map (List.map g)) f = I ls (fun x => f (x.map g)) := by
  induction ls generalizing f with
  | nil => simp only [List.map_nil, I_nil]
  | cons l ls ih =>
    rw [List.map_cons, I_cons, I_cons]
    rw [ih]
    simp only [S_map]

-- Expand by which of the three streams supplies the first element.
private lemma S_assoc (l r t : List A) (f : List A → V) :
    S l r (fun u => S u t f) = S r t (fun v => S l v f) := by
  induction l generalizing r t f with
  | nil => simp only [S_nil]
  | cons a l il =>
    induction r generalizing t f with
    | nil => simp only [S_nil, S_nil']
    | cons b r ir =>
      induction t generalizing f with
      | nil => simp only [S_nil']
      | cons c t it =>
        have hl : S (a::l) (b::r) (fun u => S u (c::t) f) =
            S l (b::r) (fun u => S u (c::t) (fun x => f (a::x))) +
            OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1) • S (a::l) r (fun u => S u (c::t) (fun x => f (b::x))) +
            OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1) • OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (r.length+1) •
              S (a::l) (b::r) (fun u => S u t (fun x => f (c::x))) := by
          rw [S_cons a b, S_cons a b]
          simp only [S_cons a c, S_cons b c, S_add, S_len, List.length_cons]
          rw [show l.length + (r.length+1) + 1 = l.length+1 + (r.length+1) by omega,
              show l.length+1 + r.length + 1 = l.length+1 + (r.length+1) by omega,
              sign_add (l.length+1) (r.length+1)]
          simp only [mul_smul, smul_add]
          rw [smul_comm (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (r.length+1)) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1))]
          abel
        rw [hl, il, ir, it]
        rw [S_cons b c, S_cons b c]
        simp only [S_cons a b, S_cons a c, S_add, S_smul, smul_add,
          smul_comm (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (r.length+1)) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1))]
        abel

private lemma I_append (ls rs : List (List A)) (f : List A → V) :
    I (ls ++ rs) f = I ls (fun l => I rs (fun r => S l r f)) := by
  induction ls generalizing f with
  | nil => simp only [List.nil_append, I_nil, S_nil]
  | cons l ls ih =>
    rw [List.cons_append, I_cons, ih, I_cons]
    apply I_congr
    intro t _
    simp only [← S_assoc]
    exact E_swap _ _ (fun r z => S z r f)

private lemma S_comm (l r : List A) (f : List A → V) :
    S l r f = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length * r.length) • S r l f := by
  induction l generalizing r f with
  | nil => simp [S_nil, S_nil', sign_zero]
  | cons a l il =>
    induction r generalizing f with
    | nil => simp [S_nil, S_nil', sign_zero]
    | cons b r ir =>
      rw [S_cons a b, S_cons b a, il, ir, smul_add, add_comm]
      simp only [List.length_cons, ← mul_smul, ← sign_add]
      rw [show l.length + 1 + (l.length + 1) * r.length = (l.length+1)*(r.length+1)
            by ring,
          show (l.length+1)*(r.length+1) + (r.length+1) =
            l.length*(r.length+1) + ((r.length+1) + (r.length+1)) by ring,
          sign_add (l.length*(r.length+1)), sign_add (r.length+1), sign_sq, mul_one]

private lemma I_smul (ls : List (List A)) (c : ℤ) (f : List A → V) :
    I ls (fun x => c • f x) = c • I ls f := E_smul _ _ _

private lemma I_add (ls : List (List A)) (f g : List A → V) :
    I ls (fun x => f x + g x) = I ls f + I ls g := E_add _ _ _

section Boundary

variable {A : Type} [AddCommGroup A]

-- D is the negative nerve boundary. Subtracting both unmerged terms
-- makes the recursion telescope, including the two endpoint terms.
private def mergeTerm (a b : A) (f : List A → V) (l : List A) : V :=
  f ((a+b)::l) - f (a::l) - f (b::l)

private def M (a : A) (l : List A) (f : List A → V) : V :=
  match l with
  | [] => 0
  | b::r => mergeTerm a b f r

private def D : List A → (List A → V) → V
  | [], _ => 0
  | a::l, f => M a l f - D l (fun x => f (a::x))

private lemma merge_comm (a b : A) (f : List A → V) :
    mergeTerm b a f = mergeTerm a b f := by
  funext l
  unfold mergeTerm
  rw [add_comm b a]
  abel

private lemma M_left (a b : A) (l r : List A) (f : List A → V) :
    S l (b::r) (fun z => M a z f) =
      M a l (fun x => S x (b::r) f) +
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • (S l r (mergeTerm a b f) -
        M a l (fun x => S x r (fun z => f (b::z)))) := by
  cases l with
  | nil => simp only [S_nil, M, List.length_nil, sign_zero, sub_zero, zero_add, one_smul]
  | cons x l =>
    rw [S_cons]
    rw [show mergeTerm a b f = fun z => f ((a+b)::z) - f (a::z) - f (b::z) from rfl]
    simp only [M, mergeTerm, S_sub, List.length_cons, S_cons (a+x) b, S_cons a b,
      S_cons x b, smul_sub]
    abel

private lemma M_right (a b : A) (l r : List A) (f : List A → V) :
    S (a::l) r (fun z => M b z f) =
      S l r (mergeTerm b a f) +
      (M b r (fun y => S (a::l) y f) -
        M b r (fun y => S l y (fun z => f (a::z)))) := by
  cases r with
  | nil => simp only [S_nil', M, sub_zero, add_zero]
  | cons x r =>
    rw [S_cons]
    rw [show mergeTerm b a f = fun z => f ((b+a)::z) - f (b::z) - f (a::z) from rfl]
    simp only [M, mergeTerm, S_sub, S_cons a (b+x), S_cons a b,
      S_cons a x, smul_sub]
    abel

end Boundary

section
variable {A : Type} [AddCommGroup A]

private lemma D_sign (xs : List A) (f : List A → V) :
    D xs (fun l => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • f l) = -(OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign xs.length • D xs f) := by
  induction xs generalizing f with
  | nil => simp [D]
  | cons a xs ih =>
    have dh (ys : List A) (g : List A → V) (c : ℤ) :
        D ys (fun z => c • g z) = c • D ys g := by
      induction ys generalizing g with
      | nil => simp [D]
      | cons b ys ik =>
        rw [D, D, ik (fun z => g (b :: z))]
        cases ys <;> simp only [M, mergeTerm, smul_sub, smul_zero]
    rw [D, D, List.length_cons, sign_succ, neg_smul, neg_neg, smul_sub]
    congr 1
    · cases xs <;> simp only [M, mergeTerm, List.length_cons, smul_sub, smul_zero]
    · have h := ih (fun z => f (a :: z))
      simp only [List.length_cons, sign_succ, neg_smul]
      rw [show D xs (fun z => -(OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign z.length • f (a :: z))) =
          (-1 : ℤ) • D xs (fun z => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign z.length • f (a :: z)) by
            rw [← dh]; simp, h, neg_smul, one_smul, neg_neg]

end

section
variable {A : Type} [AddCommGroup A]

private lemma D_add (l : List A) (f g : List A → V) :
    D l (fun x => f x + g x) = D l f + D l g := by
  induction l generalizing f g with
  | nil => simp [D]
  | cons a l ih =>
    rw [D, D, D, ih (fun x => f (a::x)) (fun x => g (a::x))]
    cases l <;> simp only [M, mergeTerm] <;> abel

private lemma D_smul (l : List A) (c : ℤ) (f : List A → V) :
    D l (fun x => c • f x) = c • D l f := by
  induction l generalizing f with
  | nil => simp [D]
  | cons a l ih =>
    rw [D, D, ih (fun z => f (a::z))]
    cases l <;> simp only [M, mergeTerm, smul_sub, smul_zero]

private lemma D_succ (l : List A) (f : List A → V) :
    D l (fun x => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (x.length+1) • f x) = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • D l f := by
  simp only [sign_succ, neg_smul]
  rw [show D l (fun x => -(OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign x.length • f x)) =
        (-1 : ℤ) • D l (fun x => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign x.length • f x) by rw [← D_smul]; simp,
    D_sign, neg_smul, one_smul, neg_neg]

-- The two mixed merges occur with opposite signs. The remaining terms
-- are the two factors of the graded Leibniz rule.
private lemma D_shuffle (l r : List A) (f : List A → V) :
    S l r (fun z => D z f) =
      D l (fun x => S x r f) + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • D r (fun y => S l y f) := by
  induction l generalizing r f with
  | nil => simp only [S_nil, D, List.length_nil, sign_zero, one_smul, zero_add]
  | cons a l il =>
    induction r generalizing f with
    | nil => simp only [S_nil', D, smul_zero, add_zero]
    | cons b r ir =>
      rw [S_cons a b]
      simp only [D, S_sub]
      rw [M_left, M_right, merge_comm a b, il, ir]
      simp only [D, S_cons a b, D_add, D_succ, D_smul]
      simp only [List.length_cons, smul_add, smul_sub, ← mul_smul, sign_sq, one_smul]
      simp only [sign_succ, neg_smul]
      abel

end

section
variable {A : Type} [AddCommGroup A]

-- The augmentation product omits a zero sum. We only require the test
-- function to kill zero entries in the degree of the output.
private lemma D_word (m : ℤ →+ A) (w : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Word) (f : List A → V)
    (h : ∀ z : List A, z.length + 1 = w.length → (0 : A) ∈ z → f z = 0) :
    D (w.map m) f = E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w) (fun x => f (x.map m)) := by
  induction w generalizing f with
  | nil =>
    unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.groupDifferential₁ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary]
    rfl
  | cons a w ih =>
    have hw : D (w.map m) (fun l => f (m a :: l)) =
        E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep w) (fun x => f (m a :: x.map m)) :=
      ih _ (fun z hz h0 => h _ (by simp [hz]) (List.mem_cons_of_mem _ h0))
    rw [List.map_cons, D, hw]
    unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.wordStep OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.TripleModel.groupDifferential₁ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
    conv_rhs => rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barBoundary.eq_def]
    simp only [List.map_nil, List.nil_append, E_append, pow_zero]
    rw [E_scale _ (List.cons a) (-1)]
    simp only [neg_smul, one_smul, List.map_cons]
    cases w with
    | nil => simp [M, E]
    | cons b w =>
      have h0 := h (0 :: w.map m) (by simp) (by simp)
      simp only [M, mergeTerm, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.augmentationMul, List.map_cons, ← map_add]
      split <;> rename_i he <;> simp [E, he, h0] <;> abel

end

-- R and G label the individual streams, with the label origins shifted
-- by recursion. This also lets us change the labels before shuffling.
private def R (m : ℕ → ℤ → A) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row → List (List A)
  | [] => []
  | w::u => w.map (m 0) :: R (fun j => m (j+1)) u

private def G (m : ℕ → ℕ → ℤ → A) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid → List (List A)
  | [] => []
  | u::g => R (m 0) u ++ G (fun i => m (i+1)) g

private lemma R_len (m : ℕ → ℤ → A) (u : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) :
    (R m u).flatten.length = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength u := by
  induction u generalizing m with
  | nil => rfl
  | cons w u ih =>
    rw [R, List.flatten_cons, List.length_append, List.length_map, ih]
    rfl

private lemma G_len (m : ℕ → ℕ → ℤ → A) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) :
    (G m g).flatten.length = (g.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum := by
  induction g generalizing m with
  | nil => rfl
  | cons u g ih =>
    rw [G, List.flatten_append, List.length_append, R_len, ih]
    rfl

private lemma R_eq (m : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event → A) (i j : ℕ) (u : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) :
    (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams i j u).map (List.map m) = R (fun k a => m (i,j+k,a)) u := by
  induction u generalizing j with
  | nil => rfl
  | cons w u ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams, R, List.map_cons, List.map_map, ih]
    simp only [Function.comp_def, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private lemma G_eq (m : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event → A) (i : ℕ) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) :
    (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams i g).map (List.map m) = G (fun k j a => m (i+k,j,a)) g := by
  induction g generalizing i with
  | nil => rfl
  | cons u g ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams, G, List.map_append, R_eq, ih]
    simp only [Nat.zero_add, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

private lemma I_G (m : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event → A) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (f : List A → V) :
    I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (fun l => f (l.map m)) =
    I (G (fun i j a => m (i,j,a)) g) f := by
  rw [← I_map, G_eq]
  simp only [Nat.zero_add]

private lemma I_swap (ls rs : List (List A)) (f : List A → List A → V) :
    I ls (fun x => I rs (fun y => f x y)) =
    I rs (fun y => I ls (fun x => f x y)) := E_swap _ _ _

private lemma IE_swap (ls : List (List A)) (xs : List (B × ℤ)) (f : List A → B → V) :
    I ls (fun x => E xs (fun y => f x y)) =
    E xs (fun y => I ls (fun x => f x y)) := E_swap _ _ _

private lemma I_single (l : List A) (f : List A → V) : I [l] f = f l := by
  rw [I_cons, I_nil, S_nil']

section
variable {A : Type} [AddCommGroup A]

private lemma D_append (ls rs : List (List A)) (f : List A → V) :
    I (ls ++ rs) (fun z => D z f) =
      I rs (fun y => I ls (fun x => D x (fun u => S u y f))) +
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign ls.flatten.length • I ls (fun x => I rs (fun y => D y (fun v => S x v f))) := by
  rw [I_append]
  simp only [D_shuffle, I_add, I_smul]
  rw [I_swap ls rs (fun x y => D x (fun u => S u y f))]
  congr 1
  rw [← I_smul]
  apply I_congr
  intro l h
  rw [h.length_eq]

private lemma zero_transport (l : List A) (n : ℕ) (f : List A → V)
    (h : ∀ z : List A, z.length + 1 = n + l.length → (0 : A) ∈ z → f z = 0)
    (x : List A) (hx : x.length + 1 = n) (h0 : (0 : A) ∈ x) : S x l f = 0 := by
  rw [← S_zero x l]
  apply S_congr
  intro z hz
  exact h z (by rw [hz.length_eq, List.length_append]; omega)
    (hz.mem_iff.mpr (List.mem_append_left _ h0))

private lemma zero_transport' (l : List A) (n : ℕ) (f : List A → V)
    (h : ∀ z : List A, z.length + 1 = l.length + n → (0 : A) ∈ z → f z = 0)
    (x : List A) (hx : x.length + 1 = n) (h0 : (0 : A) ∈ x) : S l x f = 0 := by
  rw [← S_zero l x]
  apply S_congr
  intro z hz
  exact h z (by rw [hz.length_eq, List.length_append]; omega)
    (hz.mem_iff.mpr (List.mem_append_right _ h0))

private lemma D_row (m : ℕ → ℤ →+ A) (u : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (f : List A → V)
    (h : ∀ z : List A, z.length + 1 = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength u → (0 : A) ∈ z → f z = 0) :
    I (R (fun j => m j) u) (fun x => D x f) =
    E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep u) (fun v => I (R (fun j => m j) v) f) := by
  induction u generalizing m f with
  | nil => rw [R, I_nil]; rfl
  | cons w u ih =>
    let L := R (fun j => ⇑(m (j+1))) u
    change I ([w.map (m 0)] ++ L) (fun x => D x f) = _
    rw [D_append, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep, E_append]
    conv_rhs =>
      lhs
      rw [E_map _ (List.cons · u)]
    conv_rhs =>
      rhs
      rw [E_scale _ (List.cons w)]
    simp only [I_single, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map,
      R]
    simp only [I_cons (List.map _ _)]
    dsimp only [L]
    congr 1
    · rw [← IE_swap]
      apply I_congr
      intro y hy
      apply D_word
      apply zero_transport
      rw [hy.length_eq, R_len]
      exact h
    · congr 1
      apply ih (fun j => m (j+1))
      apply zero_transport'
      rw [List.length_map]
      exact h

private lemma D_grid (m : ℕ → ℕ → ℤ →+ A) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (f : List A → V)
    (h : ∀ z : List A, z.length + 1 = (g.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum → (0 : A) ∈ z → f z = 0) :
    I (G (fun i j => m i j) g) (fun x => D x f) =
    E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep g) (fun v => I (G (fun i j => m i j) v) f) := by
  induction g generalizing m f with
  | nil => rw [G, I_nil]; rfl
  | cons u g ih =>
    rw [G, D_append, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep, E_append, R_len]
    conv_rhs =>
      lhs
      rw [E_map _ (List.cons · g)]
    conv_rhs =>
      rhs
      rw [E_scale _ (List.cons u)]
    simp only [G, I_append]
    congr 1
    · trans I (G (fun i j => ⇑(m (i+1) j)) g)
        (fun y => E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep u) (fun v => I (R (fun j => ⇑(m 0 j)) v) (fun x => S x y f)))
      · apply I_congr
        intro y hy
        apply D_row (m 0)
        apply zero_transport
        rw [hy.length_eq, G_len]
        exact h
      rw [IE_swap]
      apply E_congr
      intro v _ _
      exact I_swap _ _ (fun r l => S l r f)
    · rw [← IE_swap]
      congr 1
      apply I_congr
      intro x hx
      apply ih (fun i => m (i+1))
      apply zero_transport'
      rw [hx.length_eq, R_len]
      exact h

end

section Faces
variable {A : Type} [AddCommGroup A]

-- Delete vertex i of a path of increments by adding the adjacent pair
-- or dropping the first or last increment at an endpoint.
private def face : ℕ → List A → List A
  | _, [] => []
  | 0, _::l => l
  | 1, [_] => []
  | 1, a::b::l => (a+b)::l
  | n+2, a::l => a::face (n+1) l

private lemma face_length (l : List A) (i : ℕ) (hi : i ≤ l.length) :
    (face i l).length = l.length - 1 := by
  induction l generalizing i with
  | nil => simp [face]
  | cons a l ih =>
    cases i with
    | zero => simp [face]
    | succ i =>
      cases i with
      | zero => cases l <;> simp [face]
      | succ i =>
        rw [List.length_cons] at hi
        rw [face, List.length_cons, ih _ (by omega), List.length_cons]
        omega

private def pref (l : List A) (k : ℕ) := (l.take k).sum

private lemma pref_cons (a : A) (l : List A) (k : ℕ) :
    pref (a::l) (k+1) = a + pref l k := by simp [pref]

private lemma face_pref (l : List A) (i k : ℕ) (hk : k < l.length) :
    pref (face (i+1) l) k = pref l (if k ≤ i then k else k+1) := by
  induction l generalizing i k with
  | nil => simp [face, pref]
  | cons a l ih =>
    cases k with
    | zero => simp [pref]
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      cases i with
      | zero =>
        cases l with
        | nil => simp at hk
        | cons b l => simp [face, pref_cons, add_assoc]
      | succ i =>
        rw [face, pref_cons, ih i k hk]
        simp only [Nat.succ_le_succ_iff]
        split <;> simp [pref_cons]

private lemma D_faces (a : A) (l : List A) (f : List A → V) :
    D (a::l) f =
      - (∑ i : Fin (l.length + 2), OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign i.val • f (face i.val (a::l))) := by
  induction l generalizing a f with
  | nil =>
    simp [Fin.sum_univ_succ, face, D, M, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]
  | cons b l ih =>
    have hn := ih b (fun z => f (a::z))
    rw [Fin.sum_univ_succ] at hn
    rw [D, hn, List.length_cons]
    conv_rhs =>
      arg 1
      rw [Fin.sum_univ_succ]
      rhs
      rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, face, M, mergeTerm, sign_succ, sign_zero,
      one_smul, neg_smul, neg_neg, Finset.sum_neg_distrib]
    abel

end Faces

private lemma cell_eq {x y : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell}
    (hp : x.1 = y.1) (hq : x.2.1 = y.2.1) (hr : x.2.2.1 = y.2.2.1)
    (h : ∀ (i j k : ℕ) (hi : i ≤ x.1) (hj : j ≤ x.2.1) (hk : k ≤ x.2.2.1)
          (hi' : i ≤ y.1) (hj' : j ≤ y.2.1) (hk' : k ≤ y.2.2.1),
      x.2.2.2.val ⟨i, Nat.lt_succ_of_le hi⟩ ⟨j,Nat.lt_succ_of_le hj⟩ ⟨k,Nat.lt_succ_of_le hk⟩ =
      y.2.2.2.val ⟨i, Nat.lt_succ_of_le hi'⟩ ⟨j,Nat.lt_succ_of_le hj'⟩ ⟨k,Nat.lt_succ_of_le hk'⟩) : x = y := by
  obtain ⟨p,q,r,a⟩ := x
  obtain ⟨p',q',r',b⟩ := y
  change p = p' at hp
  change q = q' at hq
  change r = r' at hr
  subst p' q' r'
  suffices a = b by rw [this]
  apply Subtype.ext
  funext i j k
  exact h _ _ _ (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
    (Nat.le_of_lt_succ k.isLt)

-- Each event increments the cumulative matrix on a rectangle. The third
-- coordinate of the cube records the successive prefix sums.
-- See also the increment interpretation in the historical lemma
-- innerFaces_lmapDomain_incCell in the following public proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/mo-106971.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4.lean
private abbrev MatrixInc := ℕ → ℕ → ℤ

private def incr (i j : ℕ) : ℤ →+ MatrixInc where
  toFun a := fun u v => if i < u ∧ j < v then a else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; split <;> simp

private def atIJ (i j : ℕ) : MatrixInc →+ ℤ where
  toFun m := if i = 0 ∨ j = 0 then 0 else m i j
  map_zero' := by simp
  map_add' := by intros; split <;> simp

private def matrixCell (p q : ℕ) (l : List MatrixInc) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell :=
  ⟨p, q, l.length, ⟨fun i j k => atIJ i.val j.val (pref l k.val),
    by intros; simp [atIJ], by intros; simp [atIJ], by intros; simp [pref]⟩⟩

private def eventInc (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) := incr e.1 e.2.1 e.2.2

private lemma sum_event (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (i j : ℕ) :
    atIJ i j (l.map eventInc).sum =
      (l.filterMap fun (u,v,a) => if u < i ∧ v < j then some a else none).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨u,v,a⟩ := e
    rw [List.map_cons, List.sum_cons, map_add, ih, List.filterMap_cons]
    by_cases h : u < i ∧ v < j
    · simp [h, atIJ, eventInc, incr, Nat.ne_of_gt (Nat.zero_lt_of_lt h.1),
        Nat.ne_of_gt (Nat.zero_lt_of_lt h.2)]
    · simp [h, atIJ, eventInc, incr]

private lemma event_matrix (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q l = matrixCell p q (l.map eventInc) := by
  refine cell_eq rfl rfl (by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell, matrixCell]) ?_
  intro i j k _ _ _ _ _ _
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell, matrixCell, pref, ← List.map_take, sum_event]

private lemma matrix_zero (p q : ℕ) (l : List MatrixInc) (hz : 0 ∈ l) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate (matrixCell p q l) := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hz
  refine Or.inr (Or.inr ⟨⟨k,hk⟩, ?_⟩)
  intro i j
  change atIJ i.val j.val (pref l k) = atIJ i.val j.val (pref l (k+1))
  simp only [pref, List.take_add_one, List.getElem?_eq_getElem hk, he,
    Option.toList_some, List.sum_append, List.sum_singleton, add_zero]

private lemma skip_val {n : ℕ} (i : Fin (n+1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  split
  · rename_i h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rename_i h
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    rfl

private lemma third_pull (p q : ℕ) (a : MatrixInc) (l : List MatrixInc)
    (n : Fin (l.length+2)) :
    (⟨p,q,l.length,OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull (matrixCell p q (a::l)).2.2.2 id id n.succAbove⟩ : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell) =
      matrixCell p q (face n.val (a::l)) := by
  refine cell_eq rfl rfl ?_ ?_
  · change l.length = (face n.val (a::l)).length
    rw [face_length _ _ (Nat.le_of_lt_succ n.isLt), List.length_cons, Nat.add_sub_cancel]
  intro i j k hi hj hk _ _ _
  change k ≤ l.length at hk
  have hz (x : MatrixInc) : atIJ 0 j x = 0 := by simp [atIJ]
  have hz' (u : ℕ) (x : MatrixInc) : atIJ u 0 x = 0 := by simp [atIJ]
  cases n using Fin.cases with
  | zero =>
    simp only [Fin.succAbove_zero, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box, matrixCell, id_eq, Fin.val_zero, Fin.val_succ,
      hz, hz', sub_zero, add_zero, face, pref_cons, map_add]
    simp [pref]
  | succ n =>
    simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box, matrixCell, id_eq, Fin.val_zero, hz, hz', sub_zero, add_zero,
      skip_val, Fin.val_succ, Nat.lt_succ_iff, Nat.zero_le, ↓reduceIte,
      face_pref (a::l) n.val k (Nat.lt_succ_of_le hk)]
    simp [pref]

private abbrev CC := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell →₀ ℤ

private def unitC (x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell) : CC := Finsupp.single x 1

private lemma oneC (x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell) (d : ℤ) : Finsupp.single x d = d • unitC x := by
  simp [unitC, Finsupp.smul_single]

private lemma third_matrix (p q : ℕ) (l : List MatrixInc) (T : CC →ₗ[ℤ] V) :
    T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces (matrixCell p q l)) =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q) • D l (fun z => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign z.length • T (unitC (matrixCell p q z))) := by
  rw [D_sign _ (fun z => T (unitC (matrixCell p q z)))]
  cases l with
  | nil => simp [D, matrixCell, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces]
  | cons a l =>
    rw [D_faces]
    change T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1) •
      (∑ i : Fin (l.length+2), Finsupp.single
        (⟨p,q,l.length,OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull (matrixCell p q (a::l)).2.2.2 id id i.succAbove⟩ : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell)
        (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q+i.val)))) = _
    simp only [List.length_cons, third_pull, oneC, sign_add (p+q), mul_smul, map_smul,
      map_sum, smul_neg, neg_neg, ← Finset.smul_sum]
    rw [smul_comm (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (l.length+1)) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q))]

private def valC (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) : CC :=
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • unitC (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q l)

private def gridC (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) : CC := I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (valC g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g))

private lemma grid_single (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (Finsupp.single g 1) = gridC g := by
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle, Finsupp.linearCombination_single, one_smul]
  unfold gridC I E valC
  dsimp only
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨l,c⟩ _
  simp only [oneC, mul_smul]
  rw [smul_comm]

private lemma linear_I (ls : List (List A)) (T : V →ₗ[ℤ] W) (f : List A → V) :
    T (I ls f) = I ls (fun z => T (f z)) := E_linear _ _ _

private lemma linear_E (xs : List (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid × ℤ)) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle ((xs.map fun (g,c) => Finsupp.single g c).sum) = E xs gridC := by
  induction xs with
  | nil => simp [E]
  | cons t xs ih =>
    obtain ⟨g,c⟩ := t
    have hs : (Finsupp.single g c : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid →₀ ℤ) = c • Finsupp.single g (1 : ℤ) := by
      simp [Finsupp.smul_single]
    rw [List.map_cons, List.sum_cons, map_add, ih, E_cons]
    simp only [hs, map_smul, grid_single]

private lemma row_shape (u v : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (c : ℤ) (h : (v,c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep u) :
    v.length = u.length := by
  induction u generalizing v c with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep] at h
  | cons w u ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStep] at h
    rcases List.mem_append.mp h with hm | hm
    · obtain ⟨⟨w',d⟩,_,e⟩ := List.mem_map.mp hm
      cases e
      rfl
    · obtain ⟨⟨v',d⟩,hv,e⟩ := List.mem_map.mp hm
      cases e
      simp [ih v' d hv]

private lemma grid_shape (g v : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (c : ℤ) (h : (v,c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep g) :
    v.length = g.length ∧ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width v = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by
  induction g generalizing v c with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h
  | cons u g ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep] at h
    rcases List.mem_append.mp h with hm | hm
    · obtain ⟨⟨u',d⟩,hu,e⟩ := List.mem_map.mp hm
      cases e
      exact ⟨rfl, by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width, row_shape u u' c hu]⟩
    · obtain ⟨⟨v',d⟩,hv,e⟩ := List.mem_map.mp hm
      cases e
      exact ⟨by simp [(ih v' d hv).1], rfl⟩

private def faceMap (f : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell → CC) := Finsupp.linearCombination ℤ f

private lemma faceMap_I (f : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell → CC) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) :
    faceMap f (gridC g) =
      I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (fun z => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign z.length • f (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) z)) := by
  rw [gridC, linear_I]
  simp only [faceMap, valC, unitC, map_smul, Finsupp.linearCombination_single, one_smul]

private lemma inner_comparison (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (T : CC →ₗ[ℤ] V)
    (ht : ∀ x ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1), T x = 0) :
    T (faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces (gridC g)) =
      T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (g.length + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) • E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep g) gridC) := by
  let p := g.length
  let q := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g
  let f := fun z => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (List.length z) • T (unitC (matrixCell p q z))
  have hz : ∀ z : List MatrixInc, z.length + 1 = (g.map OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength).sum → 0 ∈ z → f z = 0 := by
    intro z he hz
    have h : T (unitC (matrixCell p q z)) = 0 := by
      apply ht
      apply Finsupp.single_mem_supported
      exact ⟨show g.length + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g + z.length = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1 by unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree; omega,
        matrix_zero p q z hz⟩
    simp [f,h]
  rw [faceMap_I, linear_I]
  trans I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (fun z => OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q) • D (z.map eventInc) f)
  · apply I_congr
    intro z _
    rw [event_matrix]
    simpa only [List.length_map, p, q, f] using third_matrix g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) (z.map eventInc) T
  rw [I_smul, I_G eventInc g (fun z => D z f), map_smul, E_linear]
  change OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q) • I (G (fun i j => ⇑(incr i j)) g) (fun z => D z f) = _
  rw [D_grid incr g f hz]
  apply congrArg (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+q) • ·)
  apply E_congr
  intro v c hv
  obtain ⟨hp,hq⟩ := grid_shape g v c hv
  change I (G (fun i j a => eventInc (i,j,a)) v) f = T (gridC v)
  rw [← I_G eventInc, gridC, linear_I]
  apply I_congr
  intro z _
  simp only [valC, f, List.length_map, hp, hq, event_matrix, map_smul, p, q]

-- An internal face identifies two consecutive indices. Relabel first,
-- then associate the two shuffles belonging to the merged entry.
private def shrink (n a : ℕ) := if a ≤ n then a else a-1

private lemma shrink_succ (n a : ℕ) : shrink (n+1) (a+1) = shrink n a + 1 := by
  unfold shrink
  split <;> split <;> omega

private def colpair (j : ℕ) (r : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) : List (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row × ℤ) :=
  (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle r[j]! r[j+1]!).map fun (w,c) => (r.take j ++ w :: r.drop (j+2), c)

private lemma I_pair (l r : List A) (ls : List (List A)) (f : List A → V) :
    I (l::r::ls) f = S l r (fun x => I (x::ls) f) := by
  rw [I_cons, I_cons]
  simp only [← S_assoc, I_cons]
  exact E_swap _ _ (fun z x => S x z f)

private lemma R_shrink (j : ℕ) (m : ℕ → ℤ → A) (r : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (hj : j+1 < r.length)
    (f : List A → V) :
    I (R (fun k => m (shrink j k)) r) f =
      E (colpair j r) (fun u => I (R m u) f) := by
  induction j generalizing r m f with
  | zero =>
    obtain _ | ⟨a,r⟩ := r
    · simp at hj
    obtain _ | ⟨b,r⟩ := r
    · simp at hj
    have he : (fun k : ℕ => m (shrink 0 (k+1+1))) = fun k => m (k+1) := by
      funext k
      simp [shrink]
    rw [R, R, he, I_pair]
    change S (a.map (m 0)) (b.map (m 0)) _ = _
    rw [S_map]
    change S a b _ = E ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle a b).map (fun t => (t.1::r,t.2))) _
    rw [E_map _ (List.cons · r)]
    simp only [R]
    rfl
  | succ j ih =>
    obtain _ | ⟨a,r⟩ := r
    · simp at hj
    have h : colpair (j+1) (a::r) = (colpair j r).map (fun t => (a::t.1,t.2)) := by
      simp [colpair, List.map_map, Function.comp_def, getElem!_def]
    rw [h, E_map _ (List.cons a), R, I_cons]
    simp only [R, I_cons, shrink_succ]
    exact ih (fun k => m (k+1)) r (by simpa using hj) (fun z => S (a.map (m 0)) z f)

private lemma E_choices (xs : List (A × ℤ)) (ys : List (List (A × ℤ))) (f : List A → V) :
    E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (xs::ys)) f =
      E xs (fun x => E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices ys) (fun l => f (x::l))) := by
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices]
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨x,c⟩ := t
    rw [List.flatMap_cons, E_append, E_cons, ih]
    congr 1
    exact E_scale _ (List.cons x) c f

private lemma G_shrink_col (j : ℕ) (m : ℕ → ℕ → ℤ → A) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid)
    (hj : ∀ r ∈ g, j+1 < List.length r) (f : List A → V) :
    I (G (fun i k => m i (shrink j k)) g) f =
      E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (g.map (colpair j))) (fun t => I (G m t) f) := by
  induction g generalizing m f with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices, E, G]
  | cons r g ih =>
    rw [G, I_append, R_shrink j _ _ (hj r (by simp)), List.map_cons, E_choices]
    apply E_congr
    intro u _ _
    simp only [G, I_append]
    rw [← IE_swap]
    apply I_congr
    intro x _
    exact ih (fun i => m (i+1)) (fun r hr => hj r (List.mem_cons_of_mem _ hr)) _

private lemma I_cross (x y : List A) (ls : List (List A)) (f : List A → V) :
    I (x::y::ls) f = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (y.length * x.length) • I (y::x::ls) f := by
  rw [I_pair, I_pair, S_comm x y, Nat.mul_comm x.length]

private lemma I_move (xs : List (List A)) (y : List A) (ls : List (List A)) (f : List A → V) :
    I (xs ++ y::ls) f = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (y.length * xs.flatten.length) • I (y::(xs ++ ls)) f := by
  induction xs generalizing f with
  | nil => simp [sign_zero]
  | cons x xs ih =>
    rw [List.cons_append, I_cons, ih, ← I_cons, I_cross x y, List.cons_append]
    rw [List.flatten_cons, List.length_append, Nat.mul_add, Nat.add_comm, sign_add, mul_smul]

-- For rows, the second head crosses the entire first tail. The product
-- of these signs is precisely the interchange sign.
private lemma zip_merge (m : ℕ → ℤ → A) (a b : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (h : a.length = b.length)
    (ls : List (List A)) (f : List A → V) :
    I (R m a ++ (R m b ++ ls)) f = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange a b) •
      E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (List.zipWith OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle a b)) (fun u => I (R m u ++ ls) f) := by
  induction a generalizing b m f with
  | nil =>
    have : b = [] := by simpa using h.symm
    subst b
    simp [R, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange, sign_zero, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices, E]
  | cons x a ih =>
    obtain _ | ⟨y,b⟩ := b
    · simp at h
    simp only [List.length_cons, Nat.succ.injEq] at h
    rw [R, R, List.cons_append, List.cons_append, I_cons, I_move, ← I_cons, I_pair,
      List.length_map, R_len, S_map, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange, sign_add, mul_smul,
      List.zipWith_cons_cons, E_choices]
    congr 1
    rw [← E_smul]
    apply E_congr
    intro w _ _
    simp only [R, List.cons_append, I_cons]
    exact ih (fun j => m (j+1)) b h _

private def rowpair (i : ℕ) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) : List (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid × ℤ) :=
  (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (List.zipWith OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle g[i]! g[i+1]!)).map fun (u,c) =>
    (g.take i ++ u :: g.drop (i+2), c)

private lemma G_shrink_row (i : ℕ) (m : ℕ → ℕ → ℤ → A) (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid)
    (hi : i+1 < g.length) (h : g[i]!.length = g[i+1]!.length) (f : List A → V) :
    I (G (fun k => m (shrink i k)) g) f =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange g[i]! g[i+1]!) • E (rowpair i g) (fun t => I (G m t) f) := by
  induction i generalizing g m f with
  | zero =>
    obtain _ | ⟨a,g⟩ := g
    · simp at hi
    obtain _ | ⟨b,g⟩ := g
    · simp at hi
    have he : (fun k : ℕ => m (shrink 0 (k+1+1))) = fun k => m (k+1) := by
      funext k
      simp [shrink]
    rw [G, G, he]
    change I (R (m 0) a ++ (R (m 0) b ++ G (fun k => m (k+1)) g)) f =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange a b) • E ((OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (List.zipWith OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle a b)).map
        fun t => (t.1::g,t.2)) _
    rw [E_map _ (List.cons · g)]
    exact zip_merge (m 0) a b h _ f
  | succ i ih =>
    obtain _ | ⟨a,g⟩ := g
    · simp at hi
    have hr : rowpair (i+1) (a::g) = (rowpair i g).map (fun t => (a::t.1,t.2)) := by
      simp [rowpair, List.map_map, Function.comp_def, getElem!_def]
    rw [hr, E_map _ (List.cons a)]
    simp only [G, I_append, shrink_succ]
    rw [← IE_swap, ← I_smul]
    apply I_congr
    intro x _
    exact ih (fun k => m (k+1)) g (by simpa using hi) h _

private lemma choice_length {xs : List (List (A × ℤ))} {l : List A} {c : ℤ}
    (hm : (l,c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices xs) : l.length = xs.length := by
  induction xs generalizing l c with
  | nil => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices] at hm; exact congrArg List.length hm.1
  | cons x xs ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices] at hm
    obtain ⟨⟨a,d⟩,_,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨u,e⟩,hu,he⟩ := List.mem_map.mp h
    cases he
    simp only [List.length_cons, ih hu]

private lemma get_len (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (i : ℕ) (hi : i < g.length) :
    g[i]!.length = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by
  apply (hv.1 _ _).1
  simp [hi, List.getElem_mem]

private lemma col_shape (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (j : ℕ) (hj : j+1 < OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g)
    (v : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (c : ℤ) (hm : (v,c) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices (g.map (colpair j))) :
    v.length = g.length ∧ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width v = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1 := by
  refine ⟨by simpa using choice_length hm, ?_⟩
  obtain _ | ⟨a,g⟩ := g
  · have hw : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width [] = 0 := by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width]; rfl
    omega
  rw [List.map_cons, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices] at hm
  obtain ⟨⟨b,d⟩,hb,h⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨u,e⟩,_,he⟩ := List.mem_map.mp h
  cases he
  obtain ⟨⟨w,k⟩,_,he⟩ := List.mem_map.mp hb
  cases he
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width, List.head!_cons, List.length_append, List.length_take, List.length_cons,
    List.length_drop] at hj ⊢
  omega

private lemma rowpair_shape (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (i : ℕ) (hi : i+1 < g.length)
    (v : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (c : ℤ) (hm : (v,c) ∈ rowpair i g) :
    v.length = g.length - 1 ∧ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width v = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by
  obtain ⟨⟨u,d⟩,hu,he⟩ := List.mem_map.mp hm
  have hlen : u.length = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by
    rw [choice_length hu, List.length_zipWith, get_len g hv i (by omega),
      get_len g hv (i+1) hi, min_self]
  cases he
  constructor
  · simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  · cases i with
    | zero => simpa [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width] using hlen
    | succ i =>
      cases g with
      | nil => simp at hi
      | cons a g => simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width]

private lemma E_range (n : ℕ) (xs : ℕ → List (A × ℤ)) (f : A → V) :
    E ((List.range n).flatMap xs) f = ∑ i : Fin n, E (xs i.val) f := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, E_append, ih, Fin.sum_univ_castSucc]
    simp

private lemma I_sum {n : ℕ} (ls : List (List A)) (f : Fin n → List A → V) :
    I ls (fun x => ∑ i, f i x) = ∑ i, I ls (f i) := by
  unfold I E
  simp only [Finset.smul_sum]
  induction OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave ls with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private def moveCol (j : ℕ) (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event := (e.1, shrink j e.2.1, e.2.2)
private def moveRow (i : ℕ) (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event := (shrink i e.1, e.2.1, e.2.2)

private lemma middle_eval (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) :
    E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep g) gridC =
      ∑ j : Fin (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1), OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (g.length+j.val+1) •
        I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (fun z =>
          valC g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1) (z.map (moveCol j.val))) := by
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep
  rw [E_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1 < OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by omega
  rw [I_G (moveCol j.val) g (valC g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1))]
  have hj' : ∀ r ∈ g, j.val+1 < List.length r := by
    intro r hr
    rwa [(hv.1 r hr).1]
  rw [E_scale _ (fun x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid => x) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (g.length+j.val+1))]
  congr 1
  symm
  refine (G_shrink_col j.val (fun i k a => (i,k,a)) g hj' (valC g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1))).trans ?_
  apply E_congr
  intro v c hm
  obtain ⟨hp,hq⟩ := col_shape g hv j.val hj v c hm
  rw [gridC, hp, hq]
  simpa only [List.map_id, id_eq] using (I_G id v (valC g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g - 1))).symm

private lemma outer_eval (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) :
    E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep g) gridC =
      ∑ i : Fin (g.length - 1), OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (i.val+1) •
        I (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g) (fun z =>
          valC (g.length-1) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) (z.map (moveRow i.val))) := by
  unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep
  rw [E_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val+1 < g.length := by omega
  have hi' : g[i.val]!.length = g[i.val+1]!.length := by
    rw [get_len g hv _ hi, get_len g hv _ (by omega)]
  rw [I_G (moveRow i.val) g (valC (g.length-1) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g))]
  simp only
  rw [E_scale _ (fun u : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row => g.take i.val ++ u :: g.drop (i.val+2)),
      sign_add (i.val+1), mul_smul]
  congr 1
  symm
  refine (G_shrink_row i.val (fun k j a => (k,j,a)) g hi hi' (valC (g.length-1) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g))).trans ?_
  congr 1
  trans E (rowpair i.val g) gridC
  · apply E_congr
    intro v c hm
    obtain ⟨hp,hq⟩ := rowpair_shape g hv i.val hi v c hm
    rw [gridC, hp, hq]
    simpa only [List.map_id, id_eq] using (I_G id v (valC (g.length-1) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g))).symm
  exact E_map _ (fun u : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row => g.take i.val ++ u :: g.drop (i.val+2)) _

-- Validity supplies an event in each deleted row or column, regardless
-- of the interleaving. Its increment becomes zero after restriction.
private lemma row_hit (r : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (j p s : ℕ) (hj : j < r.length) (h : r[j]! ≠ []) :
    ∃ a, (p,s+j,a) ∈ (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams p s r).flatten := by
  induction r generalizing j s with
  | nil => simp at hj
  | cons w r ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams, List.flatten_cons]
    cases j with
    | zero =>
      cases w with
      | nil => simp at h
      | cons a w => exact ⟨a, List.mem_append_left _ (by simp)⟩
    | succ j =>
      have h' : r[j]! ≠ [] := by simpa [getElem!_def] using h
      obtain ⟨a,ha⟩ := ih j (s+1) (by simpa using hj) h'
      rw [show s + j.succ = s+1+j by omega]
      exact ⟨a, List.mem_append_right _ ha⟩

private lemma grid_hit (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (i j s : ℕ) (hi : i < g.length)
    (hj : j < g[i]!.length) (h : (g[i]!)[j]! ≠ []) :
    ∃ a, (s+i,j,a) ∈ (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams s g).flatten := by
  induction g generalizing i s with
  | nil => simp at hi
  | cons r g ih =>
    rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams, List.flatten_append]
    cases i with
    | zero =>
      obtain ⟨a,ha⟩ := row_hit r j s 0 hj h
      rw [Nat.zero_add] at ha
      exact ⟨a, List.mem_append_left _ ha⟩
    | succ i =>
      obtain ⟨a,ha⟩ := ih i (s+1) (by simpa using hi) hj h
      rw [show s + i.succ = s+1+i by omega]
      exact ⟨a, List.mem_append_right _ ha⟩

private def Hits (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) : Prop :=
  (∀ i < p, ∃ j a, (i,j,a) ∈ l) ∧ (∀ j < q, ∃ i a, (i,j,a) ∈ l)

private lemma hits (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event)
    (hl : l.Perm (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams 0 g).flatten) : Hits g.length (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) l := by
  constructor
  · intro i hi
    have hm : g[i]! ∈ g := by simp [hi]
    obtain ⟨w,hw,hn⟩ := (hv.1 _ hm).2.1
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hw
    have bang (r : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Row) (j : ℕ) (hj : j < r.length) : r[j]! = r[j] := by simp [hj]
    have h' : (g[i]!)[j]! ≠ [] := by rw [bang _ j hj, he]; exact hn
    obtain ⟨a,ha⟩ := grid_hit g i j 0 hi hj h'
    rw [Nat.zero_add] at ha
    exact ⟨j,a,hl.mem_iff.mpr ha⟩
  · intro j hj
    obtain ⟨r,hr,hn⟩ := hv.2 j hj
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
    have h' : (g[i]!)[j]! ≠ [] := by simpa [hi, he] using hn
    obtain ⟨a,ha⟩ := grid_hit g i j 0 hi (by rwa [get_len g hv _ hi]) h'
    rw [Nat.zero_add] at ha
    exact ⟨i,a,hl.mem_iff.mpr ha⟩

private def wt (i j : ℕ) (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) : ℤ :=
  if e.1 < i ∧ e.2.1 < j then e.2.2 else 0

private def heightAt (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (i j k : ℕ) : ℤ :=
  ((l.take k).map (wt i j)).sum

private lemma val_event (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (i : Fin (p+1)) (j : Fin (q+1))
    (k : Fin (l.length+1)) :
    (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q l).2.2.2.val i j k = heightAt l i.val j.val k.val := by
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell, heightAt]
  induction l.take k.val with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨r,c,a⟩ := e
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, wt]
    by_cases he : r < i.val ∧ c < j.val <;> simp [he, ih]

private lemma height_succ {l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event} {e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event} {k : ℕ} (hk : k < l.length)
    (he : l[k] = e) (i j : ℕ) :
    heightAt l i j (k+1) = heightAt l i j k + wt i j e := by
  simp [heightAt, List.take_add_one, List.getElem?_eq_getElem hk, he]

private abbrev pullEvent {p q u v : ℕ} (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event)
    (f : Fin (u+1) → Fin (p+1)) (g : Fin (v+1) → Fin (q+1)) : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell :=
  ⟨u,v,l.length, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q l).2.2.2 f g id⟩

private lemma pull_value {p q u v : ℕ} (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event)
    (f : Fin (u+1) → Fin (p+1)) (g : Fin (v+1) → Fin (q+1))
    (i : Fin (u+1)) (j : Fin (v+1)) (k : Fin (l.length+1)) :
    (pullEvent l f g).2.2.2.val i j k =
      heightAt l (f i) (g j) k - heightAt l (f 0) (g j) k -
      heightAt l (f i) (g 0) k + heightAt l (f 0) (g 0) k := by
  simp only [pullEvent, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.box, val_event, id_eq, Fin.val_zero]
  simp [heightAt]

private lemma pull_deg {p q u v : ℕ} (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event)
    (f : Fin (u+1) → Fin (p+1)) (g : Fin (v+1) → Fin (q+1))
    (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (he : e ∈ l)
    (h : ∀ (i : Fin (u+1)) (j : Fin (v+1)), wt (f i) (g j) e - wt (f 0) (g j) e -
      wt (f i) (g 0) e + wt (f 0) (g 0) e = 0) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate (pullEvent l f g) := by
  obtain ⟨k,hk,hke⟩ := List.mem_iff_getElem.mp he
  refine Or.inr (Or.inr ⟨⟨k,hk⟩, ?_⟩)
  intro i j
  change (pullEvent l f g).2.2.2.val i j ⟨k,_⟩ =
    (pullEvent l f g).2.2.2.val i j ⟨k+1,_⟩
  erw [pull_value, pull_value]
  simp only [height_succ hk hke]
  linarith only [h i j]

private lemma pull_nat {p q u v : ℕ} (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event)
    (f : Fin (u+1) → Fin (p+1)) (g : Fin (v+1) → Fin (q+1))
    (m : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (hf : (f 0).val = 0) (hg : (g 0).val = 0)
    (h : ∀ (i : Fin (u+1)) (j : Fin (v+1)) (e : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event),
        wt (f i) (g j) e = wt i j (m e)) :
    pullEvent l f g = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell u v (l.map m) := by
  refine cell_eq rfl rfl (by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell]) ?_
  intro i j k hi hj hk _ _ _
  erw [pull_value, val_event]
  simp only [hf, hg, heightAt, ← List.map_take, List.map_map, Function.comp_def]
  have hn (t : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (a : ℕ) :
      (t.map (wt 0 a)).sum = 0 ∧ (t.map (wt a 0)).sum = 0 := by
    induction t with
    | nil => simp
    | cons e t ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih.1, ih.2]; simp [wt]
  rw [(hn _ _).1, (hn _ _).2, (hn _ _).1, sub_zero, sub_zero, add_zero]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  exact h _ _ e

private lemma cross_lt (n x i : ℕ) :
    (x < if i < n+1 then i else i+1) ↔ shrink n x < i := by
  unfold shrink
  split <;> split <;> omega

private lemma wt_eq {P Q : Prop} [Decidable P] [Decidable Q] (z : ℤ) (h : P ↔ Q) :
    (if P then z else 0) = (if Q then z else 0) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (h.not.mp hp)]

private lemma pull_rows (p q : ℕ) (i : Fin p) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) :
    pullEvent l (i.castSucc.succ.succAbove) (id : Fin (q+1) → Fin (q+1)) =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q (l.map (moveRow i.val)) := by
  apply pull_nat
  · simp
  · rfl
  intro u v e
  simp only [wt, moveRow, skip_val, Fin.val_succ, Fin.val_castSucc, id_eq]
  apply wt_eq
  simp only [cross_lt]

private lemma pull_cols (p q : ℕ) (j : Fin q) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) :
    pullEvent l (id : Fin (p+1) → Fin (p+1)) (j.castSucc.succ.succAbove) =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p q (l.map (moveCol j.val)) := by
  apply pull_nat
  · rfl
  · simp
  intro u v e
  simp only [wt, moveCol, skip_val, Fin.val_succ, Fin.val_castSucc, id_eq]
  apply wt_eq
  simp only [cross_lt]

private lemma sum_middle (n : ℕ) (f : Fin (n+2) → V)
    (h0 : f 0 = 0) (he : f (Fin.last (n+1)) = 0) :
    ∑ i, f i = ∑ i : Fin n, f i.castSucc.succ := by
  rw [Fin.sum_univ_succ, h0, zero_add, Fin.sum_univ_castSucc]
  change _ + f (Fin.last (n+1)) = _
  rw [he, add_zero]

private lemma event_first (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (hl : Hits (p+1) q l)
    (T : CC →ₗ[ℤ] V)
    (ht : ∀ x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.cellDegree x = p+q+l.length → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate x → T (unitC x) = 0) :
    T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell (p+1) q l)) =
      ∑ i : Fin p, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (i.val+1) • T (valC p q (l.map (moveRow i.val))) := by
  let F := fun i : Fin (p+2) => pullEvent l i.succAbove (id : Fin (q+1) → Fin (q+1))
  have h0 : T (unitC (F 0)) = 0 := by
    obtain ⟨j,a,he⟩ := hl.1 0 (by omega)
    apply ht _ rfl
    unfold F
    rw [Fin.succAbove_zero]
    apply pull_deg _ _ _ _ he
    intro u v
    simp [wt]
  have he : T (unitC (F (Fin.last (p+1)))) = 0 := by
    obtain ⟨j,a,he⟩ := hl.1 p (by omega)
    apply ht _ rfl
    unfold F
    rw [Fin.succAbove_last]
    apply pull_deg _ _ _ _ he
    intro u v
    have h : ¬ p < u.val := by omega
    simp [wt, h]
  change T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • ∑ i : Fin (p+2), Finsupp.single (F i) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign i.val)) = _
  simp only [oneC, map_smul, map_sum, Finset.smul_sum]
  rw [sum_middle p _ (by simp [h0]) (by simp [he])]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F, pull_rows, valC, List.length_map, map_smul, Fin.val_succ, Fin.val_castSucc]
  rw [smul_comm]

private lemma event_second (p q : ℕ) (l : List OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Event) (hl : Hits p (q+1) l)
    (T : CC →ₗ[ℤ] V)
    (ht : ∀ x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.cellDegree x = p+q+l.length → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerate x → T (unitC x) = 0) :
    T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.eventCell p (q+1) l)) =
      ∑ i : Fin q, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+i.val+1) • T (valC p q (l.map (moveCol i.val))) := by
  let F := fun i : Fin (q+2) => pullEvent l (id : Fin (p+1) → Fin (p+1)) i.succAbove
  have h0 : T (unitC (F 0)) = 0 := by
    obtain ⟨j,a,he⟩ := hl.2 0 (by omega)
    apply ht _ rfl
    unfold F
    rw [Fin.succAbove_zero]
    apply pull_deg _ _ _ _ he
    intro u v
    simp [wt]
  have he : T (unitC (F (Fin.last (q+1)))) = 0 := by
    obtain ⟨j,a,he⟩ := hl.2 q (by omega)
    apply ht _ rfl
    unfold F
    rw [Fin.succAbove_last]
    apply pull_deg _ _ _ _ he
    intro u v
    have h : ¬ q < v.val := by omega
    simp [wt, h]
  change T (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign l.length • ∑ i : Fin (q+2), Finsupp.single (F i) (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (p+i.val))) = _
  simp only [oneC, map_smul, map_sum, Finset.smul_sum]
  rw [sum_middle q _ (by simp [h0]) (by simp [he])]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F, pull_cols, valC, List.length_map, map_smul, Fin.val_succ, Fin.val_castSucc, Nat.add_assoc]
  rw [smul_comm]

private lemma first_comparison (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (hp : 0 < g.length)
    (T : CC →ₗ[ℤ] V) (ht : ∀ x ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1), T x = 0) :
    T (faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces (gridC g)) = T (E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep g) gridC) := by
  rw [faceMap_I, linear_I, outer_eval g hv, map_sum]
  simp only [map_smul T, linear_I, ← I_smul]
  rw [← I_sum]
  apply I_congr
  intro z hz
  have h := hits g hv z hz
  have he := hz.length_eq
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length] at he
  obtain ⟨p,heq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [heq] at h ⊢
  have hevent := event_first p (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) z h T (by
    intro x hx hd
    apply ht
    apply Finsupp.single_mem_supported
    exact ⟨by unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree; omega, hd⟩)
  simp only [map_smul] at hevent
  exact hevent

private lemma second_comparison (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (hq : 0 < OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g)
    (T : CC →ₗ[ℤ] V) (ht : ∀ x ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1), T x = 0) :
    T (faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces (gridC g)) = T (E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep g) gridC) := by
  rw [faceMap_I, linear_I, middle_eval g hv, map_sum]
  simp only [map_smul T, linear_I, ← I_smul]
  rw [← I_sum]
  apply I_congr
  intro z hz
  have h := hits g hv z hz
  have he := hz.length_eq
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams_length] at he
  obtain ⟨q,heq⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [heq] at h ⊢
  have hevent := event_second g.length q z h T (by
    intro x hx hd
    apply ht
    apply Finsupp.single_mem_supported
    exact ⟨by unfold OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree; omega, hd⟩)
  simp only [map_smul] at hevent
  exact hevent

private lemma split_cube (x : CC) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff x = faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.firstFaces x + faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces x + faceMap OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.thirdFaces x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single u c =>
    simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff, faceMap, Finsupp.linearCombination_single, smul_add]

private lemma split_grid (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential (Finsupp.single g 1)) =
      OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign (g.length + OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g) • E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerStep g) gridC +
        E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep g) gridC + E (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep g) gridC := by
  rw [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential, Finsupp.linearCombination_single, one_smul, linear_E,
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.step, E_append, E_append, E_scale _ (fun x : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid => x)]

private lemma dims (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (hd : 4 ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g) :
    0 < g.length ∧ 0 < OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width g := by
  cases g with
  | nil =>
    have hw : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width [] = 0 := by simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width]; rfl
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree, hw] at hd
  | cons r g =>
    obtain ⟨hr,⟨w,hw,_⟩,_⟩ := hv.1 r (by simp)
    exact ⟨by simp, hr ▸ List.length_pos_of_mem hw⟩

-- Compare the three directions in the quotient in degree one lower.
private lemma comparison (g : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid) (hv : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid g) (hd : 4 ≤ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (Finsupp.single g 1)) -
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.differential (Finsupp.single g 1)) ∈ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1) := by
  obtain ⟨hp,hq⟩ := dims g hv hd
  let N := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree g - 1)
  let T := N.mkQ
  have ht : ∀ x ∈ N, T x = 0 := fun _ h => (Submodule.Quotient.mk_eq_zero N).mpr h
  rw [grid_single, split_cube, split_grid]
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change T (_ - _) = 0
  rw [map_sub, map_add, map_add, map_add, map_add, first_comparison g hv hp T ht,
    second_comparison g hv hq T ht, inner_comparison g T ht]
  abel

end
end GridComparison

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro g hv hd
  exact GridComparison.comparison g hv hd
