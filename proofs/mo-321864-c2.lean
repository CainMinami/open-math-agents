import OMAStatements.S_mo_321864_c2
import Mathlib.Init

open OMA.S_mo_321864_c2

private def direction (p : Triple) : Fin 5 :=
  let u := p.1 - p.2.1
  let v := p.2.1 - p.2.2
  if u = 0 then (if v = 0 then 4 else 0)
  else if v = 0 then 1 else if u = v then 2 else 3

private def move (b : Bool) (i : Fin 5) : Fin 5 :=
  if b then (if i = 0 then 3 else if i = 3 then 2 else if i = 2 then 0 else i)
  else (if i = 1 then 2 else if i = 2 then 3 else if i = 3 then 1 else i)

private def colour (i j : Fin 5) := (i.val ^^^ j.val) - 1

private theorem action (b : Bool) (p : Triple) :
    direction (gen b p) = move b (direction p) := by
  obtain ⟨x,y,z⟩ := p
  revert b x y z
  decide +kernel

set_option synthInstance.maxSize 2048 in
private theorem rotate : ∀ (b : Bool) (i j : Fin 5), i ≠ 4 → j ≠ 4 → i ≠ j →
    move b i ≠ 4 ∧ move b j ≠ 4 ∧ move b i ≠ move b j ∧
    colour (move b i) (move b j) = (colour i j + 1) % 3 := by
  intro b
  cases b <;> decide +kernel

private theorem track (w : List Bool) :
    let i := direction (run w (0,0,1))
    let j := direction (run w (1,0,0))
    i ≠ 4 ∧ j ≠ 4 ∧ i ≠ j ∧ colour i j = w.length % 3 := by
  induction w with
  | nil => decide +kernel
  | cons b w ih =>
    dsimp only at ih ⊢
    simp only [run, action, List.length_cons]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := rotate b _ _ ih.1 ih.2.1 ih.2.2.1
    refine ⟨h₁,h₂,h₃,?_⟩
    rw [h₄, ih.2.2.2]
    omega

private theorem compose (u v : List Bool) : (fun p => run u (run v p)) = run (u ++ v) := by
  funext p
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, run, ih]

theorem OMA.solution : type_of% @OMA.S_mo_321864_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro b p
    obtain ⟨x,y,z⟩ := p
    revert b x y z
    decide +kernel
  · intro p
    obtain ⟨x,y,z⟩ := p
    revert x y z
    decide +kernel
  · let deg := fun (f : Triple → Triple) =>
      colour (direction (f (0,0,1))) (direction (f (1,0,0)))
    have hd (w : List Bool) : deg (run w) = w.length % 3 := (track w).2.2.2
    refine ⟨deg, hd, ?_, ?_⟩
    · intro u v
      rw [compose, hd, hd, hd, List.length_append, Nat.add_mod]
    · intro i hi
      refine ⟨List.replicate i false, ?_⟩
      rw [hd, List.length_replicate, Nat.mod_eq_of_lt hi]
