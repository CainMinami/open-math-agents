import OMAStatements.S_mo_375068_c2
import Mathlib.Init

open OMA.S_mo_375068_c2

theorem OMA.solution : type_of% @OMA.S_mo_375068_c2.main := by
  intro X Y Z cx cy cz split join hjs hsj hconv
  let ys (p : (Nat → X) × Y) : Nat → Y
    | 0 => p.2
    | k + 1 => (split (p.1 k)).2
  let f (p : (Nat → X) × Y) (k : Nat) := join ((split (p.1 k)).1, ys p k)
  let g (x : Nat → X) : (Nat → X) × Y :=
    (fun k => join ((split (x k)).1, (split (x (k+1))).2), (split (x 0)).2)
  have hf (p k) : split (f p k) = ((split (p.1 k)).1, ys p k) := hsj _
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro p
    apply Prod.ext
    · funext k
      simp only [g, hf]
      change join ((split (p.1 k)).1, (split (p.1 k)).2) = p.1 k
      exact hjs _
    · simp only [g, hf]
      rfl
  · intro x
    funext k
    have he : ys (g x) k = (split (x k)).2 := by
      cases k with
      | zero => rfl
      | succ k => simp only [ys, g, hsj]
    unfold f
    rw [he]
    simp only [g, hsj, hjs]
  · intro s p
    constructor
    · rintro ⟨hs, hp⟩ k
      apply (hconv _ _).mpr
      simp only [prodConv, hf]
      refine ⟨((hconv _ _).mp (hs k)).1, ?_⟩
      cases k with
      | zero => exact hp
      | succ k => exact ((hconv _ _).mp (hs k)).2
    · intro h
      have hh (k : Nat) := (hconv _ _).mp (h k)
      simp only [prodConv, hf] at hh
      refine ⟨?_, (hh 0).2⟩
      intro k
      exact (hconv _ _).mpr ⟨(hh k).1, (hh (k+1)).2⟩
