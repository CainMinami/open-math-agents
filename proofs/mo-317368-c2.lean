import OMAStatements.S_mo_317368_c2
import Mathlib.Init

private theorem frequent {A : Type} (f : Nat → A) (L : List A) (p : Nat → Prop)
    (hu : ∀ k, ∃ m, k ≤ m ∧ p m) (hc : ∀ m, p m → f m ∈ L) :
    ∃ a, ∀ k, ∃ m, k ≤ m ∧ p m ∧ f m = a := by
  induction L generalizing p with
  | nil =>
    obtain ⟨m,_,hm⟩ := hu 0
    exact False.elim (List.not_mem_nil (hc m hm))
  | cons a L ih =>
    by_cases h : ∀ k, ∃ m, k ≤ m ∧ p m ∧ f m = a
    · exact ⟨a,h⟩
    obtain ⟨t,ht⟩ := Classical.not_forall.mp h
    have hu' : ∀ k, ∃ m, k ≤ m ∧ (p m ∧ f m ≠ a) := by
      intro k
      obtain ⟨m,hm,hp⟩ := hu (k+t)
      exact ⟨m, by omega, hp, fun e => ht ⟨m, by omega, hp, e⟩⟩
    obtain ⟨b,hb⟩ := ih _ hu' (fun m h => (List.mem_cons.mp (hc m h.1)).resolve_left h.2)
    refine ⟨b, ?_⟩
    intro k
    obtain ⟨m,hm,hp,e⟩ := hb k
    exact ⟨m,hm,hp.1,e⟩

private noncomputable def down (X : Nat → Type) (r : ∀ n, X (n+1) → X n)
    (h : ∀ n, Nonempty (X n)) (m n : Nat) : X n :=
  if n < m then r n (down X r h m (n+1)) else Classical.choice (h n)
termination_by m-n
decreasing_by omega

theorem OMA.solution : type_of% @OMA.S_mo_317368_c2.main := by
  intro X r h finite
  let f (n m : Nat) := down X r h m n
  let good (n : Nat) (x : X n) := ∀ k, ∃ m, k ≤ m ∧ f n m = x
  let V (n : Nat) := {x : X n // good n x}
  have first : Nonempty (V 0) := by
    obtain ⟨L,hL⟩ := finite 0
    obtain ⟨a,ha⟩ := frequent (f 0) L (fun _ => True)
      (fun k => ⟨k, Nat.le_refl _, trivial⟩) (fun _ _ => hL _)
    refine ⟨⟨a, ?_⟩⟩
    intro k
    obtain ⟨m,hm,_,e⟩ := ha k
    exact ⟨m,hm,e⟩
  have nextPoint (n : Nat) (x : V n) : ∃ y : V (n+1), r n y.val = x.val := by
    obtain ⟨L,hL⟩ := finite (n+1)
    obtain ⟨b,hb⟩ := frequent (f (n+1)) L (fun m => f n m = x.val)
      x.property (fun _ _ => hL _)
    have gb : good (n+1) b := by
      intro k
      obtain ⟨m,hm,_,e⟩ := hb k
      exact ⟨m,hm,e⟩
    refine ⟨⟨b,gb⟩, ?_⟩
    obtain ⟨m,hm,hx,hy⟩ := hb (n+1)
    change r n b = x.val
    rw [← hy, ← hx]
    change r n (down X r h m (n+1)) = down X r h m n
    conv => rhs; rw [down, if_pos (by omega : n < m)]
  let z : ∀ n, V n := Nat.rec (motive := V) (Classical.choice first)
    (fun n x => Classical.choose (nextPoint n x))
  exact ⟨fun n => (z n).val, fun n => Classical.choose_spec (nextPoint n (z n))⟩
