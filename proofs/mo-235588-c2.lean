import OMAStatements.S_mo_235588_c2
import Mathlib.Init

open OMA.S_mo_235588_c2

private theorem combine (n : Nat) (P Q R S : Word n → Prop)
    (hu : ∀ x, P x ∨ Q x → R x) (hi : ∀ x, P x ∧ Q x → S x) :
    size n P + size n Q ≤ size n R + size n S := by
  induction n with
  | zero =>
    have h := hu ()
    have g := hi ()
    simp only [size]
    split <;> split <;> split <;> split <;> grind
  | succ n ih =>
    have h (b : Bool) := ih (fun x => P (b,x)) (fun x => Q (b,x))
        (fun x => R (b,x)) (fun x => S (b,x))
        (fun x => hu (b,x)) (fun x => hi (b,x))
    have hf := h false
    have ht := h true
    simp only [size]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_235588_c2.main := by
  intro n
  induction n with
  | zero =>
    intro F
    by_cases h : F ()
    · have hs : shattered 0 F () := fun _ => ⟨(), h, trivial⟩
      simp [size, h, hs]
    · simp [size, h]
  | succ n ih =>
    intro F
    let G (b : Bool) (x : Word n) := F (b,x)
    have hu (s : Word n) (h : shattered n (G false) s ∨ shattered n (G true) s) :
        shattered (n+1) F (false,s) := by
      intro y
      rcases h with h | h
      · obtain ⟨x,hx,ha⟩ := h y.2
        exact ⟨(false,x), hx, fun h => by contradiction, ha⟩
      · obtain ⟨x,hx,ha⟩ := h y.2
        exact ⟨(true,x), hx, fun h => by contradiction, ha⟩
    have hi (s : Word n) (h : shattered n (G false) s ∧ shattered n (G true) s) :
        shattered (n+1) F (true,s) := by
      intro y
      have hg : ∀ b, shattered n (G b) s := by
        intro b
        cases b
        · exact h.1
        · exact h.2
      obtain ⟨x,hx,ha⟩ := hg y.1 y.2
      exact ⟨(y.1,x), hx, fun _ => rfl, ha⟩
    exact Nat.le_trans (Nat.add_le_add (ih (G false)) (ih (G true)))
      (combine n _ _ (fun s => shattered (n+1) F (false,s))
        (fun s => shattered (n+1) F (true,s)) hu hi)
