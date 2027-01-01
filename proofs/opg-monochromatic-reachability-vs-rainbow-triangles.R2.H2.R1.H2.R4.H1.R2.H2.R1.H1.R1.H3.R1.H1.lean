import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @Qwert-ly

open Relation

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R2_H2_R1_H2_R4_H1_R2_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro V _ D A B trA trB cover u v walk
  -- Exactly n edges from u, allowing the empty prefix.
  let path : ℕ → V → Prop := Nat.rec (motive := fun _ => V → Prop)
    (fun z => u = z) (fun _ P z => ∃ y, P y ∧ D y z)
  have lengths : ∃ n, path (n + 1) v := by
    induction walk with
    | single e => exact ⟨0, u, rfl, e⟩
    | tail _ e ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, _, hn, e⟩
  intro missA missB
  by_contra noChange
  -- Without a witness, a shortest positive path and its last edge share a colour.
  have mono (n : ℕ) (y z : V) (pre : path n y) (edge : D y z)
      (back : z = v ∨ TransGen D z v)
      (short : ∀ m < n, ¬ path (m + 1) z) :
      (u = y ∨ TransGen D u y) ∧
      ((A u z ∧ A y z) ∨ (B u z ∧ B y z)) := by
    induction n generalizing y z with
    | zero =>
      change u = y at pre
      subst y
      exact ⟨.inl rfl, (cover edge).imp (fun a => ⟨a, a⟩) (fun b => ⟨b, b⟩)⟩
    | succ n ih =>
      change ∃ x, path n x ∧ D x y at pre
      obtain ⟨x, hx, xy⟩ := pre
      have suffixY : y = v ∨ TransGen D y v := by
        rcases back with rfl | h
        · exact .inr (.single edge)
        exact .inr (h.head edge)
      have shortY : ∀ m < n, ¬ path (m + 1) y := by
        intro m lt h
        exact short (m + 1) (Nat.succ_lt_succ lt) ⟨y, h, edge⟩
      obtain ⟨front, same⟩ := ih x y hx xy suffixY shortY
      have skip : ¬ D x z := fun e => short n (Nat.lt_succ_self n) ⟨x, hx, e⟩
      have forbid : ¬ ((A x y ∧ B y z) ∨ (B x y ∧ A y z)) :=
        fun c => noChange ⟨x, y, z, front, back, xy, edge, skip, c⟩
      constructor
      · rcases front with rfl | h
        · exact .inr (.single xy)
        exact .inr (h.tail xy)
      rcases same with ⟨ua, a⟩ | ⟨ub, b⟩
      · have az := (cover edge).resolve_right (fun b => forbid (.inl ⟨a, b⟩))
        exact .inl ⟨trA ua az, az⟩
      have bz := (cover edge).resolve_left (fun a => forbid (.inr ⟨b, a⟩))
      exact .inr ⟨trB ub bz, bz⟩
  have best := Nat.find_spec lengths
  change ∃ y, path (Nat.find lengths) y ∧ D y v at best
  obtain ⟨y, pre, edge⟩ := best
  obtain ⟨_, same⟩ := mono (Nat.find lengths) y v pre edge (.inl rfl)
    (fun _ lt => Nat.find_min lengths lt)
  exact same.elim (fun a => missA a.1) (fun b => missB b.1)
