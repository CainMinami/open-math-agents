import OMAStatements.S_mo_356892_c2

open Filter Topology Ordinal OMA.S_mo_356892_c2

namespace Traversal

lemma grow (s : State) (b : Bool) :
    step s b = (s.1 + 1, s.2) ∨ step s b = (s.1, s.2 + 1) := by
  unfold step
  split_ifs <;> simp_all

lemma monoWalk (s : State) (c : ℕ → Bool) : Monotone (walk s c) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [walk]
  rcases grow (walk s c n) (c n) with h | h <;> rw [h] <;>
    exact Prod.mk_le_mk.mpr (by simp)

lemma unboundedLength {x : ℕ∞} (h : ∀ n : ℕ, ↑n ≤ x) : x = ⊤ := by
  by_contra hx
  have ht := ENat.toNat_le_toNat (h (x.toNat + 1)) hx
  rw [ENat.toNat_natCast] at ht
  exact Nat.not_succ_le_self _ ht

lemma oneRay (s : State) (c : ℕ → Bool) :
    (limitState s c).1 = ⊤ ∨ (limitState s c).2 = ⊤ := by
  have h : ∀ n : ℕ, ↑n ≤ (walk s c n).1 + (walk s c n).2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [walk, Nat.cast_succ]
      rcases grow (walk s c n) (c n) with e | e <;> rw [e] <;>
        simpa [add_assoc, add_comm, add_left_comm] using add_le_add_left ih (1 : ℕ∞)
  have ht : (limitState s c).1 + (limitState s c).2 = ⊤ := by
    apply unboundedLength
    intro n
    exact (h n).trans (add_le_add (le_iSup (fun i => (walk s c i).1) n)
      (le_iSup (fun i => (walk s c i).2) n))
  simpa using ht

lemma leftFull (x : ℕ∞) (c : ℕ → Bool) (n : ℕ) :
    walk (⊤, x) c n = (⊤, x + ↑n) := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp [walk, ih, step, add_assoc]

lemma rightFull (x : ℕ∞) (c : ℕ → Bool) (n : ℕ) :
    walk (x, ⊤) c n = (x + ↑n, ⊤) := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk, ih, Nat.cast_succ, ← add_assoc]
    by_cases h : x + ↑n = ⊤ <;> simp [step, h]

lemma exhaust (s : State) (c d : ℕ → Bool) :
    limitState (limitState s c) d = ⊤ := by
  have hs (x : ℕ∞) : (⨆ n : ℕ, x + ↑n) = ⊤ := by
    apply unboundedLength
    intro n
    exact le_iSup_of_le n (by simp)
  rcases oneRay s c with h | h
  · rw [← Prod.eta (limitState s c), h]
    simp [limitState, leftFull, hs, Prod.ext_iff]
  · rw [← Prod.eta (limitState s c), h]
    simp [limitState, rightFull, hs, Prod.ext_iff]

end Traversal

open Traversal

theorem OMA.solution : type_of% @OMA.S_mo_356892_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ hx hy
    change x ≠ ⊤ at hx
    change y ≠ ⊤ at hy
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, x = ↑n := ⟨_, (ENat.natCast_toNat hx).symm⟩
    have hne : (n : ℕ∞) + 1 ≠ ↑n := by
      rw [← Nat.cast_succ]
      exact_mod_cast Nat.succ_ne_self n
    simp [step, hy, hne]
  · intro s c
    exact (tendsto_atTop_iSup (fun _ _ h => (monoWalk s c h).1)).prodMk_nhds
      (tendsto_atTop_iSup (fun _ _ h => (monoWalk s c h).2))
  · intro s c d
    have h := exhaust s c d
    have hm : ω + ω ∈ finished s c d := Or.inr (Or.inr ⟨rfl, h⟩)
    obtain ⟨t, ht, hmin⟩ := (IsWellFounded.wf : WellFounded (fun a b : Ordinal.{0} => a < b)).has_min
      (finished s c d) ⟨_, hm⟩
    exact ⟨h, t, ⟨ht, fun x hx => le_of_not_gt (hmin x hx)⟩, le_of_not_gt (hmin _ hm)⟩
  · let c : ℕ → Bool := fun _ => true
    have hw (n : ℕ) : walk (0, 0) c n = (↑n, 0) := by
      induction n with
      | zero => simp [walk]
      | succ n ih => simp [walk, ih, step, c]
    have hl : limitState (0, 0) c = (⊤, 0) := by
      have ht : (⨆ n : ℕ, (n : ℕ∞)) = ⊤ :=
        unboundedLength (fun n => le_iSup (fun i : ℕ => (i : ℕ∞)) n)
      simp [limitState, hw, ht]
    refine ⟨c, c, by simp [hl, Prod.ext_iff], Or.inr (Or.inr ⟨rfl, exhaust _ _ _⟩), ?_⟩
    intro t h
    rcases h with ⟨n, rfl, he⟩ | ⟨n, rfl, he⟩ | ⟨rfl, _⟩
    · simp [hw, Prod.ext_iff] at he
    · simp [hl, leftFull, Prod.ext_iff] at he
    · exact le_rfl
