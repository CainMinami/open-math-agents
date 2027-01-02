import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1

-- Reduction SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R1.H1.R1 of step SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1_H1_R1

/-!
A repeated coordinate in the first four steps forces the five-step prefix x,y,z,x,w
with four distinct axes. Translate the start to zero and permute the axes in order
of first use. The sixth flip repeats y or z or uses a new coordinate.
This leaves three finite extension searches, dropping the axis-frequency condition.
A vertex is the set of its active bits. The first six masks are 0,1,3,7,6,14.
Consecutive masks differ in one bit and all other pairs in at least two.
-/
-- Credit: @bigfish170 for the first-repeat split. Cube adjacency follows the definition
-- in the Formal Conjectures Project (Apache-2.0, 2025 The Formal Conjectures Authors).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/292918
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/SnakeInTheBox.lean
open SimpleGraph Finset symmDiff


theorem noChord {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hi : p.toSubgraph.IsInduced)
    {i j : ℕ} (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  have hm (k : ℕ) : p.getVert k ∈ p.toSubgraph.verts :=
    p.mem_verts_toSubgraph.mpr (p.getVert_mem_support k)
  obtain ⟨k, he, hk⟩ := p.toSubgraph_adj_iff.mp (hi (hm i) (hm j) hadj)
  have hinj {u v : ℕ} (hu : u ≤ p.length) (hv : v ≤ p.length) (e : p.getVert u = p.getVert v) :
      u = v := hp.getVert_injOn hu hv e
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have := hinj (by omega) (by omega) h₁
    have := hinj (by omega) (by omega) h₂
    omega
  · have := hinj (by omega) (by omega) h₁
    have := hinj (by omega) (by omega) h₂
    omega

variable {d L : ℕ} {G : SimpleGraph (Finset (Fin d))}
    {a b : Finset (Fin d)} {p : G.Walk a b}

theorem segment (x y z : Finset (Fin d)) : (x ∆ y) ∆ (y ∆ z) = x ∆ z := by
  rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]

theorem spaced (hg : ∀ x y, (x ∆ y).card = 1 → G.Adj x y)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hl : p.length = L)
    (t : Fin L → Fin d) (ht : ∀ j : Fin L, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j})
    {i j : Fin L} (hij : i.val < j.val) (hd : j.val ≤ i.val + 2) : t i ≠ t j := by
  intro he
  have h := ht i
  rw [he] at h
  rcases show j.val = i.val + 1 ∨ j.val = i.val + 2 by omega with h1 | h2
  · have e := ht j
    rw [h1] at e
    have eq : p.getVert i.val = p.getVert (i.val + 1 + 1) := by
      apply symmDiff_eq_bot.mp
      rw [← segment _ (p.getVert (i.val + 1)) _, h, e, symmDiff_self]
    have := hp.getVert_injOn (x₁ := i.val) (x₂ := i.val + 1 + 1)
      (show i.val ≤ p.length by omega) (show i.val + 1 + 1 ≤ p.length by omega) eq
    omega
  · have e := ht j
    rw [h2] at e
    let k : Fin L := ⟨i.val + 1, by omega⟩
    have u : p.getVert (i.val + 1) ∆ p.getVert (i.val + 2) = {t k} := ht k
    apply noChord hp hi (i := i.val) (j := i.val + 2 + 1) (by omega) (by omega)
    apply hg
    rw [← segment _ (p.getVert (i.val + 2)) _, ← segment _ (p.getVert (i.val + 1)) (p.getVert (i.val + 2)),
      h, u, e, symmDiff_right_comm, symmDiff_self, bot_symmDiff, card_singleton]


theorem noFive (hg : ∀ x y, (x ∆ y).card = 1 → G.Adj x y)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hl : 5 ≤ p.length)
    (x y z : Fin d) (h₀ : p.getVert 0 ∆ p.getVert 1 = {x})
    (h₁ : p.getVert 1 ∆ p.getVert 2 = {y}) (h₂ : p.getVert 2 ∆ p.getVert 3 = {z})
    (h₃ : p.getVert 3 ∆ p.getVert 4 = {x}) (h₄ : p.getVert 4 ∆ p.getVert 5 = {y}) :
    False := by
  apply noChord hp hi (i := 0) (j := 5) (by decide) hl
  apply hg
  rw [← segment _ (p.getVert 4), ← segment _ (p.getVert 3) (p.getVert 4),
    ← segment _ (p.getVert 2) (p.getVert 3), ← segment _ (p.getVert 1) (p.getVert 2),
    h₀, h₁, h₂, h₃, h₄, symmDiff_right_comm _ _ ({x} : Finset _),
    symmDiff_right_comm _ ({y} : Finset _) ({x} : Finset _), symmDiff_self, bot_symmDiff,
    symmDiff_right_comm, symmDiff_self, bot_symmDiff, card_singleton]

theorem firstFour (hg : ∀ x y, (x ∆ y).card = 1 → G.Adj x y)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hl : p.length = 51)
    (t : Fin 51 → Fin d) (ht : ∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j}) :
    4 ≤ (image (fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card ∨
      (t 0 = t 3 ∧ Function.Injective (![t 0, t 1, t 2, t 4] : Fin 4 → Fin d)) := by
  have sep := fun (i j : Fin 51) => @spaced _ _ _ _ _ _ hg hp hi hl t ht i j
  have e01 := sep 0 1 (by decide) (by decide)
  have e02 := sep 0 2 (by decide) (by decide)
  have e12 := sep 1 2 (by decide) (by decide)
  have e13 := sep 1 3 (by decide) (by decide)
  have e23 := sep 2 3 (by decide) (by decide)
  have e24 := sep 2 4 (by decide) (by decide)
  have e34 := sep 3 4 (by decide) (by decide)
  by_cases he : t 0 = t 3
  · have e04 : t 0 ≠ t 4 := he ▸ e34
    have e14 : t 1 ≠ t 4 := by
      intro eq
      apply noFive hg hp hi (by omega) (t 0) (t 1) (t 2) (ht 0) (ht 1) (ht 2)
      · rw [he]; exact ht 3
      · rw [eq]; exact ht 4
    right
    refine ⟨he, ?_⟩
    intro i j h
    fin_cases i <;> fin_cases j <;> try rfl
    exact (e01 h).elim
    exact (e02 h).elim
    exact (e04 h).elim
    exact (e01 h.symm).elim
    exact (e12 h).elim
    exact (e14 h).elim
    exact (e02 h.symm).elim
    exact (e12 h.symm).elim
    exact (e24 h).elim
    exact (e04 h.symm).elim
    exact (e14 h.symm).elim
    exact (e24 h.symm).elim
  · left
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    · intro i j h
      fin_cases i <;> fin_cases j <;> try rfl
      exact (e01 h).elim
      exact (e02 h).elim
      exact (he h).elim
      exact (e01 h.symm).elim
      exact (e12 h).elim
      exact (e13 h).elim
      exact (e02 h.symm).elim
      exact (e12 h.symm).elim
      exact (e23 h).elim
      exact (he h.symm).elim
      exact (e13 h.symm).elim
      exact (e23 h.symm).elim

theorem normalize {G : SimpleGraph (Finset (Fin 7))}
    {a b : Finset (Fin 7)} {p : G.Walk a b}
    (hg : ∀ x y, (x ∆ y).card = 1 → G.Adj x y)
    (hp : p.IsPath) (hi : p.toSubgraph.IsInduced) (hl : p.length = 51)
    (t : Fin 51 → Fin 7) (ht : ∀ j : Fin 51, p.getVert j.val ∆ p.getVert (j.val + 1) = {t j})
    (hbad : ¬ 4 ≤ (image (fun j : Fin 4 => t ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩) univ).card) :
    (∃ q : ℕ → Finset (Fin 7),
    q 0 = ∅ ∧ q 1 = {0} ∧ q 2 = {0, 1} ∧ q 3 = {0, 1, 2} ∧
    q 4 = {1, 2} ∧ q 5 = {1, 2, 3} ∧
    (∀ i, i < 51 → (q i ∆ q (i+1)).card = 1) ∧
    (∀ i j, i + 1 < j → j ≤ 51 → 2 ≤ (q i ∆ q j).card)) := by
  obtain ⟨hx, hf⟩ := (firstFour hg hp hi hl t ht).resolve_left hbad
  let f : Fin 4 → Fin 7 := ![t 0, t 1, t 2, t 4]
  let g : Fin 4 → Fin 7 := fun i => ⟨i.val, by omega⟩
  have hg' : Function.Injective g := fun i j e => Fin.ext (congrArg (fun u : Fin 7 => u.val) e)
  obtain ⟨σ, hs⟩ := Equiv.Perm.exists_extending_pair f g hf hg'
  have s0 : σ (t 0) = 0 := hs 0
  have s1 : σ (t 1) = 1 := hs 1
  have s2 : σ (t 2) = 2 := hs 2
  have s3 : σ (t 3) = 0 := by rw [← hx, s0]
  have s4 : σ (t 4) = 3 := hs 3
  let q := fun i : ℕ => (p.getVert i ∆ p.getVert 0).image σ
  have hd (i j : ℕ) : q i ∆ q j = (p.getVert i ∆ p.getVert j).image σ := by
    unfold q
    rw [← image_symmDiff _ _ σ.injective, symmDiff_symmDiff_symmDiff_comm,
        symmDiff_self, symmDiff_bot]
  have step (i : Fin 51) : q (i.val+1) = q i.val ∆ {σ (t i)} := by
    have e := hd i.val (i.val+1)
    rw [ht i, image_singleton] at e
    rw [← e, symmDiff_symmDiff_cancel_left]
  have q0 : q 0 = ∅ := by simp [q]
  have q1 : q 1 = {0} := by
    trans q 0 ∆ {σ (t 0)}
    · exact step 0
    rw [q0, s0]; decide
  have q2 : q 2 = {0, 1} := by
    trans q 1 ∆ {σ (t 1)}
    · exact step 1
    rw [q1, s1]; decide
  have q3 : q 3 = {0, 1, 2} := by
    trans q 2 ∆ {σ (t 2)}
    · exact step 2
    rw [q2, s2]; decide
  have q4 : q 4 = {1, 2} := by
    trans q 3 ∆ {σ (t 3)}
    · exact step 3
    rw [q3, s3]; decide
  have q5 : q 5 = {1, 2, 3} := by
    trans q 4 ∆ {σ (t 4)}
    · exact step 4
    rw [q4, s4]; decide
  refine ⟨q, q0, q1, q2, q3, q4, q5, ?_, ?_⟩
  · intro i hi'
    have h : p.getVert i ∆ p.getVert (i+1) = {t ⟨i, hi'⟩} := ht ⟨i, hi'⟩
    rw [hd, h, image_singleton, card_singleton]
  · intro i j hij hj
    rw [hd, card_image_of_injective _ σ.injective]
    have hne : p.getVert i ≠ p.getVert j := by
      intro e
      have := hp.getVert_injOn (show i ≤ p.length by omega) (show j ≤ p.length by omega) e
      omega
    have pos := card_pos.mpr (symmDiff_nonempty.mpr hne)
    have ne : (p.getVert i ∆ p.getVert j).card ≠ 1 :=
      fun e => noChord hp hi hij (by omega) (hg _ _ e)
    omega

/-- Exclude the normalized flip prefix 0,1,2,0,3,1. -/
def H1 : Prop :=
  ¬ ∃ q : Fin 52 → Finset (Fin 7),
    q 0 = ∅ ∧ q 1 = {0} ∧ q 2 = {0, 1} ∧ q 3 = {0, 1, 2} ∧
    q 4 = {1, 2} ∧ q 5 = {1, 2, 3} ∧ q 6 = {2, 3} ∧
    (∀ i j : Fin 52, i.val + 1 = j.val → (q i ∆ q j).card = 1) ∧
    (∀ i j : Fin 52, i.val + 1 < j.val → 2 ≤ (q i ∆ q j).card)

/-- Exclude the normalized flip prefix 0,1,2,0,3,2. -/
def H2 : Prop :=
  ¬ ∃ q : Fin 52 → Finset (Fin 7),
    q 0 = ∅ ∧ q 1 = {0} ∧ q 2 = {0, 1} ∧ q 3 = {0, 1, 2} ∧
    q 4 = {1, 2} ∧ q 5 = {1, 2, 3} ∧ q 6 = {1, 3} ∧
    (∀ i j : Fin 52, i.val + 1 = j.val → (q i ∆ q j).card = 1) ∧
    (∀ i j : Fin 52, i.val + 1 < j.val → 2 ≤ (q i ∆ q j).card)

/-- Exclude the normalized flip prefix 0,1,2,0,3,4. -/
def H3 : Prop :=
  ¬ ∃ q : Fin 52 → Finset (Fin 7),
    q 0 = ∅ ∧ q 1 = {0} ∧ q 2 = {0, 1} ∧ q 3 = {0, 1, 2} ∧
    q 4 = {1, 2} ∧ q 5 = {1, 2, 3} ∧ q 6 = {1, 2, 3, 4} ∧
    (∀ i j : Fin 52, i.val + 1 = j.val → (q i ∆ q j).card = 1) ∧
    (∀ i j : Fin 52, i.val + 1 < j.val → 2 ≤ (q i ∆ q j).card)

theorem closeCases : H1 → H2 → H3 → ¬ (∃ q : ℕ → Finset (Fin 7),
    q 0 = ∅ ∧ q 1 = {0} ∧ q 2 = {0, 1} ∧ q 3 = {0, 1, 2} ∧
    q 4 = {1, 2} ∧ q 5 = {1, 2, 3} ∧
    (∀ i, i < 51 → (q i ∆ q (i+1)).card = 1) ∧
    (∀ i j, i + 1 < j → j ≤ 51 → 2 ≤ (q i ∆ q j).card)) := by
  rintro ha hb hc ⟨q, e0, e1, e2, e3, e4, e5, hstep, hfar⟩
  let r : Fin 52 → Finset (Fin 7) := fun i => q i.val
  have stepr (i j : Fin 52) (e : i.val + 1 = j.val) : (r i ∆ r j).card = 1 := by
    unfold r
    rw [← e]
    exact hstep _ (by omega)
  have farr (i j : Fin 52) (h : i.val + 1 < j.val) : 2 ≤ (r i ∆ r j).card :=
    hfar _ _ h (by omega)
  obtain ⟨k, hk⟩ := card_eq_one.mp (hstep 5 (by decide))
  have qe : q 6 = ({1, 2, 3} : Finset (Fin 7)) ∆ {k} := by
    rw [← e5, ← hk, symmDiff_symmDiff_cancel_left]
  have hn0 : k ≠ 0 := by
    intro h
    have bad := hfar 3 6 (by decide) (by decide)
    rw [e3, qe, h] at bad
    exact (by decide : ¬ 2 ≤ (({0, 1, 2} : Finset (Fin 7)) ∆ ({1, 2, 3} ∆ {0})).card) bad
  have hn3 : k ≠ 3 := by
    intro h
    have bad := hfar 4 6 (by decide) (by decide)
    rw [e4, qe, h] at bad
    exact (by decide : ¬ 2 ≤ (({1, 2} : Finset (Fin 7)) ∆ ({1, 2, 3} ∆ {3})).card) bad
  by_cases hn1 : k = 1
  · refine ha ⟨r, e0, e1, e2, e3, e4, e5, ?_, stepr, farr⟩
    change q 6 = _
    rw [qe, hn1]
    decide
  by_cases hn2 : k = 2
  · refine hb ⟨r, e0, e1, e2, e3, e4, e5, ?_, stepr, farr⟩
    change q 6 = _
    rw [qe, hn2]
    decide
  let σ := Equiv.swap k 4
  have fix0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hn0.symm (by decide)
  have fix1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hn1) (by decide)
  have fix2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hn2) (by decide)
  have fix3 : σ 3 = 3 := Equiv.swap_apply_of_ne_of_ne hn3.symm (by decide)
  have send : σ k = 4 := Equiv.swap_apply_left _ _
  let s := fun i : Fin 52 => (r i).image σ
  have dist (i j : Fin 52) : (s i ∆ s j).card = (r i ∆ r j).card := by
    unfold s
    rw [← image_symmDiff _ _ σ.injective, card_image_of_injective _ σ.injective]
  refine hc ⟨s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (q 0).image σ = _
    simp [e0]
  · change (q 1).image σ = _
    simp [e1, fix0]
  · change (q 2).image σ = _
    simp [e2, fix0, fix1]
  · change (q 3).image σ = _
    simp [e3, fix0, fix1, fix2]
  · change (q 4).image σ = _
    simp [e4, fix1, fix2]
  · change (q 5).image σ = _
    simp [e5, fix1, fix2, fix3]
  · change (q 6).image σ = _
    rw [qe, image_symmDiff _ _ σ.injective]
    simp only [image_insert, image_singleton, fix1, fix2, fix3, send]
    decide
  · intro i j e
    rw [dist]; exact stepr i j e
  · intro i j h
    rw [dist]; exact farr i j h

theorem main : H1 → H2 → H3 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1.H1 := by
  intro ha hb hc a b p hp hi hl _ t ht
  by_contra bad
  exact closeCases ha hb hc (normalize
    (fun x y h => (OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1.cube_adj x y).mpr h)
    hp hi hl t ht bad)

end OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1_H1_R1
