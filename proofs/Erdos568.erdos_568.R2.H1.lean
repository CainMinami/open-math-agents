import OMAReductions.R_Erdos568_erdos_568_R2

-- Credit: @jeonbik

-- Step Erdos568.erdos_568.R2.H1: hypothesis H1 of reduction Erdos568.erdos_568.R2
-- Credit: @Cameron-Lyons
-- H1 := ∀ (W : Type) [Fintype W] (R : SimpleGraph W) [DecidableRel R.Adj] (b m : ℕ),     0 < b → (∀ x, R.degree x ≤ b * m) →     ∃ s : Finset W, Fintype.card W ≤ b * s.card ∧       ∀ x ∈ s, (s.filter (R.Adj x)).card ≤ m

/-!
# Step H1 of the reduction Erdos568.erdos_568.R2

This is the defective colouring lemma of Lovasz (On decomposition of graphs,
Studia Sci. Math. Hungar. 1 (1966), 237-238), a known result formalized here.

Take a colouring `c : W → Fin b` with the fewest ordered monochromatic adjacent
pairs. For a vertex `x`, the monochromatic pairs split into those avoiding `x`
and twice the neighbours of `x` of the colour of `x`. Recolouring `x` with a colour
`j` keeps the first part and replaces the second by twice the neighbours of
colour `j`. Minimality therefore says that no colour is rarer among the neighbours
of `x` than its own colour, so `b` times the number of neighbours of its own colour
is at most the degree, which is at most `b * m`. A largest colour class `s` then
satisfies `card W ≤ b * card s`, and every vertex of `s` has at most `m`
neighbours inside `s`.
-/

open Finset

namespace E568

variable {W : Type} [Fintype W] (R : SimpleGraph W) [DecidableRel R.Adj] {b : ℕ} (c : W → Fin b)

/-- Ordered monochromatic adjacent pairs of a colouring. -/
def mono : Finset (W × W) :=
  univ.filter (λ p ↦ R.Adj p.1 p.2 ∧ c p.1 = c p.2)

/-- Neighbours of `x` having colour `j`. -/
def nb (x : W) (j : Fin b) : Finset W :=
  univ.filter (λ y ↦ R.Adj x y ∧ c y = j)

/-- The colour classes split the neighbourhood of `x`. -/
lemma sum_nb (x : W) : ∑ j, (nb R c x j).card = R.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    card_eq_sum_card_fiberwise (f := c) (s := R.neighborFinset x) (t := univ)
      (λ _ _ ↦ by simp)]
  refine sum_congr rfl λ j _ ↦ ?_
  congr 1
  ext y
  simp [nb]

variable [DecidableEq W]

/-- Ordered monochromatic adjacent pairs avoiding `x`. -/
def rest (x : W) : Finset (W × W) :=
  univ.filter (λ p ↦ R.Adj p.1 p.2 ∧ c p.1 = c p.2 ∧ p.1 ≠ x ∧ p.2 ≠ x)

/-- The monochromatic pairs split into those avoiding `x`, those starting at `x`
and those ending at `x`. -/
lemma mono_card (x : W) :
    #(mono R c) = (rest R c x).card + 2 * #(nb R c x (c x)) := by
  have h1 := card_filter_add_card_filter_not (s := mono R c) (λ p ↦ p.1 = x)
  have h2 := card_filter_add_card_filter_not
    (s := (mono R c).filter (λ p ↦ ¬ p.1 = x)) (λ p ↦ p.2 = x)
  have h3 : ((mono R c).filter (λ p ↦ p.1 = x)).card = #(nb R c x (c x)) := by
    refine card_bij' (λ p _ ↦ p.2) (λ y _ ↦ (x,y)) ?_ ?_ ?_ (λ _ _ ↦ rfl)
    all_goals simp only [mono,nb,mem_filter,mem_univ,true_and]; grind
  have h4 : (((mono R c).filter (λ p ↦ ¬ p.1 = x)).filter (λ p ↦ p.2 = x)).card
      = #(nb R c x (c x)) := by
    refine card_bij' (λ p _ ↦ p.1) (λ y _ ↦ (y,x)) ?_ ?_ ?_ (λ _ _ ↦ rfl)
    all_goals simp only [mono,nb,mem_filter,mem_univ,true_and]; grind [SimpleGraph.Adj.symm, SimpleGraph.Adj.ne']
  have h5 : ((mono R c).filter (λ p ↦ ¬ p.1 = x)).filter (λ p ↦ ¬ p.2 = x)
      = rest R c x := by
    ext p
    simp only [mono, rest, mem_filter, mem_univ, true_and, ne_eq]
    tauto
  rw [h5] at h2
  omega

/-- Recolouring `x` does not change the pairs avoiding `x`. -/
lemma rest_update (x : W) (j : Fin b) :
    rest R (Function.update c x j) x = rest R c x := by
  ext p
  by_cases h : p.1 = x <;> by_cases k : p.2 = x <;> simp [rest,h,k]

/-- Recolouring `x` does not change the colours of its neighbours. -/
lemma nb_update (x : W) (j j' : Fin b) :
    nb R (Function.update c x j) x j' = nb R c x j' := by
  ext y
  by_cases h : R.Adj x y
  · simp [nb,h,h.ne']
  · simp [nb,h]

end E568
open E568

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2.H1 := by
  intro W _ R _ b m hb hdeg
  classical
  have hne : Nonempty (Fin b) := ⟨⟨0, hb⟩⟩
  have ⟨c, hc⟩ := Finite.exists_min (λ c : W → Fin b ↦ (E568.mono R c).card)
  let P (j : Fin b) := univ.filter (λ y ↦ c y = j)
  obtain ⟨j0, -, hj0⟩ := exists_max_image univ (λ j ↦ #(P j)) univ_nonempty
  refine ⟨P j0, ?_, ?_⟩
  · rw [← card_univ,card_eq_sum_card_fiberwise (f := c) (t := univ) (λ _ _ ↦ by simp)]
    simpa [P] using sum_le_sum (s := univ) (λ j hj ↦ hj0 j hj)
  · intro x hx
    have le (j : Fin b) : #(nb R c x (c x)) ≤ #(nb R c x j) := by
      have h := hc (Function.update c x j)
      simp only [mono_card R _ x,rest_update,nb_update,Function.update_self] at h
      omega
    have h := (sum_le_sum (s := univ) λ j _ ↦ le j).trans_eq (sum_nb R c x)
    refine (card_le_card ?_).trans (show #(nb R c x (c x)) ≤ m from
      Nat.le_of_mul_le_mul_left (by simpa using h.trans (hdeg x)) hb)
    intro y hy
    simp [P,nb] at hx hy ⊢
    grind
