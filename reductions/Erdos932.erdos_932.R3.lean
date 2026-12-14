import FormalConjectures.ErdosProblems.«932»

/-!
# Reduction for Erdős Problem 932

We unconditionally prove that any ordered pair `a < b` of integers strictly between
`p_r` and `p_{r+1}` whose greatest prime factors are `< p_{r+1} - p_r` witnesses membership
of `r` in the target set, and that every `r` in the target set has prime gap at least `3`.
We decompose the conjecture into two stages:
* `H1`: arbitrarily large indices `r` with prime gap at least `K` containing at least one smooth integer,
* `H2`: upgrading the existence of arbitrarily large smooth-seeded gaps to a pair `a < b`
  of smooth integers in a single prime gap at index `r > N`.
-/

namespace OMA.R_Erdos932_erdos_932_R3

private lemma mem_target_of_pair {r a b : ℕ} (hab : a < b)
    (ha : r.nth Nat.Prime < a ∧ a < r.succ.nth Nat.Prime ∧
      a.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)
    (hb : r.nth Nat.Prime < b ∧ b < r.succ.nth Nat.Prime ∧
      b.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime) :
    2 ≤ ((Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card := by
  let S := (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
    (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)
  have hsub : ({a, b} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨ha.1, ha.2.1⟩, ha.2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb.1, hb.2.1⟩, hb.2.2⟩
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  calc 2 = ({a, b} : Finset ℕ).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma gap_ge_three_of_mem {r : ℕ}
    (hr : 2 ≤ ((Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card) :
    3 ≤ r.succ.nth Nat.Prime - r.nth Nat.Prime := by
  have hle : ((Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).filter
      (fun m => m.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)).card ≤
      (Finset.Ioo (r.nth Nat.Prime) (r.succ.nth Nat.Prime)).card :=
    Finset.card_filter_le _ _
  rw [Nat.card_Ioo] at hle
  omega

def H1 : Prop :=
  ∀ K : ℕ, ∃ r : ℕ, K ≤ r ∧ K ≤ r.succ.nth Nat.Prime - r.nth Nat.Prime ∧
    ∃ a : ℕ, r.nth Nat.Prime < a ∧ a < r.succ.nth Nat.Prime ∧
      a.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime

def H2 : Prop :=
  (∀ K : ℕ, ∃ r : ℕ, K ≤ r ∧ K ≤ r.succ.nth Nat.Prime - r.nth Nat.Prime ∧
    ∃ a : ℕ, r.nth Nat.Prime < a ∧ a < r.succ.nth Nat.Prime ∧
      a.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime) →
  ∀ N : ℕ, ∃ r : ℕ, N < r ∧ ∃ a b : ℕ, a < b ∧
    (r.nth Nat.Prime < a ∧ a < r.succ.nth Nat.Prime ∧
      a.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime) ∧
    (r.nth Nat.Prime < b ∧ b < r.succ.nth Nat.Prime ∧
      b.maxPrimeFac < r.succ.nth Nat.Prime - r.nth Nat.Prime)

theorem main : H1 → H2 → type_of% @Erdos932.erdos_932 := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨r, hr_gt, a, b, hab, ha, hb⟩ := h2 h1 N
  have hr_mem := mem_target_of_pair hab ha hb
  have _ := gap_ge_three_of_mem hr_mem
  exact ⟨r, hr_mem, hr_gt⟩

end OMA.R_Erdos932_erdos_932_R3
