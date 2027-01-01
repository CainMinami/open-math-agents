import OMAStatements.S_arxiv_2307_08361_c2
import Mathlib

namespace Y1_2307_08361

/-- Ramsey bound of Erdős and Szekeres inside a finite set of vertices -/
lemma ramsey {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k a b : ℕ), a + b = k → ∀ S : Finset V, (a + b).choose a ≤ S.card →
      (∃ T ⊆ S, T.card = a + 1 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) ∨
      (∃ T ⊆ S, T.card = b + 1 ∧ ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) := by
  intro k
  induction k with
  | zero =>
    intro a b h S hS
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by simpa using hS)
    exact Or.inl ⟨{v}, by simpa using hv, by simp, by simp +contextual⟩
  | succ k ih =>
    intro a b h S hS
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 ((Nat.choose_pos (by omega)).trans_le hS)
    rcases a with _ | a
    · exact Or.inl ⟨{v}, by simpa using hv, by simp, by simp +contextual⟩
    rcases b with _ | b
    · exact Or.inr ⟨{v}, by simpa using hv, by simp, by simp +contextual⟩
    let N := (S.erase v).filter (G.Adj v)
    let M := (S.erase v).filter fun x => ¬ G.Adj v x
    have hc : N.card + M.card = S.card - 1 := by
      rw [← Finset.card_erase_of_mem hv]
      exact Finset.card_filter_add_card_filter_not _
    have hp : (a + 1 + (b + 1)).choose (a + 1) = (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by ring, Nat.choose_succ_succ]
      congr 2; ring
    have hNS : N ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hMS : M ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hor : (a + (b + 1)).choose a ≤ N.card ∨ (a + 1 + b).choose (a + 1) ≤ M.card := by omega
    rcases hor with h1 | h1
    · rcases ih a (b + 1) (by omega) N h1 with ⟨T, hT, hTc, hTa⟩ | ⟨T, hT, hTc, hTa⟩
      · left
        have hvT : v ∉ T := fun h => by
          have := hT h; simp [N] at this
        refine ⟨insert v T, Finset.insert_subset hv (hT.trans hNS), by rw [Finset.card_insert_of_notMem hvT, hTc], ?_⟩
        have hadj : ∀ x ∈ T, G.Adj v x := fun x hx => (Finset.mem_filter.1 (hT hx)).2
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hadj y hy'
        · exact (hadj x hx').symm
        · exact hTa x hx' y hy' hxy
      · exact Or.inr ⟨T, hT.trans hNS, hTc, hTa⟩
    · rcases ih (a + 1) b (by omega) M h1 with ⟨T, hT, hTc, hTa⟩ | ⟨T, hT, hTc, hTa⟩
      · exact Or.inl ⟨T, hT.trans hMS, hTc, hTa⟩
      · right
        have hvT : v ∉ T := fun h => by
          have := hT h; simp [M] at this
        refine ⟨insert v T, Finset.insert_subset hv (hT.trans hMS), by rw [Finset.card_insert_of_notMem hvT, hTc], ?_⟩
        have hadj : ∀ x ∈ T, ¬ G.Adj v x := fun x hx => (Finset.mem_filter.1 (hT hx)).2
        intro x hx y hy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact G.loopless.irrefl _
        · exact hadj y hy'
        · exact fun h => hadj x hx' h.symm
        · exact hTa x hx' y hy'

lemma star {V : Type} (G : SimpleGraph V) (v : V) (T : Finset V) {t : ℕ} (hT : T.card = t)
    (hv : ∀ x ∈ T, G.Adj v x) (hi : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    (completeBipartiteGraph (Fin 1) (Fin t)).IsIndContained G := by
  let e := (T.equivFinOfCardEq hT).symm
  refine ⟨⟨⟨Sum.elim (fun _ => v) (fun i => (e i : V)), ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h
    · exact congrArg _ (Subsingleton.elim _ _)
    · exact absurd h (hv _ (e j).2).ne
    · exact absurd h (hv _ (e i).2).ne'
    · exact congrArg _ (e.injective (Subtype.ext h))
  · rintro (i | i) (j | j)
    · change G.Adj v v ↔ _
      simp
    · change G.Adj v (e j) ↔ _
      simp [hv _ (e j).2]
    · change G.Adj (e i) v ↔ _
      simp [(hv _ (e i).2).symm]
    · change G.Adj (e i) (e j) ↔ _
      simp [hi _ (e i).2 _ (e j).2]

lemma biclique {V : Type} (G : SimpleGraph V) (T : Finset V) {s : ℕ} (hT : T.card = s + s)
    (hi : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) :
    (completeBipartiteGraph (Fin s) (Fin s)).IsContained G := by
  let e := finSumFinEquiv.trans (T.equivFinOfCardEq hT).symm
  refine ⟨⟨⟨fun i => (e i : V), ?_⟩, fun i j h => e.injective (Subtype.ext h)⟩⟩
  intro i j hij
  exact hi _ (e i).2 _ (e j).2 fun h => hij.ne (e.injective (Subtype.ext h))

end Y1_2307_08361

open Y1_2307_08361 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_08361_c2.main := by
  intro V _ _ G _ s t hs ht hstar hbi
  have hdeg : ∀ v, G.degree v < (2 * s + t - 2).choose (t - 1) := by
    intro v
    by_contra hcon
    push Not at hcon
    have h1 : (2 * s - 1 + (t - 1)).choose (2 * s - 1) ≤ (G.neighborFinset v).card := by
      rw [Nat.choose_symm_add, show 2 * s - 1 + (t - 1) = 2 * s + t - 2 by omega]
      exact hcon
    rcases ramsey G _ _ _ rfl (G.neighborFinset v) h1 with ⟨T, -, hc, hT⟩ | ⟨T, hTN, hc, hT⟩
    · exact hbi (biclique G T (by omega) hT)
    · exact hstar (star G v T (by omega) (fun x hx => (G.mem_neighborFinset v x).1 (hTN hx)) hT)
  refine ⟨hdeg, ?_⟩
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v, G.degree v ≤ ∑ _v : V, (2 * s + t) ^ (t - 1) := by
        refine Finset.sum_le_sum fun v _ => (hdeg v).le.trans ((Nat.choose_le_pow _ _).trans ?_)
        exact Nat.pow_le_pow_left (by omega) _
    _ = _ := by simp [mul_comm]
