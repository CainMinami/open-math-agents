import FormalConjectures.Wikipedia.CernyConjecture

namespace OMA.R_CernyConjecture_cerny_conjecture_R4

/-- Černý's conjecture for finite-alphabet `Fin`-state synchronizing DFAs with at most two states. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (M : DFA (Fin m) (Fin n)),
    n ≤ 2 → M.IsSynchronizing →
    ∃ w : List (Fin m), M.IsSynchronizingWord w ∧ w.length ≤ (n - 1) ^ 2

/-- Černý's conjecture for finite-alphabet `Fin`-state synchronizing DFAs with at least three states. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (M : DFA (Fin m) (Fin n)),
    3 ≤ n → M.IsSynchronizing →
    ∃ w : List (Fin m), M.IsSynchronizingWord w ∧ w.length ≤ (n - 1) ^ 2

lemma evalFrom_transport {α β σ τ : Type*} (M : DFA α σ) (f : β → α) (e : σ ≃ τ)
    (q : τ) (u : List β) :
    ({ step := fun s b => e (M.step (e.symm s) (f b))
       start := e M.start
       accept := e '' M.accept } : DFA β τ).evalFrom q u =
      e (M.evalFrom (e.symm q) (u.map f)) := by
  induction u generalizing q with
  | nil => simp
  | cons b rest ih =>
    simpa [DFA.evalFrom] using ih (e (M.step (e.symm q) (f b)))

theorem main : H1 → H2 → type_of% @CernyConjecture.cerny_conjecture := by
  intro h1 h2 α σ _ M hM
  obtain ⟨w0, p0, hp0⟩ := hM
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let f : Fin w0.length → α := fun i => w0.get i
  let M' : DFA (Fin w0.length) (Fin (Fintype.card σ)) :=
    { step := fun s b => e (M.step (e.symm s) (f b))
      start := e M.start
      accept := e '' M.accept }
  have hM' : M'.IsSynchronizing := by
    refine ⟨List.finRange w0.length, e p0, fun q => ?_⟩
    rw [evalFrom_transport]
    have hmap : (List.finRange w0.length).map f = w0 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [f]
    rw [hmap, hp0]
  have hres : ∃ w : List (Fin w0.length),
      M'.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1) ^ 2 := by
    by_cases hc : Fintype.card σ ≤ 2
    · exact h1 w0.length (Fintype.card σ) M' hc hM'
    · exact h2 w0.length (Fintype.card σ) M' (by omega) hM'
  obtain ⟨w, ⟨p', hp'⟩, hlen⟩ := hres
  refine ⟨w.map f, ⟨e.symm p', fun q => ?_⟩, by simpa using hlen⟩
  have hq := hp' (e q)
  rw [evalFrom_transport] at hq
  have hq' := congrArg e.symm hq
  simpa using hq'

end OMA.R_CernyConjecture_cerny_conjecture_R4
