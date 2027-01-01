import OMAStatements.S_mo_122546_c2

namespace OMA.S_mo_122546_c2

variable {α σ : Type} (M : NFA α σ)

private theorem nextEval (w : ℕ → α) (n : ℕ) :
    M.eval (prefixWord w (n+1)) = M.stepSet (M.eval (prefixWord w n)) (w n) := by
  simp [prefixWord, List.range_succ, NFA.eval, NFA.evalFrom_append]

private theorem upper : omegaLang M ⊆ limits M.accepts := by
  rintro w ⟨r, h0, hs, hf⟩
  have reach (n : ℕ) : r n ∈ M.eval (prefixWord w n) := by
    induction n with
    | zero => simpa [prefixWord, NFA.eval] using h0
    | succ n ih =>
      rw [nextEval]
      exact M.mem_stepSet.mpr ⟨_, ih, hs n⟩
  intro N
  obtain ⟨n, hn, ha⟩ := hf N
  exact ⟨n, hn, M.mem_accepts.mpr ⟨_, ha, reach n⟩⟩

private theorem attain : limits M.accepts ⊆ omegaLang M.toDFA.toNFA := by
  intro w hw
  refine ⟨fun n => M.eval (prefixWord w n), ?_, ?_, ?_⟩
  · rfl
  · intro n
    exact Set.mem_singleton_iff.mpr (nextEval M w n)
  · intro N
    obtain ⟨n, hn, hx⟩ := hw N
    obtain ⟨s, ha, hr⟩ := M.mem_accepts.mp hx
    exact ⟨n, hn, s, hr, ha⟩

-- Guess the last position by entering a copy with no outgoing edges.
private def stopCopy : NFA α (σ × Bool) where
  start := {p | p.1 ∈ M.start}
  step p a := {q | p.2 = false ∧ q.1 ∈ M.step p.1 a}
  accept := {p | p.2 = true ∧ p.1 ∈ M.accept}

private theorem sameFinite : (stopCopy M).accepts = M.accepts := by
  have reach (x : List α) (p : σ × Bool) :
      p ∈ (stopCopy M).eval x ↔ p.1 ∈ M.eval x := by
    induction x using List.reverseRecOn generalizing p with
    | nil => rfl
    | append_singleton x a ih =>
      simp only [NFA.eval, NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      constructor
      · rintro ⟨q, hq, hs⟩
        exact ⟨q.1, (ih q).mp hq, hs.2⟩
      · rintro ⟨s, hs, ht⟩
        exact ⟨(s, false), (ih (s, false)).mpr hs, rfl, ht⟩
  ext x
  rw [NFA.mem_accepts, NFA.mem_accepts]
  constructor
  · rintro ⟨p, ha, hr⟩
    exact ⟨p.1, ha.2, (reach x p).mp hr⟩
  · rintro ⟨s, ha, hr⟩
    exact ⟨(s, true), ⟨rfl, ha⟩, (reach x (s, true)).mpr hr⟩

private theorem emptyOmega : omegaLang (stopCopy M) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro w ⟨r, _, hs, hf⟩
  obtain ⟨n, _, ha⟩ := hf 0
  exact Bool.noConfusion (ha.1.symm.trans (hs n).1)

end OMA.S_mo_122546_c2

open OMA.S_mo_122546_c2

theorem OMA.solution : type_of% @OMA.S_mo_122546_c2.main := by
  intro α _ σ τ _ _ A B
  refine ⟨fun _ h => ⟨upper A h.1, upper B h.2⟩, ⟨?_, ?_⟩, ?_⟩
  · intro h ρ υ _ _ C D hc hd
    rw [← hc, ← hd] at h
    exact h.mono (upper C) (upper D)
  · intro h
    have hd := h _ _ A.toDFA.toNFA B.toDFA.toNFA
      (A.toDFA.toNFA_correct.trans A.toDFA_correct)
      (B.toDFA.toNFA_correct.trans B.toDFA_correct)
    exact hd.mono (attain A) (attain B)
  · intro P Q h
    have e := h _ _ (stopCopy A) (stopCopy B)
    rw [sameFinite, sameFinite, emptyOmega, emptyOmega] at e
    exact e
