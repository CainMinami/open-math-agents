import OMAStatements.S_arxiv_2309_13870

namespace OMA.R_arxiv_2309_13870_R1

open OMA.S_arxiv_2309_13870 Polynomial

/-- Polynomiality of the normalized structure coefficient, with no
factorization or positivity requirement. -/
def H1 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    ∃ P : ℚ[X], ∀ a c : ℚ, 0 < a → IsProductCoefficient a s t v c →
      hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c = P.eval a

/-- Pointwise numerical factorizations on infinitely many specializations.
The three sets of boxes may change at every specialization. -/
def H2 : Prop :=
  ∀ (n : ℕ) (s t v : Shape n), Antitone s → Antitone t → Antitone v →
    IsProductCoefficient 1 s t v 1 →
    Set.Infinite {a : ℚ | 0 < a ∧ ∃ c : ℚ, IsProductCoefficient a s t v c ∧
      ∃ U V W : Finset (Fin n × ℕ),
        U ⊆ boxes s ∧ V ⊆ boxes t ∧ W ⊆ boxes v ∧
        U.card + V.card + W.card = size v ∧
        hookProduct a s ∅ * hookProduct a t ∅ * hookProduct a v (boxes v) * c =
          hookProduct a s U * hookProduct a t V * hookProduct a v W}

lemma hooks {n : ℕ} (s : Shape n) (U : Finset (Fin n × ℕ)) :
    ∃ P : ℚ[X], ∀ a : ℚ, P.eval a = hookProduct a s U := by
  refine ⟨∏ b ∈ boxes s, if b ∈ U then
    X * C ((arm s b : ℚ) + 1) + C (leg s b : ℚ)
    else X * C (arm s b : ℚ) + C (leg s b : ℚ) + 1, ?_⟩
  intro a
  rw [eval_prod, hookProduct]
  apply Finset.prod_congr rfl
  intro b _
  split <;> simp_all [upperHook, lowerHook]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_13870.main := by
  intro poly samples n s t v hs ht hv h
  obtain ⟨P, hp⟩ := poly n s t v hs ht hv h
  classical
  let D := Finset (Fin n × ℕ)
  let choices := (boxes s).powerset ×ˢ ((boxes t).powerset ×ˢ (boxes v).powerset)
  let good (u : D × D × D) : Set ℚ :=
    {a | u.1.card + u.2.1.card + u.2.2.card = size v ∧
      P.eval a = hookProduct a s u.1 * hookProduct a t u.2.1 * hookProduct a v u.2.2}
  have hit : ∃ u ∈ choices, (good u).Infinite := by
    by_contra! hf
    apply samples n s t v hs ht hv h
    apply (choices.finite_toSet.biUnion (fun u hu => hf u hu)).subset
    rintro a ⟨ha, c, hc, U, V, W, hu, hv', hw, count, eq⟩
    refine Set.mem_iUnion₂.mpr ⟨(U, V, W), ?_, ?_⟩
    · simp [choices, hu, hv', hw]
    · exact ⟨count, (hp a c ha hc).symm.trans eq⟩
  obtain ⟨⟨U, V, W⟩, hm, hi⟩ := hit
  simp only [choices, Finset.mem_product, Finset.mem_powerset] at hm
  obtain ⟨_, count, _⟩ := hi.nonempty
  obtain ⟨A, hA⟩ := hooks s U
  obtain ⟨B, hB⟩ := hooks t V
  obtain ⟨C', hC⟩ := hooks v W
  have eq : P = A * B * C' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hi.mono
    intro a ha
    change P.eval a = (A * B * C').eval a
    rw [eval_mul, eval_mul, hA, hB, hC]
    exact ha.2
  refine ⟨U, V, W, hm.1, hm.2.1, hm.2.2, count, ?_⟩
  intro a c ha hc
  rw [hp a c ha hc, eq, eval_mul, eval_mul, hA, hB, hC]

end OMA.R_arxiv_2309_13870_R1
