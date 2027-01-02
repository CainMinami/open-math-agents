import OMAStatements.S_flagged_hesse_ququart_projective_simulability

-- Reduction flagged-hesse-ququart-projective-simulability.R3 of Is the flagged Hesse POVM the most nonprojective ququart measurement?
-- Credit: @TheBeems
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_flagged_hesse_ququart_projective_simulability_R3

open OMA.S_flagged_hesse_ququart_projective_simulability Matrix
open scoped BigOperators

/-- Regrouping outcomes is real-linear, so any score pulls back to the
finer outcome set. -/
private lemma group_linear {k N : ℕ} (b : Fin k → Fin N) :
    ∃ L : (Fin k → M4) →ₗ[ℝ] (Fin N → M4),
      ∀ P a, L P a = ∑ j, if b j = a then P j else 0 := by
  refine ⟨{ toFun := fun P a => ∑ j, if b j = a then P j else 0
            map_add' := ?_
            map_smul' := ?_ }, fun _ _ => rfl⟩
  · intro P Q
    funext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : b j = a <;> simp [h]
  · intro r P
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : b j = a <;> simp [h]

private lemma group_depolarize {k N : ℕ} (v : ℝ) (b : Fin k → Fin N) (P : Fin k → M4) :
    (fun a => ∑ j, if b j = a then depolarize v P j else 0) =
      depolarize v (fun a => ∑ j, if b j = a then P j else 0) := by
  let D : M4 →+ M4 :=
    { toFun := fun m => (v : ℂ) • m + ((1 - v : ℝ) : ℂ) • ((m.trace / 4) • (1 : M4))
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [trace_add, add_div, add_smul, smul_add]
        abel }
  funext a
  change (∑ j, if b j = a then D (P j) else 0) = D (∑ j, if b j = a then P j else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : b j = a <;> simp [h]

/-- Coarse-graining projectors adds orthogonal projectors. Their products
can be computed one fine outcome at a time. -/
private lemma group_pvm {k N : ℕ} (b : Fin k → Fin N) (P : Fin k → M4)
    (hp : ∀ j, (P j)ᴴ = P j ∧ P j * P j = P j)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) (hs : ∑ j, P j = 1) :
    let Q := fun a => ∑ j, if b j = a then P j else 0
    (∀ a, (Q a)ᴴ = Q a ∧ Q a * Q a = Q a) ∧
    (∀ a c, a ≠ c → Q a * Q c = 0) ∧ ∑ a, Q a = 1 := by
  intro Q
  have hm (i j) : P i * P j = if i = j then P i else 0 := by
    by_cases h : i = j
    · subst j
      simpa using (hp i).2
    · simpa only [if_neg h] using ho i j h
  have act (a j) : Q a * P j = if b j = a then P j else 0 := by
    unfold Q
    rw [Finset.sum_mul, Finset.sum_eq_single j]
    · split <;> simp [hm]
    · intro i _ hi
      split <;> simp [hm, hi]
    · simp
  refine ⟨fun a => ⟨?_, ?_⟩, ?_, ?_⟩
  · unfold Q
    rw [conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [(hp j).1]
  · change Q a * (∑ j, if b j = a then P j else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : b j = a <;> simp [act, h]
  · intro a c hac
    change Q a * (∑ j, if b j = c then P j else 0) = _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    split
    · rename_i hj
      simp [act, hj, Ne.symm hac]
    · simp
  · unfold Q
    rw [Finset.sum_comm]
    simpa using hs

private lemma pvm_simulable {N : ℕ} (P : Fin N → M4)
    (hp : ∀ a, (P a)ᴴ = P a ∧ P a * P a = P a)
    (ho : ∀ a b, a ≠ b → P a * P b = 0) (hs : ∑ a, P a = 1) : IsProjSimulable P := by
  refine ⟨1, fun _ => 1, fun _ => P, by decide, fun _ => zero_le_one, by simp,
    fun _ a => hp a, fun _ a b h => ho a b h, fun _ => hs, ?_⟩
  intro a
  simp

/-- Optimize a score on a refined and relabeled Parseval frame. Removing
real-linear dependencies leaves at most sixteen nonzero rank-one effects. -/
def H1 : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 → ∀ N : ℕ, 1 ≤ N →
    ∀ (E : Fin N → M4), IsPOVM E → ∀ f : (Fin N → M4) →ₗ[ℝ] ℝ,
      ∃ (k : ℕ) (u : Fin k → Fin 4 → ℂ) (b : Fin k → Fin N),
        1 ≤ k ∧ k ≤ 16 ∧
        let F := fun j => vecMulVec (u j) (star (u j))
        (∑ j, F j) = 1 ∧ LinearIndependent ℝ F ∧
        f (depolarize v E) ≤ f (depolarize v (fun a => ∑ j, if b j = a then F j else 0))

/-- On the fine labels of such a frame, each score is met by a single
projective measurement at any visibility allowed by the flagged POVM. -/
def H2 : Prop :=
  ∀ v : ℝ, 0 ≤ v → v ≤ 1 → IsProjSimulable (depolarize v flaggedHesse) →
    ∀ k : ℕ, 1 ≤ k → k ≤ 16 → ∀ (u : Fin k → Fin 4 → ℂ),
      let F := fun j => vecMulVec (u j) (star (u j))
      (∑ j, F j) = 1 → LinearIndependent ℝ F →
      ∀ f : (Fin k → M4) →ₗ[ℝ] ℝ, ∃ P : Fin k → M4,
        (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
        (∀ a b, a ≠ b → P a * P b = 0) ∧ (∑ a, P a) = 1 ∧
        f (depolarize v F) ≤ f P

/-- A family outside the compact convex set of projectively simulable
families admits a strictly separating real-linear score. -/
def H3 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ M : Fin N → M4, ¬ IsProjSimulable M →
    ∃ f : (Fin N → M4) →ₗ[ℝ] ℝ, ∀ Q : Fin N → M4, IsProjSimulable Q → f Q < f M

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_flagged_hesse_ququart_projective_simulability.main := by
  intro h₁ h₂ h₃ v hv₀ hv₁ hflag N hN E hE
  by_contra hfail
  obtain ⟨f, hsep⟩ := h₃ N hN (depolarize v E) hfail
  obtain ⟨k, u, b, hk, hk16, hsum, hind, hscore⟩ := h₁ v hv₀ hv₁ N hN E hE f
  obtain ⟨L, hL⟩ := group_linear b
  let F := fun j => vecMulVec (u j) (star (u j))
  let pull := f.comp L
  obtain ⟨P, hp, ho, hs, hPscore⟩ := h₂ v hv₀ hv₁ hflag k hk hk16 u hsum hind pull
  have hgroup (A : Fin k → M4) : L A = fun a => ∑ j, if b j = a then A j else 0 :=
    funext (hL A)
  have hfine : L (depolarize v F) = depolarize v (fun a => ∑ j, if b j = a then F j else 0) :=
    (hgroup (depolarize v F)).trans (group_depolarize v b F)
  have hpull : f (depolarize v E) ≤ f (L P) := by
    change f (L (depolarize v F)) ≤ f (L P) at hPscore
    rw [hfine] at hPscore
    exact hscore.trans hPscore
  have hsim : IsProjSimulable (L P) := by
    rw [hgroup P]
    obtain ⟨hr, horth, hsum⟩ := group_pvm b P hp ho hs
    exact pvm_simulable _ hr horth hsum
  exact (not_lt_of_ge hpull) (hsep (L P) hsim)

end OMA.R_flagged_hesse_ququart_projective_simulability_R3
