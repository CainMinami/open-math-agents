import OMAReductions.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1
import Mathlib

/-!
A085807. Small orders of the distance gradient, from #425958 by @qtyan0721.
Replace row i by the indicator of the requested distance. The new permanent
picks out exactly the terms for which that row is deleted in the gradient.
This leaves integer inequalities on column subsets for orders 7 through 13.

The private subset expansion below is adapted from reductions/oeis-a085807.R2.lean
by @qtyan0721 (credit there to @wispiANt, #39174, and @cjchaffin).
Source https://oeis.org/A085807. Formalized with OpenAI Codex (GPT-6).
-/

namespace OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a085807 Finset

/-- Ryser's inclusion-exclusion formula. The proof follows the one by
@cjchaffin in proofs/mo-513259.lean. -/
private theorem subset_expansion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j := by
  classical
  let S (j : Fin n) : Finset (Fin n → Fin n) := univ.filter fun f => ∀ i, f i ≠ j
  let w (f : Fin n → Fin n) := ∏ i, A i (f i)
  have good (f : Fin n → Fin n) :
      f ∈ (univ.inf (fun j => (S j)ᶜ)) ↔ Function.Surjective f := by
    simp [S, Finset.mem_inf, Function.Surjective]
  have avoid (t : Finset (Fin n)) : t.inf S = Fintype.piFinset (fun _ : Fin n => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro h i hi
      exact h (f i) hi i rfl
    · intro h j hj i he
      exact h i (he ▸ hj)
  calc
    _ = ∑ f ∈ (univ.inf (fun j => (S j)ᶜ)), w f := by
      unfold matrixPerm
      apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · intro σ _; exact (good _).mpr σ.surjective
      · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        have hb := (Finite.surjective_iff_bijective).mp ((good _).mp hf)
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ)^t.card • ∑ f ∈ t.inf S, w f :=
      inclusion_exclusion_sum_inf_compl _ _ _
    _ = _ := by
      apply sum_bij (fun t _ => tᶜ)
      · intros; simp
      · intro t _ s _ h; simpa using congrArg (fun v : Finset (Fin n) => vᶜ) h
      · intro s _; exact ⟨sᶜ, by simp, compl_compl s⟩
      · intro t ht
        have hc : t.card ≤ n := by simpa using card_le_univ t
        rw [avoid, show (∑ f ∈ Fintype.piFinset (fun _ : Fin n => tᶜ), w f) =
          ∏ i, ∑ j ∈ tᶜ, A i j from sum_prod_piFinset _ _]
        simp [Finset.card_compl, Nat.sub_sub_self hc]

def H1 : Prop := ∀ n : ℕ, ∀ D : Fin n → Fin n → ℕ, ∀ d : ℕ,
  let R (A : Matrix (Fin n) (Fin n) ℤ) := ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j
  let M (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
    fun k j => if k = i then (if D i j = d then 1 else 0) else (D k j : ℤ)
  (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℤ)) else 0) =
    ∑ i : Fin n, R (M i)

def H2 : Prop := ∀ n : ℕ, 6 < n → n < 14 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let R (A : Matrix (Fin n) (Fin n) ℤ) := ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j
  let M (d : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
    fun k j => if k = i then (if D i j = d then 1 else 0) else (D k j : ℤ)
  let G (d : ℕ) := ∑ i : Fin n, R (M d i)
  let P := R (fun i j => (D i j : ℤ))
  ∀ d, 1 ≤ d → d+1 < n → 2 * (n : ℤ)^2 * G (d+1) + 3 * P < 2 * (n : ℤ)^2 * G d

theorem row_formula : H1 := by
  intro n D d R M
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h : R (M i) = matrixPerm (M i) := (subset_expansion _).symm
  rw [h]
  unfold matrixPerm
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_prod_erase univ (fun k => M i k (σ k)) (mem_univ i)]
  have rest : (∏ k ∈ univ.erase i, M i k (σ k)) =
      ∏ k ∈ univ.erase i, (D k (σ k) : ℤ) := by
    refine prod_congr rfl fun k hk => ?_
    exact if_neg (mem_erase.mp hk).1
  rw [rest]
  by_cases hd : D i (σ i) = d <;> simp [M, hd]

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1.H1 := by
  intro rule tests n hn hn' D G z
  have hp : 0 < n := by omega
  constructor
  · unfold z
    positivity
  intro d hd hd'
  let R (A : Matrix (Fin n) (Fin n) ℤ) := ∑ s ∈ (univ : Finset (Fin n)).powerset,
    (-1 : ℤ)^(n-s.card) * ∏ i, ∑ j ∈ s, A i j
  let M (t : ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
    fun k j => if k = i then (if D i j = t then 1 else 0) else (D k j : ℤ)
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => (D i j : ℤ)
  let S (t : ℕ) := ∑ i : Fin n, R (M t i)
  have grad (t : ℕ) : (S t : ℝ) = G t := by
    have e : (∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
        if D i (σ i) = t then (∏ k ∈ univ.erase i, (D k (σ k) : ℤ)) else 0) = S t :=
      rule n D t
    rw [← e, Int.cast_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : D i (σ i) = t <;> simp [h]
  have perm : (R A : ℝ) = ∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ) := by
    have e : matrixPerm A = R A := subset_expansion A
    rw [← e]
    simp [matrixPerm, A]
  have test : 2 * (n : ℤ)^2 * S (d+1) + 3 * R A < 2 * (n : ℤ)^2 * S d :=
    tests n hn hn' d hd hd'
  have testR : 2 * (n : ℝ)^2 * (S (d+1) : ℝ) + 3 * (R A : ℝ) <
      2 * (n : ℝ)^2 * (S d : ℝ) := by exact_mod_cast test
  rw [grad, grad, perm] at testR
  unfold z
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp
  field_simp
  linarith only [testR]

end OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1_H1_R1
