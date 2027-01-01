import OMAReductions.R_oeis_a085807_R2_H2_R3_H1_R1

/-!
A085807. Accounting identity for one-row deletions.
For qtyan0721 with OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1
open Finset

lemma accounting {n : ℕ} (D : Fin n → Fin n → ℕ) (hd : ∀ i j, D i j < n) :
    (∑ d ∈ Ico 1 n, (d : ℝ) * ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
      if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0) =
    (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  have eqn (z : ℝ) : (n : ℝ) * z = ∑ _i : Fin n, z := by simp
  rw [eqn]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_Ico]
  rw [← mul_prod_erase univ (fun k => (D k (σ k) : ℝ)) (mem_univ i)]
  by_cases h : 1 ≤ D i (σ i)
  · simp [h, hd]
  · have hz : D i (σ i) = 0 := by omega
    simp [hz]

def H1 : Prop := ∀ n : ℕ, 6 < n → n < 14 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
  0 ≤ z ∧ ∀ d, 1 ≤ d → d+1 < n → G (d+1) + 3*z/4 < G d

def H2 : Prop := ∀ n : ℕ, 14 ≤ n → n < 200 →
  let D (i j : Fin n) := Int.natAbs ((i.val : ℤ) - j.val)
  let G (d : ℕ) := ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if D i (σ i) = d then (∏ k ∈ univ.erase i, (D k (σ k) : ℝ)) else 0
  let z := 2 * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) / (n : ℝ)^2
  ∃ W : ℕ → ℝ,
    (∀ d ∈ Ico 1 n, W d ≤ G d) ∧
    (n : ℝ) * (∑ σ : Equiv.Perm (Fin n), ∏ i, (D i (σ i) : ℝ)) -
      (∑ d ∈ Ico 1 n, (d : ℝ) * W d) ≤ z / 12 ∧
    ∀ d, 1 ≤ d → d+1 < n → W (d+1) + 3*z/4 < W d

theorem main : H1 → H2 → OMA.R_oeis_a085807_R2_H2_R3_H1_R1.H1 := by
  intro ht h n hn hn' D G z
  by_cases hl : n < 14
  · obtain ⟨hz,hs⟩ := ht n hn hl
    refine ⟨G,fun _ _ => le_rfl,?_,hs⟩
    simp only [sub_self, mul_zero, sum_const_zero]
    exact div_nonneg hz (by norm_num)
  obtain ⟨W,hw,hb,hs⟩ := h n (by omega) hn'
  refine ⟨W,hw,?_,hs⟩
  have hd (i j : Fin n) : D i j < n := by unfold D; omega
  calc
    _ = (∑ d ∈ Ico 1 n, (d : ℝ)*G d) - (∑ d ∈ Ico 1 n, (d : ℝ)*W d) := by
      simp only [mul_sub, sum_sub_distrib]
    _ ≤ _ := by unfold G; rw [accounting D hd]; exact hb

end OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1
