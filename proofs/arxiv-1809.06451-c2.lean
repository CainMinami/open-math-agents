import OMAStatements.S_arxiv_1809_06451_c2
import Mathlib

namespace WB03H
open OMA.S_arxiv_1809_06451_c2

noncomputable def fam (p q : ℕ) : Fin p → Set (ℝ × ℝ) := fun i =>
  if (i : ℕ) < p - q + 1 then {(((i : ℕ) : ℝ), 0)} else Set.Icc (0, 0) ((p : ℝ), 0)

lemma fam_cc (p q : ℕ) (i : Fin p) : IsCompact (fam p q i) ∧ Convex ℝ (fam p q i) := by
  unfold fam
  split_ifs
  · exact ⟨isCompact_singleton, convex_singleton _⟩
  · exact ⟨isCompact_Icc, convex_Icc _ _⟩

def g (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (j : Fin q) : Fin p :=
  ⟨if (j : ℕ) = 0 then 0 else p - q + j, by
    have := j.isLt
    split_ifs <;> omega⟩

lemma g_inj (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) : Function.Injective (g p q hq hqp) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [g] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

lemma pq (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) : HasPQ (fam p q) p q := by
  intro S hS
  refine ⟨Finset.univ.image (g p q hq hqp), ?_, ?_, ⟨(0, 0), ?_⟩⟩
  · intro i _
    have : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    rw [this]; exact Finset.mem_univ _
  · rw [Finset.card_image_of_injective _ (g_inj p q hq hqp)]; simp
  · simp only [Set.mem_iInter, Finset.mem_image, Finset.mem_univ, true_and]
    rintro i ⟨j, rfl⟩
    unfold fam g
    by_cases hj : (j : ℕ) = 0
    · simp [hj]
    · have h1 : ¬ (p - q + (j : ℕ) < p - q + 1) := by omega
      simp only [hj, if_false, h1]
      constructor <;> simp

lemma npierce (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) : ¬ PiercedBy (fam p q) (p - q) := by
  rintro ⟨P, hP, hcov⟩
  have hsub : (Finset.range (p - q + 1)).image (fun k : ℕ => ((k : ℝ), (0 : ℝ))) ⊆ P := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨y, hy, hyF⟩ := hcov ⟨k, by omega⟩
    unfold fam at hyF
    simp only [hk, if_true, Set.mem_singleton_iff] at hyF
    rw [hyF] at hy
    exact hy
  have hinj : Function.Injective (fun k : ℕ => ((k : ℝ), (0 : ℝ))) := by
    intro a b h
    simpa using congrArg Prod.fst h
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  omega

end WB03H

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06451_c2.main := by
  intro p q hq hqp
  exact ⟨p, WB03H.fam p q, WB03H.fam_cc p q, WB03H.pq p q hq hqp, WB03H.npierce p q hq hqp⟩
