import OMAStatements.S_mo_160553_c2
import Mathlib

open Finset

namespace OMA.P_mo_160553_c2

private lemma exists_gt_mem_iInter (A : ℕ → Set ℕ)
    (hSFIP : ∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite) (n b : ℕ) :
    ∃ m : ℕ, b < m ∧ ∀ i ∈ Finset.range (n + 1), m ∈ A i := by
  have hinf : (⋂ i ∈ Finset.range (n + 1), A i).Infinite := hSFIP (Finset.range (n + 1))
  obtain ⟨m, hm, hgt⟩ := hinf.exists_gt b
  refine ⟨m, hgt, ?_⟩
  intro i hi
  simp only [Set.mem_iInter] at hm
  exact hm i hi

private noncomputable def buildSeq (A : ℕ → Set ℕ)
    (hSFIP : ∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite) : ℕ → ℕ
  | 0 => (exists_gt_mem_iInter A hSFIP 0 0).choose
  | n + 1 => (exists_gt_mem_iInter A hSFIP (n + 1) (buildSeq A hSFIP n)).choose

private lemma buildSeq_lt_succ (A : ℕ → Set ℕ)
    (hSFIP : ∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite) (n : ℕ) :
    buildSeq A hSFIP n < buildSeq A hSFIP (n + 1) :=
  (exists_gt_mem_iInter A hSFIP (n + 1) (buildSeq A hSFIP n)).choose_spec.1

private lemma buildSeq_mem (A : ℕ → Set ℕ)
    (hSFIP : ∀ F : Finset ℕ, (⋂ i ∈ F, A i).Infinite) (n i : ℕ) (hi : i ≤ n) :
    buildSeq A hSFIP n ∈ A i := by
  cases n with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact (exists_gt_mem_iInter A hSFIP 0 0).choose_spec.2 0 (by simp)
  | succ k =>
    exact (exists_gt_mem_iInter A hSFIP (k + 1) (buildSeq A hSFIP k)).choose_spec.2 i
      (Finset.mem_range.mpr (by omega))

end OMA.P_mo_160553_c2

theorem OMA.solution : type_of% @OMA.S_mo_160553_c2.main := by
  intro A hSFIP
  let r := OMA.P_mo_160553_c2.buildSeq A hSFIP
  have hmono : StrictMono r :=
    strictMono_nat_of_lt_succ (OMA.P_mo_160553_c2.buildSeq_lt_succ A hSFIP)
  refine ⟨r, hmono, Set.infinite_range_of_injective hmono.injective, ?_⟩
  intro i
  refine ((Finset.range i).image r).finite_toSet.subset ?_
  intro x hx
  rcases hx with ⟨⟨n, rfl⟩, hnot⟩
  have hlt : n < i := by
    by_contra hge
    exact hnot (OMA.P_mo_160553_c2.buildSeq_mem A hSFIP n i (by omega))
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  exact ⟨n, hlt, rfl⟩
