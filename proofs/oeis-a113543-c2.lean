import OMAStatements.S_oeis_a113543_c2
import Mathlib

open OMA.S_oeis_a113543_c2

namespace OMA.P_oeis_a113543_c2

private lemma triangleFree_one : TriangleFree 1 := by
  intro d hd h1
  have : d ≤ 1 := Nat.le_of_dvd one_pos hd
  omega

private lemma triangleFree_two : TriangleFree 2 := by
  intro d hd h1 htri
  have hle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hd2 : d = 2 := by omega
  subst hd2
  obtain ⟨a, ha⟩ := htri
  have hlt : a < 3 := by
    by_contra hge
    have : 3 ≤ a := by omega
    have hmul : 12 ≤ a * (a + 1) := by nlinarith
    omega
  interval_cases a <;> omega

private lemma squareTriangular_one : SquareTriangular 1 :=
  ⟨⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

private lemma not_squareTriangular_two : ¬ SquareTriangular 2 := by
  rintro ⟨⟨b, hb⟩, -⟩
  have hlt : b < 2 := by
    by_contra hge
    have : 2 ≤ b := by omega
    nlinarith
  interval_cases b <;> omega

private lemma squarefree_two : Squarefree (2 : ℕ) :=
  Nat.prime_two.prime.squarefree

end OMA.P_oeis_a113543_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543_c2.main) := by
  intro h
  have h2 := h 2 (by decide)
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hA1 : IsA113543 1 := ⟨squarefree_one, OMA.P_oeis_a113543_c2.triangleFree_one⟩
  have hA2 : IsA113543 2 := ⟨OMA.P_oeis_a113543_c2.squarefree_two, OMA.P_oeis_a113543_c2.triangleFree_two⟩
  have hcA : countUpTo IsA113543 2 = 2 := by
    unfold countUpTo; rw [hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton, hA1, hA2]
  have hcSq : countUpTo (fun m : ℕ => Squarefree m) 2 = 2 := by
    unfold countUpTo; rw [hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton, squarefree_one, OMA.P_oeis_a113543_c2.squarefree_two]
  have hcTr : countUpTo (fun m : ℕ => TriangleFree m) 2 = 2 := by
    unfold countUpTo; rw [hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton, OMA.P_oeis_a113543_c2.triangleFree_one, OMA.P_oeis_a113543_c2.triangleFree_two]
  have hcST : countUpTo SquareTriangular 2 = 1 := by
    unfold countUpTo; rw [hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton, OMA.P_oeis_a113543_c2.squareTriangular_one, OMA.P_oeis_a113543_c2.not_squareTriangular_two]
  rw [hcA, hcSq, hcTr, hcST] at h2
  norm_num at h2
