import OMAStatements.S_wpc_schur_number_6_c2
import Mathlib

open OMA.S_wpc_schur_number_6_c2

namespace SchurTriple

theorem last_ne {k : ℕ} (i : Fin k) : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm

def ext {k n : ℕ} (color : Fin n → Fin k) (x : Fin (3 * n + 1)) : Fin (k + 1) :=
  if h : x.val < n then (color ⟨x.val, h⟩).castSucc
  else if h' : x.val < 2 * n + 1 then Fin.last k
  else (color ⟨x.val - (2 * n + 1), by have := x.2; omega⟩).castSucc

theorem triple (k n : ℕ) (h : ¬ IsSchur k n) : ¬ IsSchur (k + 1) (3 * n + 1) := by
  intro hS
  apply h
  intro color
  obtain ⟨x, y, z, h1, h2, h3⟩ := hS (ext color)
  unfold ext at h1 h2
  split_ifs at h1 h2 with hx hx' hy hy' hz hz' <;>
    simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, last_ne] at h1 h2
  all_goals first
    | omega
    | exact ⟨_, _, _, h1, h2, by simp; omega⟩

end SchurTriple

theorem OMA.solution : type_of% @OMA.S_wpc_schur_number_6_c2.main := by
  have mono : ∀ c S S' : ℕ, IsSchur c S → S ≤ S' → IsSchur c S' := by
    intro c S S' h hle color
    obtain ⟨x, y, z, h1, h2, h3⟩ := h (fun i => color (Fin.castLE hle i))
    exact ⟨_, _, _, h1, h2, by simpa using h3⟩
  refine ⟨SchurTriple.triple, mono, fun n S h5 h6 => ?_⟩
  by_contra hlt
  exact SchurTriple.triple 5 n h5 (mono 6 S _ h6 (by omega))
