import OMAStatements.S_mo_155958_c2
import Mathlib.Init

open OMA.S_mo_155958_c2

private theorem rightTranslation (a b c d N : Int) (h : a * d - b * c = 1) :
    (∃ m : Int, N ∣ b + a * m) ↔ unitMod a N := by
  constructor
  · rintro ⟨m, k, hk⟩
    refine ⟨d + c * m, -(c * k), ?_⟩
    grind
  · rintro ⟨u, v, hv⟩
    refine ⟨-(u * b), v * b, ?_⟩
    grind

theorem OMA.solution : type_of% @OMA.S_mo_155958_c2.main := by
  constructor
  · intro a b c d N h
    constructor
    · exact rightTranslation a b c d N h
    · exact rightTranslation d b c a N (by rw [Int.mul_comm d a]; exact h)
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · intro m hm
      obtain ⟨k, hk⟩ := hm
      omega
    · exact ⟨1, 4, by decide⟩
