import OMAReductions.R_oeis_a225767_R1_H2_R1

/-! Witnesses indexed by i for n = 2i+1. Zero marks 1 and 243,
which are excluded fifth powers. -/
namespace FifthSum

def values : List ℕ := [
  0, 8, 2, 4, 2, 2, 6, 2, 6, 10, 2, 14, 4, 2, 2, 22, 8, 2, 4, 2, 2, 10, 4, 2, 10,
  2, 6, 12, 2, 12, 12, 4, 2, 4, 2, 2, 4, 2, 2, 4, 2, 18, 4, 32, 14, 6, 4, 2, 6, 2,
  6, 6, 2, 2, 10, 20, 26, 22, 2, 2, 18, 20, 2, 4, 4, 2, 16, 2, 20, 4, 2, 6, 16, 2, 2,
  6, 10, 12, 4, 2, 2, 4, 2, 2, 4, 8, 6, 6, 4, 2, 30, 10, 12, 6, 4, 2, 4, 2, 2, 4,
  2, 8, 4, 2, 2, 66, 4, 8, 6, 2, 66, 16, 2, 12, 30, 2, 6, 4, 2, 2, 6, 0, 2, 12, 2,
  2, 4, 4, 12, 4, 2, 6, 4, 4, 8, 10, 4, 2, 4, 2, 2, 4, 2, 20, 28, 10, 6, 4, 4, 2]

local instance (priority := 2000) (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 100000 in
theorem checked : ∀ i : Fin 150, let n := 2*i.val+1
    let k := values.getD i 0
    n ≠ 1 → n ≠ 243 → 0 < k ∧ k ≤ 66 ∧ (k^5+n).Prime := by
  decide +kernel

end FifthSum

theorem OMA.solution : OMA.R_oeis_a225767_R1_H2_R1.H1 := by
  rintro n hn h ⟨i,rfl⟩
  have hh := FifthSum.checked ⟨i,by omega⟩ (h 1) (h 3)
  exact ⟨FifthSum.values.getD i 0,hh.1,hh.2.2⟩


