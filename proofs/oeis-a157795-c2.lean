import OMAStatements.S_oeis_a157795_c2

open OMA.S_oeis_a157795_c2

namespace Fujimura

abbrev Point := ℕ × ℕ × ℕ

def grid : Finset Point :=
  {(3,0,0), (0,3,0), (0,0,3), (2,1,0), (2,0,1), (1,2,0),
   (0,2,1), (1,0,2), (0,1,2), (1,1,1)}

def hit (S : Finset Point) (p : Point) : ℕ := if p ∈ S then 1 else 0

lemma bound (S : Finset Point) (h : Admissible 3 S) : S.card ≤ 6 := by
  have sub : S ⊆ grid := by
    rintro ⟨x,y,z⟩ hp
    have eq : x + y + z = 3 := h.1 _ hp
    have hx : x ≤ 3 := by omega
    have hy : y ≤ 3 - x := by omega
    have hz : z = 3 - (x + y) := by omega
    subst z
    interval_cases x <;> interval_cases y <;> decide
  have total : (∑ p ∈ grid, hit S p) = S.card := by
    simp only [hit, ← Finset.sum_filter]
    have e : grid.filter (· ∈ S) = S := by
      ext p
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hp => sub hp
    simp [e]
  simp [grid, Finset.sum_insert] at total
  have tri (a b c r : ℕ) (hr : 0 < r) :
      hit S (a+r,b,c) + hit S (a,b+r,c) + hit S (a,b,c+r) ≤ 2 := by
    have t := h.2 a b c r hr
    unfold hit
    split_ifs <;> first | omega | exact False.elim (t (by assumption) (by assumption) (by assumption))
  by_cases hc : (1,1,1) ∈ S
  · -- The centre pairs up the six non-corner boundary points.
    have mid : hit S (1,1,1) = 1 := by simp [hit, hc]
    have a := tri 1 1 0 1 (by decide)
    have b := tri 1 0 1 1 (by decide)
    have c := tri 0 1 1 1 (by decide)
    have d := tri 0 0 0 3 (by decide)
    norm_num at a b c d
    omega
  · -- The three unit triangles at the corners cover the boundary.
    have mid : hit S (1,1,1) = 0 := by simp [hit, hc]
    have a := tri 2 0 0 1 (by decide)
    have b := tri 0 2 0 1 (by decide)
    have c := tri 0 0 2 1 (by decide)
    norm_num at a b c
    omega

end Fujimura

theorem OMA.solution : type_of% @OMA.S_oeis_a157795_c2.main := by
  constructor
  · refine ⟨{(2,1,0), (2,0,1), (1,2,0), (0,2,1), (1,0,2), (0,1,2)}, ?_, by decide⟩
    constructor
    · simp
    · intro a b c r hr hx hy hz
      simp at hx hy hz
      omega
  · rintro k ⟨S, h, rfl⟩
    exact Fujimura.bound S h
