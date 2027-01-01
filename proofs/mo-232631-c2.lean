import OMAStatements.S_mo_232631_c2

namespace OMA.S_mo_232631_c2

variable {m k : ℕ}

private lemma z_pos (v : Nat.Partition k) : 0 < z v.parts := by
  apply Finset.prod_pos
  intro i hi
  have h := v.parts_pos (Multiset.mem_toFinset.mp hi)
  exact mul_pos (pow_pos (by exact_mod_cast h) _) (by exact_mod_cast Nat.factorial_pos _)

private lemma normalize (v : Nat.Partition k) (x y α : ℚ) :
    y * (scale v * (x / ((k.factorial : ℚ) * 2 ^ (k - v.parts.card)))) *
      psNorm α v.parts = y * x * α ^ v.parts.card := by
  have hz := z_pos v
  have hk : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  unfold scale psNorm
  field_simp

private lemma recipe_spec (α : ℚ) (outer : Nat.Partition (m+k))
    (inner : Nat.Partition m) : IsSkew α outer inner (recipe α outer inner) := by
  intro f
  unfold productPair
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  unfold recipe
  rw [normalize, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold zonal psNorm
  simp only [Finset.mul_sum, Finset.sum_mul, Multiset.card_add, pow_add]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : kind b = kind a + v.parts
  · rw [if_pos h, if_pos h, h]
    ring
  · simp [h]

private lemma unique_coeff (α : ℚ) (hα : α ≠ 0) (outer : Nat.Partition (m+k))
    (inner : Nat.Partition m) (w u : Nat.Partition k → ℚ)
    (hw : IsSkew α outer inner w) (hu : IsSkew α outer inner u) : w = u := by
  classical
  funext v
  let f : Nat.Partition k → ℚ := fun t => if t = v then 1 else 0
  have e := (hw f).symm.trans (hu f)
  simp [f, ite_mul] at e
  have hz := z_pos v
  have hk : (0 : ℚ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hs : scale v ≠ 0 := by unfold scale; positivity
  have hn : psNorm α v.parts ≠ 0 := mul_ne_zero hz.ne' (pow_ne_zero _ hα)
  exact (e.resolve_right hn).resolve_right hs

end OMA.S_mo_232631_c2

open OMA.S_mo_232631_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_232631_c2.main := by
  intro α hα m k outer inner w
  constructor
  · intro hw
    exact unique_coeff α hα outer inner w _ hw (recipe_spec α outer inner)
  · rintro rfl
    exact recipe_spec α outer inner
