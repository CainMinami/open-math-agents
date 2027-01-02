import OMAReductions.R_mo_184209_R1
import Mathlib

open scoped BigOperators

theorem OMA.solution : OMA.R_mo_184209_R1.H2 := by
  unfold OMA.R_mo_184209_R1.H2
  classical
  intro n Q hQ
  choose q hq using hQ
  let den (t : Fin n × Fin n) : ℕ := (q t.1 t.2).den
  let k := ∏ t, den t
  have hk : 0 < k := Finset.prod_pos fun t _ => (q t.1 t.2).den_pos
  refine ⟨k, hk, fun i j => ?_⟩
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem den (Finset.mem_univ (i, j))
  refine ⟨(a : ℤ) * (q i j).num, ?_⟩
  rw [hq, Rat.cast_def, Int.cast_mul, Int.cast_natCast]
  have hk' : (k : ℝ) = ((q i j).den : ℝ) * a := by
    exact_mod_cast ha
  rw [hk']
  have hd : ((q i j).den : ℝ) ≠ 0 := by exact_mod_cast (q i j).den_ne_zero
  field_simp
