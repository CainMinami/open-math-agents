import OMAStatements.S_mo_336378_c2
import Mathlib

-- Problem: mo-336378-c2: Holder-type control transfers Cauchy subsequences
-- Upstream: statements/mo-336378-c2.lean (declaration OMA.S_mo_336378_c2.main)
-- Credit: @taka12167
open OMA.S_mo_336378_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_336378_c2.main := by
  intro X Y Z dY dZ f g C q hC hq hfg hcomp hY u
  obtain ⟨s, hs, hcau⟩ := hY u
  refine ⟨s, hs, hcomp _ ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hcau (ε ^ q / C) (by positivity)
  refine ⟨N, fun i j hi hj => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have h1 : ε ^ q ≤ dZ (g (u (s i))) (g (u (s j))) ^ q := pow_le_pow_left₀ hε.le hge q
  have h2 := hfg (u (s i)) (u (s j))
  have h3 := hN i j hi hj
  have h4 : C * dY (f (u (s i))) (f (u (s j))) < ε ^ q := by
    have := mul_lt_mul_of_pos_left h3 hC
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  linarith
