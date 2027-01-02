import OMAStatements.S_mo_284929_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-284929-c2.lean (declaration OMA.S_mo_284929_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Both sides are the same polynomial in `d` over `ℚ`: expanding
-- (1/2) d (d-2) (d-3) (d+3) = (1/2) d (d-2) (d² - 9) gives (1/2) d⁴ - d³ - (9/2) d² + 9 d.

theorem OMA.solution : type_of% @OMA.S_mo_284929_c2.main := by
  intro d _
  ring
