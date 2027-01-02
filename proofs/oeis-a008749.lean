import OMAStatements.S_oeis_a008749

open PowerSeries OMA.S_oeis_a008749

def cS : ℕ → ℤ
  | 0 => 1
  | n+1 => bSeq n

theorem OMA.solution : type_of% @OMA.S_oeis_a008749.main := by
  intro f hf
  have hn : (1-X^2)*(1-X^3) ≠ (0 : ℤ⟦X⟧) := fun h => by
    simpa using congrArg (coeff 0) h
  have h : (1-X)*f = mk cS := by
    apply mul_right_cancel₀ hn
    rw [show (1-X)*f*((1-X^2)*(1-X^3)) = (1-X)*(1-X^2)*(1-X^3)*f by ring,hf]
    ring_nf
    ext (_|_|_|_|_|_|_|m) <;>
      simp [coeff_X_pow_mul',coeff_one,coeff_X_pow,cS,bSeq]
    split_ifs <;> omega
  constructor
  · simpa [sub_mul,cS] using congrArg (coeff 0) h
  · intro n
    have e := congrArg (coeff (n+1)) h
    simp [sub_mul,cS] at e
    omega
