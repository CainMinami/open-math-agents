import OMAStatements.S_mo_65664_c2
-- Problem: mo-65664-c2
-- Upstream: open-math-agents statements/mo-65664-c2.lean (declaration OMA.S_mo_65664_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For `q ≥ 0` write `q = N/D` (`N = q.num.toNat`, `D = q.den`); Lagrange (`Nat.sum_four_squares`) writes `N·D = a²+b²+c²+d²`, so `q = N·D/D² = Σ (a_i/D)²`. Over `ℤ`, apply `Nat.sum_four_squares` to `n.toNat`. Converses: a sum of squares is nonnegative. The rest: `q = q.num / q.den` (`Rat.num_div_den`), `div_eq_div_iff`, `div_add_div`, `div_mul_div_comm` with casts.
-/

namespace OMA.P656

theorem sol_aux :
    (∀ q : ℚ, 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
    (∀ n : ℤ, 0 ≤ n ↔ ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
    (∀ q : ℚ, ∃ a b : ℤ, b ≠ 0 ∧ q = (a : ℚ) / b) ∧
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 →
      ((a : ℚ) / b = (c : ℚ) / d ↔ a * d = b * c) ∧
      (a : ℚ) / b + (c : ℚ) / d = ((a * d + b * c : ℤ) : ℚ) / ((b * d : ℤ) : ℚ) ∧
      (a : ℚ) / b * ((c : ℚ) / d) = ((a * c : ℤ) : ℚ) / ((b * d : ℤ) : ℚ)) := by
  refine ⟨fun q => ⟨fun hq => ?_, ?_⟩, fun n => ⟨fun hn => ?_, ?_⟩, fun q => ?_,
    fun a b c d hb hd => ?_⟩
  · have hnum : 0 ≤ q.num := Rat.num_nonneg.2 hq
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
    have hD : (q.den : ℚ) ≠ 0 := by positivity
    refine ⟨a / q.den, b / q.den, c / q.den, d / q.den, ?_⟩
    have hq' : q = (q.num.toNat : ℚ) / q.den := by
      rw [← Rat.num_div_den q]
      congr 1
      · rw [Rat.num_div_den q]; exact_mod_cast (Int.toNat_of_nonneg hnum).symm
      · rw [Rat.num_div_den q]
    have hc : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) =
        (q.num.toNat : ℚ) * q.den := by exact_mod_cast h
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, hc]
    conv_lhs => rw [hq']
    field_simp
  · rintro ⟨a, b, c, d, rfl⟩; positivity
  · obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n.toNat
    refine ⟨a, b, c, d, ?_⟩
    have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn
    rw [← this, ← h]; push_cast; ring
  · rintro ⟨a, b, c, d, rfl⟩; positivity
  · exact ⟨q.num, q.den, by exact_mod_cast q.den_nz, by push_cast; exact (Rat.num_div_den q).symm⟩
  · have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_⟩
    · rw [div_eq_div_iff hb' hd']
      constructor
      · intro h; have : a * d = c * b := by exact_mod_cast h
        linarith
      · intro h; have : (a : ℚ) * d = b * c := by exact_mod_cast h
        linarith
    · rw [div_add_div _ _ hb' hd']; push_cast; ring
    · rw [div_mul_div_comm]; push_cast; ring

end OMA.P656

theorem OMA.solution : type_of% @OMA.S_mo_65664_c2.main := OMA.P656.sol_aux
