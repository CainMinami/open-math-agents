import OMAStatements.S_oeis_a221701_c2

-- Upstream: lefttosolve statements/oeis-a221701-c2.lean (declaration OMA.S_oeis_a221701_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (paper route sketched by Alienchisel in #129624 and in the report #352139): for j ≥ 0,
-- a(j+2) = (j+1) B(j+1) - 4 (j+1)/((j+3)(j+4)) B(j+2) + 2^(2j+3) with B the central binomial
-- coefficient, since (m+1)(m+2) C(2m, m-2) = m (m-1) C(2m, m). By (i+1) B(i+1) = 2(2i+1) B(i) all
-- binomial parts of the four terms are rational multiples of B(k+1) (n = k + 3), and the
-- remaining identity in k is checked by `field_simp` and `ring`.

namespace OMA.S_oeis_a221701_c2.Pf

open OMA.S_oeis_a221701_c2

lemma choose_rel (j : ℕ) :
    (2 * j + 4).choose j * ((j + 3) * (j + 4)) = (2 * j + 4).choose (j + 2) * ((j + 1) * (j + 2)) := by
  have h1 := Nat.choose_succ_right_eq (2 * j + 4) j
  have h2 := Nat.choose_succ_right_eq (2 * j + 4) (j + 1)
  have e1 : 2 * j + 4 - j = j + 4 := by omega
  have e2 : 2 * j + 4 - (j + 1) = j + 3 := by omega
  rw [e1] at h1; rw [e2] at h2
  calc (2 * j + 4).choose j * ((j + 3) * (j + 4))
      = ((2 * j + 4).choose j * (j + 4)) * (j + 3) := by ring
    _ = ((2 * j + 4).choose (j + 1) * (j + 1)) * (j + 3) := by rw [h1]
    _ = ((2 * j + 4).choose (j + 1) * (j + 3)) * (j + 1) := by ring
    _ = ((2 * j + 4).choose (j + 1 + 1) * (j + 1 + 1)) * (j + 1) := by rw [h2]
    _ = (2 * j + 4).choose (j + 2) * ((j + 1) * (j + 2)) := by ring

/-- the central binomial coefficient as a rational number -/
def B (i : ℕ) : ℚ := (Nat.centralBinom i : ℚ)

lemma B_succ (i : ℕ) : B (i + 1) = 2 * (2 * (i : ℚ) + 1) / ((i : ℚ) + 1) * B i := by
  have h := Nat.succ_mul_centralBinom_succ i
  have h' : ((i : ℚ) + 1) * B (i + 1) = 2 * (2 * (i : ℚ) + 1) * B i := by
    unfold B; exact_mod_cast h
  have hi : (i : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  linear_combination h'

lemma a_eq (j : ℕ) : a (j + 2) = ((j : ℚ) + 1) * B (j + 1)
    - 4 * ((j : ℚ) + 1) / (((j : ℚ) + 3) * ((j : ℚ) + 4)) * B (j + 2) + 2 ^ (2 * j + 3) := by
  unfold a f B
  have e1 : 2 * (j + 2) - 2 = 2 * (j + 1) := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  have e3 : j + 2 - 2 = j := by omega
  have e4 : 2 * (j + 2) - 1 = 2 * j + 3 := by omega
  have e5 : 2 * (j + 2) = 2 * j + 4 := by omega
  rw [e1, e2, e3, e4, e5, Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose]
  have e6 : 2 * (j + 2) = 2 * j + 4 := by omega
  rw [e6]
  have hc : ((2 * j + 4).choose j : ℚ) * (((j : ℚ) + 3) * ((j : ℚ) + 4)) =
      ((2 * j + 4).choose (j + 2) : ℚ) * (((j : ℚ) + 1) * ((j : ℚ) + 2)) := by
    exact_mod_cast choose_rel j
  have h3 : ((j : ℚ) + 3) * ((j : ℚ) + 4) ≠ 0 := by positivity
  have h2 : ((j : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  have hcj : ((2 * j + 4).choose j : ℚ) = ((2 * j + 4).choose (j + 2) : ℚ) *
      (((j : ℚ) + 1) * ((j : ℚ) + 2)) / (((j : ℚ) + 3) * ((j : ℚ) + 4)) := by
    rw [eq_div_iff h3]; exact hc
  rw [hcj]
  field_simp
  ring

end OMA.S_oeis_a221701_c2.Pf

open OMA.S_oeis_a221701_c2 OMA.S_oeis_a221701_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_oeis_a221701_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have t0 : a (k + 3 + 2) = a ((k + 3) + 2) := rfl
  have i1 : k + 3 + 1 = (k + 2) + 2 := by omega
  have i2 : k + 3 = (k + 1) + 2 := by omega
  have i3 : k + 3 - 1 = k + 2 := by omega
  rw [i1, i3, a_eq (k + 3), a_eq (k + 2), a_eq k]
  rw [show k + 1 + 2 = (k + 1) + 2 from rfl] at *
  conv_lhs => rw [show a (k + 3) = a ((k + 1) + 2) from rfl, a_eq (k + 1)]
  have b5 : B (k + 3 + 2) = B (k + 4 + 1) := rfl
  rw [b5, B_succ (k + 4), show k + 4 = k + 3 + 1 from rfl, B_succ (k + 3),
    show k + 3 = k + 2 + 1 from rfl, B_succ (k + 2), show k + 2 = k + 1 + 1 from rfl,
    B_succ (k + 1)]
  rw [show 2 * (k + 3) + 3 = 2 * k + 3 + 6 by ring, show 2 * (k + 2) + 3 = 2 * k + 3 + 4 by ring,
    show 2 * (k + 1) + 3 = 2 * k + 3 + 2 by ring]
  push_cast
  field_simp
  ring
