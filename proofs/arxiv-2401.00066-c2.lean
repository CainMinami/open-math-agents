import OMAStatements.S_arxiv_2401_00066_c2
import Mathlib

/-!
Proof of arxiv-2401.00066-c2. Source of the argument: Jae Hwang Lee, A Quantum H^*(T)-module via Quasimap
Invariants, https://arxiv.org/abs/2401.00066, Sections 5 and 6 (the relations of the Lemma of Section 6, the
generating set 1, x_2, x_4, x_2 x_4 and the comparison matrix of the last Proposition).

Outline. (a) The generating series of the invariants are summed with binom(2d,d) d = 2 (2d-1) binom(2d-2,d-1).
(b) With F = 1 + f the identity F^2 (1 - 4 q_4) = 1 follows from the differential equation
(1 - 4z) F' = 2 F. (c) The matrices of the two operators commute and satisfy the relations of the Batyrev ring,
so the polynomial ring acts through the Batyrev ring. (d) The classes 1, x_2, x_4, x_2 x_4 span the Batyrev ring
over C[[q_2, q_4]], by explicit reduction, and evaluation at 1 sends them to a basis (the matrix has
determinant F^3), so evaluation at 1 is the isomorphism.
-/

namespace OMA.S_arxiv_2401_00066_c2

theorem centralSq :
    (PowerSeries.mk (fun d => ((2 * d).choose d : ℂ))) ^ 2 * (1 - 4 * PowerSeries.X) = 1 := by
  set B : PowerSeries ℂ := PowerSeries.mk (fun d => ((2 * d).choose d : ℂ)) with hB
  have h1 : (1 - 4 * PowerSeries.X) * PowerSeries.derivative ℂ B = 2 * B := by
    have h4 : (4 : PowerSeries ℂ) = PowerSeries.C 4 := (map_ofNat _ 4).symm
    have h2 : (2 : PowerSeries ℂ) = PowerSeries.C 2 := (map_ofNat _ 2).symm
    ext n
    rw [sub_mul, one_mul, map_sub, h4, h2, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
    have hc : ∀ n : ℕ, ((n : ℂ) + 1) * ((2 * (n + 1)).choose (n + 1) : ℂ)
        = 2 * (2 * n + 1) * ((2 * n).choose n : ℂ) := by
      intro n
      have := Nat.succ_mul_centralBinom_succ n
      simp only [Nat.centralBinom] at this
      exact_mod_cast this
    have h := hc n
    rcases n with _ | n
    · rw [PowerSeries.coeff_zero_X_mul]
      simp only [PowerSeries.coeff_derivative, hB, PowerSeries.coeff_mk]
      push_cast at h ⊢
      linear_combination h
    · rw [PowerSeries.coeff_succ_X_mul]
      simp only [PowerSeries.coeff_derivative, hB, PowerSeries.coeff_mk]
      push_cast at h ⊢
      linear_combination h
  apply PowerSeries.derivative.ext
  · have h4 : PowerSeries.derivative ℂ (4 : PowerSeries ℂ) = 0 := by
      have : (4 : PowerSeries ℂ) = PowerSeries.C 4 := (map_ofNat _ 4).symm
      rw [this, PowerSeries.derivative_C]
    have h1' : PowerSeries.derivative ℂ (1 : PowerSeries ℂ) = 0 := PowerSeries.derivative_one
    rw [Derivation.leibniz, PowerSeries.derivative_pow, map_sub, Derivation.leibniz, h4, h1',
      PowerSeries.derivative_X]
    simp only [smul_eq_mul]
    push_cast
    linear_combination (2 * B) * h1
  · simp [hB]

noncomputable def J (a : ℕ) (u : ℕ → ℂ) : Coeffs := fun β => if β 0 = a then u (β 1) else 0

theorem coeff_J (a : ℕ) (u : ℕ → ℂ) (β : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff β (J a u) = if β 0 = a then u (β 1) else 0 := rfl

theorem q2_J (a : ℕ) (u : ℕ → ℂ) : q₂ * J a u = J (a + 1) u := by
  ext β
  rw [q₂, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, coeff_J, coeff_J]
  by_cases h : Finsupp.single 0 1 ≤ β
  · have h' : 1 ≤ β 0 := by simpa using h 0
    rw [if_pos h]
    have e : (β 0 - 1 = a) ↔ (β 0 = a + 1) := by omega
    simp [e]
  · have h' : ¬ 1 ≤ β 0 := by
      intro h1
      exact h (by simpa [Finsupp.single_le_iff] using h1)
    rw [if_neg h, if_neg (show ¬ β 0 = a + 1 by omega)]

theorem q4_J (a : ℕ) (u : ℕ → ℂ) :
    q₄ * J a u = J a (fun d => if d = 0 then 0 else u (d - 1)) := by
  ext β
  rw [q₄, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, coeff_J, coeff_J]
  by_cases h : Finsupp.single 1 1 ≤ β
  · have h' : 1 ≤ β 1 := by simpa using h 1
    rw [if_pos h]
    have e : β 1 ≠ 0 := by omega
    simp [e]
  · have h' : ¬ 1 ≤ β 1 := by
      intro h1
      exact h (by simpa [Finsupp.single_le_iff] using h1)
    have h0 : β 1 = 0 := by omega
    rw [if_neg h]
    simp [h0]

theorem C_J (c : ℂ) (a : ℕ) (u : ℕ → ℂ) :
    MvPowerSeries.C c * J a u = J a (fun d => c * u d) := by
  ext β
  rw [MvPowerSeries.coeff_C_mul, coeff_J, coeff_J]
  split_ifs <;> simp

noncomputable def cb (d : ℕ) : ℂ := ((2 * d).choose d : ℂ)

theorem cb_zero : cb 0 = 1 := by simp [cb]

theorem cb_succ (n : ℕ) : ((n : ℂ) + 1) * cb (n + 1) = 2 * (2 * n + 1) * cb n := by
  have := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom] at this
  unfold cb
  exact_mod_cast this

theorem f_J : f = J 0 (fun d => if d = 0 then 0 else cb d) := by
  ext β
  rw [coeff_J]
  change (if β 0 = 0 ∧ 1 ≤ β 1 then ((2 * β 1).choose (β 1) : ℂ) else 0) = _
  by_cases h0 : β 0 = 0 <;> by_cases h1 : β 1 = 0 <;> simp [h0, h1, cb, Nat.one_le_iff_ne_zero]

theorem F_J : 1 + f = J 0 cb := by
  ext β
  rw [map_add, f_J, coeff_J, coeff_J, MvPowerSeries.coeff_one]
  have e : β = 0 ↔ β 0 = 0 ∧ β 1 = 0 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i <;> simp [h0, h1]
  by_cases h0 : β 0 = 0 <;> by_cases h1 : β 1 = 0 <;> simp [e, h0, h1, cb_zero]

theorem F_sq : (1 + f) ^ 2 * (1 - 4 * q₄) = 1 := by
  have hs : PowerSeries.HasSubst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) :=
    PowerSeries.HasSubst.X 1
  have h : PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ)
      (PowerSeries.mk (fun d => ((2 * d).choose d : ℂ))) = 1 + f := by
    rw [F_J]
    ext β
    rw [PowerSeries.coeff_subst_single, coeff_J, PowerSeries.coeff_mk]
    have e : β = Finsupp.single 1 (β 1) ↔ β 0 = 0 := by
      constructor
      · intro h; rw [h]; simp
      · intro h0
        ext i; fin_cases i <;> simp [h0]
    simp only [e, cb]
  have h2 := congrArg (PowerSeries.substAlgHom (S := ℂ) hs) centralSq
  rw [map_mul, map_pow, map_sub, map_one, map_mul, map_ofNat, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom, h] at h2
  exact h2

theorem two_half : 2 * half = 1 := by
  have : (2 : Coeffs) = MvPowerSeries.C 2 := (map_ofNat _ 2).symm
  rw [half, this, ← map_mul]
  norm_num

theorem p_J : half * f = J 0 (fun d => if d = 0 then 0 else cb d / 2) := by
  rw [f_J, half, C_J]
  congr 1
  funext d
  split_ifs <;> ring

theorem qqF_J : q₂ * q₄ * (1 + f) = J 1 (fun d => if d = 0 then 0 else cb (d - 1)) := by
  rw [F_J, mul_assoc, q4_J, q2_J]

theorem qF_J : q₂ * (1 + f) = J 1 cb := by
  rw [F_J, q2_J]

theorem qp_J : half * q₂ * f = J 1 (fun d => if d = 0 then 0 else cb d / 2) := by
  rw [mul_comm half, mul_assoc, p_J, q2_J]

theorem neg_J (a : ℕ) (u : ℕ → ℂ) : -J a u = J a (fun d => -u d) := by
  ext β
  rw [map_neg, coeff_J, coeff_J]
  split_ifs <;> simp

theorem two_J (a : ℕ) (u : ℕ → ℂ) : 2 * J a u = J a (fun d => 2 * u d) := by
  have : (2 : Coeffs) = MvPowerSeries.C 2 := (map_ofNat _ 2).symm
  rw [this, C_J]

theorem coeff_L (k : Fin 2) (j i : Fin 4) (β : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff β (lightSeries k j i) = lightInvariant k (β 0) (β 1) j i := rfl

theorem tp_symm (a d : ℕ) (j i : Fin 4) : twoPointed a d j i = twoPointed a d i j := by
  fin_cases j <;> fin_cases i <;> simp [twoPointed, withOne, withPoint]

theorem L_symm (k : Fin 2) (j i : Fin 4) : lightSeries k j i = lightSeries k i j := by
  ext β
  rw [coeff_L, coeff_L, lightInvariant, lightInvariant, tp_symm]
  fin_cases k <;> fin_cases j <;> fin_cases i <;> simp [pairing]

theorem eqJ0 (k : Fin 2) (j i : Fin 4) (u : ℕ → ℂ)
    (h0 : ∀ d, lightInvariant k 0 d j i = u d)
    (h1 : ∀ a d, lightInvariant k (a + 1) d j i = 0) : lightSeries k j i = J 0 u := by
  ext β
  rw [coeff_L, coeff_J]
  rcases h : β 0 with _ | a
  · simp [h0]
  · simp [h1]

theorem eqJ1 (k : Fin 2) (j i : Fin 4) (u : ℕ → ℂ)
    (h0 : ∀ d, lightInvariant k 0 d j i = 0)
    (h1 : ∀ d, lightInvariant k 1 d j i = u d)
    (h2 : ∀ a d, lightInvariant k (a + 2) d j i = 0) : lightSeries k j i = J 1 u := by
  ext β
  rw [coeff_L, coeff_J]
  rcases h : β 0 with _ | _ | a
  · simp [h0]
  · simp [h1]
  · simp [h2]

theorem eqZ (k : Fin 2) (j i : Fin 4)
    (h : ∀ a d, lightInvariant k a d j i = 0) : lightSeries k j i = 0 := by
  ext β
  rw [coeff_L, h]; simp

theorem L_zero (k : Fin 2) (j i : Fin 4) 
    (h : (j, i) ∈ ({(0,0),(0,3),(3,0),(3,3),(1,1),(1,2),(2,1),(2,2)} : Finset (Fin 4 × Fin 4))) :
    lightSeries k j i = 0 := by
  apply eqZ
  intro a d
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases k <;> simp [lightInvariant, pairing, twoPointed, withOne, withPoint]

theorem odd_ne (d : ℕ) : (2 * (d : ℂ) - 1) ≠ 0 := by
  intro h
  have h1 : (2 * (d : ℂ)) = 1 := by linear_combination h
  have h2 : 2 * d = 1 := by exact_mod_cast h1
  omega

theorem L001 : lightSeries 0 0 1 = -(half * f) := by
  rw [p_J, neg_J]
  apply eqJ0
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lightInvariant, pairing]
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [lightInvariant, hd.ne', twoPointed, withOne, cb]
      field_simp
  · intro a d
    simp [lightInvariant, twoPointed, withPoint]

theorem L002 : lightSeries 0 0 2 = 1 + f := by
  rw [F_J]
  apply eqJ0
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lightInvariant, pairing, cb]
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [lightInvariant, hd.ne', twoPointed, withOne, cb]
      field_simp
  · intro a d
    simp [lightInvariant, twoPointed, withPoint]

theorem L101 : lightSeries 1 0 1 = 1 + f := by
  rw [F_J]
  apply eqJ0
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lightInvariant, pairing, cb]
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [lightInvariant, hd.ne', twoPointed, withOne, cb]
      field_simp
  · intro a d
    simp [lightInvariant, twoPointed, withPoint]

theorem L102 : lightSeries 1 0 2 = -(2 * (1 + f)) := by
  rw [F_J, two_J, neg_J]
  apply eqJ0
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lightInvariant, pairing, cb]
    · have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp [lightInvariant, hd.ne', twoPointed, withOne, cb]
      field_simp
  · intro a d
    simp [lightInvariant, twoPointed, withPoint]

theorem L013 : lightSeries 0 1 3 = q₂ * q₄ * (1 + f) := by
  rw [qqF_J]
  apply eqJ1
  · intro d
    simp [lightInvariant, pairing, twoPointed]
  · intro d
    rcases d with _ | d
    · simp [lightInvariant, twoPointed, withPoint]
    · have h := cb_succ d
      have h1 : (2 * (d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * d)
      have h3 : 2 * ((d : ℂ) + 1) - 1 = 2 * d + 1 := by ring
      simp [lightInvariant, twoPointed, withPoint]
      change ((d : ℂ) + 1) * (cb (d + 1) / (2 * (2 * ((d : ℂ) + 1) - 1))) = _
      rw [h3, mul_div_assoc', div_eq_iff (mul_ne_zero two_ne_zero h1)]
      linear_combination h
  · intro a d
    simp [lightInvariant, twoPointed]

theorem L023 : lightSeries 0 2 3 = -(2 * (q₂ * q₄ * (1 + f))) := by
  rw [qqF_J, two_J, neg_J]
  apply eqJ1
  · intro d
    simp [lightInvariant, pairing, twoPointed]
  · intro d
    rcases d with _ | d
    · simp [lightInvariant, twoPointed, withPoint]
    · have h := cb_succ d
      have h1 : (2 * (d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * d)
      have h3 : 2 * ((d : ℂ) + 1) - 1 = 2 * d + 1 := by ring
      simp [lightInvariant, twoPointed, withPoint]
      change ((d : ℂ) + 1) * (-cb (d + 1) / (2 * ((d : ℂ) + 1) - 1)) = _
      rw [h3, mul_div_assoc', div_eq_iff h1]
      linear_combination -h
  · intro a d
    simp [lightInvariant, twoPointed]

theorem L113 : lightSeries 1 1 3 = -(half * q₂ * f) := by
  rw [qp_J, neg_J]
  apply eqJ1
  · intro d
    simp [lightInvariant, pairing, twoPointed]
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lightInvariant, twoPointed, withPoint]
    · have h1 := odd_ne d
      simp [lightInvariant, twoPointed, withPoint, hd.ne', cb]
      field_simp
      ring
  · intro a d
    simp [lightInvariant, twoPointed]

theorem L123 : lightSeries 1 2 3 = q₂ * (1 + f) := by
  rw [qF_J]
  apply eqJ1
  · intro d
    simp [lightInvariant, pairing, twoPointed]
  · intro d
    have h1 := odd_ne d
    simp [lightInvariant, twoPointed, withPoint, cb]
    field_simp
    ring
  · intro a d
    simp [lightInvariant, twoPointed]

theorem qstar_zero (φ : Cohomology) : star 0 φ =
    ![q₂ * q₄ * (1 + f) * φ 1 - 2 * (q₂ * q₄ * (1 + f)) * φ 2, φ 0,
      -(half * f) * φ 0 + q₂ * q₄ * (1 + f) * φ 3, -(half * f) * φ 1 + (1 + f) * φ 2] := by
  have h2 : (MvPowerSeries.C 2 : Coeffs) = 2 := map_ofNat _ 2
  funext m
  simp only [star, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_symm 0 1 0, L_symm 0 2 0, L_symm 0 3 1, L_symm 0 3 2,
    L001, L002, L013, L023, L_zero 0 0 0 (by decide), L_zero 0 0 3 (by decide), L_zero 0 3 0 (by decide),
    L_zero 0 3 3 (by decide), L_zero 0 1 1 (by decide), L_zero 0 1 2 (by decide), L_zero 0 2 1 (by decide),
    L_zero 0 2 2 (by decide)]
  fin_cases m <;> simp [dualBasis, h2] <;> try ring
  linear_combination (- φ 0 * f) * two_half

theorem qstar_one (φ : Cohomology) : star 1 φ =
    ![-(half * q₂ * f) * φ 1 + q₂ * (1 + f) * φ 2, q₂ * φ 3,
      (1 + f) * φ 0 - (half * q₂ * f) * φ 3, (1 + f) * φ 1 - 2 * (1 + f) * φ 2] := by
  have h2 : (MvPowerSeries.C 2 : Coeffs) = 2 := map_ofNat _ 2
  funext m
  simp only [star, Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, L_symm 1 1 0, L_symm 1 2 0, L_symm 1 3 1, L_symm 1 3 2,
    L101, L102, L113, L123, L_zero 1 0 0 (by decide), L_zero 1 0 3 (by decide), L_zero 1 3 0 (by decide),
    L_zero 1 3 3 (by decide), L_zero 1 1 1 (by decide), L_zero 1 1 2 (by decide), L_zero 1 2 1 (by decide),
    L_zero 1 2 2 (by decide)]
  fin_cases m <;> simp [dualBasis, h2] <;> try ring
  linear_combination (- φ 3 * q₂ * f) * two_half

theorem key : half * f + (half * f) ^ 2 = q₄ * (1 + f) ^ 2 := by
  have h1 := F_sq
  have h2 := two_half
  linear_combination (half ^ 2) * h1 + (-half * f + q₄ * (1 + f) ^ 2 * (2 * half + 1)) * h2

theorem f_eq : f = 2 * (half * f) := by
  linear_combination (-f) * two_half

theorem comm01 : star 0 * star 1 = star 1 * star 0 := by
  apply LinearMap.ext
  intro φ
  have hk := key
  have hf := f_eq
  rw [Module.End.mul_apply, Module.End.mul_apply, qstar_zero, qstar_one, qstar_one, qstar_zero]
  have e : half * q₂ * f = q₂ * (half * f) := by ring
  rw [e]
  generalize half * f = p at *
  generalize f = g at *
  subst hf
  funext m
  fin_cases m <;> simp
  · linear_combination (2 * φ 0 * q₂) * hk
  · ring
  · ring
  · linear_combination (-2 * φ 3 * q₂) * hk

theorem rel1 (φ : Cohomology) : star 0 (star 0 φ) = q₄ • star 1 (star 1 φ) := by
  have hk := key
  have hf := f_eq
  rw [qstar_zero, qstar_zero, qstar_one, qstar_one]
  have e : half * q₂ * f = q₂ * (half * f) := by ring
  rw [e]
  generalize half * f = p at *
  generalize f = g at *
  subst hf
  funext m
  fin_cases m <;> simp
  · linear_combination (2 * φ 3 * q₂ ^ 2 * q₄) * hk
  · ring
  · ring
  · linear_combination (-2 * φ 0) * hk

theorem rel2 (φ : Cohomology) :
    (2 : Coeffs) • star 0 (star 1 φ) + star 1 (star 1 φ) = q₂ • φ := by
  have hk := key
  have hf := f_eq
  rw [qstar_zero, qstar_one, qstar_one]
  have e : half * q₂ * f = q₂ * (half * f) := by ring
  rw [e]
  generalize half * f = p at *
  generalize f = g at *
  subst hf
  funext m
  fin_cases m <;> simp
  · linear_combination (-2 * q₂ * (-2 * φ 0 + φ 3 * q₂)) * hk
  · ring
  · linear_combination (-2 * q₂ * (φ 1 - 2 * φ 2)) * hk
  · ring

theorem exists_poly_hom {R E : Type*} [CommRing R] [Ring E] [Algebra R E] (S₀ S₁ : E)
    (hc : S₀ * S₁ = S₁ * S₀) :
    ∃ θ : MvPolynomial (Fin 4) R →ₐ[R] E,
      θ (MvPolynomial.X 0) = S₀ ∧ θ (MvPolynomial.X 1) = S₀ ∧
      θ (MvPolynomial.X 2) = S₀ + S₀ + S₁ ∧ θ (MvPolynomial.X 3) = S₁ := by
  have hcomm : ∀ a ∈ ({S₀, S₁} : Set E), ∀ b ∈ ({S₀, S₁} : Set E), a * b = b * a := by
    intro a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact hc | exact hc.symm
  letI : CommRing (Algebra.adjoin R ({S₀, S₁} : Set E)) := Algebra.adjoinCommRingOfComm R hcomm
  let s₀ : Algebra.adjoin R ({S₀, S₁} : Set E) := ⟨S₀, Algebra.subset_adjoin (by simp)⟩
  let s₁ : Algebra.adjoin R ({S₀, S₁} : Set E) := ⟨S₁, Algebra.subset_adjoin (by simp)⟩
  refine ⟨(Algebra.adjoin R ({S₀, S₁} : Set E)).val.comp
    (MvPolynomial.aeval ![s₀, s₀, s₀ + s₀ + s₁, s₁]), ?_, ?_, ?_, ?_⟩
  · simp [s₀]
  · simp [s₀]
  · simp [s₀, s₁]
  · simp [s₁]

theorem exists_bat_hom :
    ∃ θ : BatyrevRing →ₐ[Coeffs] Module.End Coeffs Cohomology,
      θ (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1)) = star 0 ∧
      θ (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3)) = star 1 := by
  obtain ⟨θ, h0, h1, h2, h3⟩ := exists_poly_hom (R := Coeffs) (star 0) (star 1) comm01
  have hC : ∀ c, θ (MvPolynomial.C c) = algebraMap Coeffs _ c := fun c => θ.commutes c
  have hI : ∀ a ∈ batyrevIdeal, θ a = 0 := by
    have : batyrevIdeal ≤ RingHom.ker θ := by
      rw [batyrevIdeal, Ideal.span_le]
      rintro a (⟨m, rfl⟩ | rfl | rfl)
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        simp only [Fin.sum_univ_four, map_add, map_mul, hC, Fin.sum_univ_two, h0, h1, h2, h3]
        apply LinearMap.ext
        intro φ
        funext i
        simp [ray, Algebra.algebraMap_eq_smul_one]
        ring
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        rw [map_sub, map_mul, map_mul, map_pow, hC, h0, h1, h3]
        apply LinearMap.ext
        intro φ
        have := rel1 φ
        simp [pow_two, Algebra.algebraMap_eq_smul_one, this]
      · rw [SetLike.mem_coe, RingHom.mem_ker]
        rw [map_sub, map_mul, hC, h2, h3]
        apply LinearMap.ext
        intro φ
        have := rel2 φ
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
          Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply]
        rw [← this, two_smul]
        abel
    exact fun a ha => this ha
  exact ⟨Ideal.Quotient.liftₐ batyrevIdeal θ hI, h1, h3⟩

theorem bat_rel1 : (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 0)) =
    Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) := by
  rw [Ideal.Quotient.eq]
  have h : ((∑ i, MvPolynomial.C (((∑ j, (![-1, 0] : Fin 2 → ℤ) j * ray i j : ℤ) : Coeffs)) *
      MvPolynomial.X i : MvPolynomial (Fin 4) Coeffs)) ∈ batyrevIdeal :=
    Ideal.subset_span (Or.inl ⟨![-1, 0], rfl⟩)
  simp [Fin.sum_univ_four, ray] at h
  convert h using 1
  ring

theorem bat_rel2 : (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 2)) =
    2 * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) +
      Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) := by
  have h : ((∑ i, MvPolynomial.C (((∑ j, (![0, 1] : Fin 2 → ℤ) j * ray i j : ℤ) : Coeffs)) *
      MvPolynomial.X i : MvPolynomial (Fin 4) Coeffs)) ∈ batyrevIdeal :=
    Ideal.subset_span (Or.inl ⟨![0, 1], rfl⟩)
  rw [← Ideal.Quotient.eq_zero_iff_mem] at h
  simp [Fin.sum_univ_four, ray] at h
  have h1 := bat_rel1
  have t : Ideal.Quotient.mk batyrevIdeal 2 = 2 := map_ofNat _ 2
  rw [t] at h
  linear_combination -h + 2 * h1

theorem bat_rel3 : (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1)) ^ 2 =
    algebraMap Coeffs BatyrevRing q₄ * (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3)) ^ 2 := by
  have h : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C q₄ * MvPolynomial.X 3 ^ 2 :
      MvPolynomial (Fin 4) Coeffs) ∈ batyrevIdeal :=
    Ideal.subset_span (Or.inr (Or.inl rfl))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_pow, bat_rel1] at h
  change _ - algebraMap Coeffs BatyrevRing q₄ * _ = 0 at h
  linear_combination h

theorem bat_rel4 : (2 * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) +
      Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3)) *
      Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) = algebraMap Coeffs BatyrevRing q₂ := by
  have h : (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.C q₂ :
      MvPolynomial (Fin 4) Coeffs) ∈ batyrevIdeal :=
    Ideal.subset_span (Or.inr (Or.inr rfl))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, bat_rel2] at h
  change _ - algebraMap Coeffs BatyrevRing q₂ = 0 at h
  linear_combination h

theorem bat_span (b : BatyrevRing) : ∃ c : Cohomology,
    b = algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) +
      algebraMap Coeffs BatyrevRing (c 2) * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) +
      algebraMap Coeffs BatyrevRing (c 3) * (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) *
        Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3)) := by
  have r0 := bat_rel1
  have r2 := bat_rel2
  have r3 := bat_rel3
  have r4 := bat_rel4
  have e0 := congrArg (algebraMap Coeffs BatyrevRing) F_sq
  simp only [map_mul, map_pow, map_sub, map_one, map_ofNat] at e0
  generalize hF : algebraMap Coeffs BatyrevRing (1 + f) = F at *
  generalize hx : Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) = x at *
  generalize hy : Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) = y at *
  generalize hq : algebraMap Coeffs BatyrevRing q₂ = q at *
  generalize hr : algebraMap Coeffs BatyrevRing q₄ = r at *
  have k : x ^ 2 * y = q * r * F ^ 2 * (y - 2 * x) := by
    linear_combination (F ^ 2 * y) * r3 + (F ^ 2 * (r * y - 2 * r * x)) * r4 - (x ^ 2 * y) * e0
  have mulx : ∀ b : BatyrevRing, (∃ c : Cohomology, b = algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) → (∃ c : Cohomology, b * x =
      algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨![q₂ * q₄ * c 1, c 0 - 2 * q₂ * q₄ * (1 + f) ^ 2 * c 3, q₂ * q₄ * (1 + f) ^ 2 * c 3,
      c 2 - 2 * q₄ * c 1], ?_⟩
    simp only [Matrix.cons_val, map_mul, map_sub, map_pow, map_ofNat, hF, hq, hr]
    generalize algebraMap Coeffs BatyrevRing (c 0) = c0
    generalize algebraMap Coeffs BatyrevRing (c 1) = c1
    generalize algebraMap Coeffs BatyrevRing (c 2) = c2
    generalize algebraMap Coeffs BatyrevRing (c 3) = c3
    linear_combination c3 * k + c1 * r3 + c1 * r * r4
  have muly : ∀ b : BatyrevRing, (∃ c : Cohomology, b = algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) → (∃ c : Cohomology, b * y =
      algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨![q₂ * c 2, q₂ * c 3 + 4 * q₂ * q₄ * (1 + f) ^ 2 * c 3,
      c 0 - 2 * q₂ * q₄ * (1 + f) ^ 2 * c 3, c 1 - 2 * c 2], ?_⟩
    simp only [Matrix.cons_val, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, hq, hr]
    rw [← map_one (algebraMap Coeffs BatyrevRing), ← map_add, hF]
    generalize algebraMap Coeffs BatyrevRing (c 0) = c0
    generalize algebraMap Coeffs BatyrevRing (c 1) = c1
    generalize algebraMap Coeffs BatyrevRing (c 2) = c2
    generalize algebraMap Coeffs BatyrevRing (c 3) = c3
    linear_combination (-2 * c3) * k + (c2 + c3 * x) * r4
  have add : ∀ b b' : BatyrevRing, (∃ c : Cohomology, b = algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) → (∃ c : Cohomology, b' =
      algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) → (∃ c : Cohomology, b + b' =
      algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * x + algebraMap Coeffs BatyrevRing (c 2) * y +
      algebraMap Coeffs BatyrevRing (c 3) * (x * y)) := by
    rintro _ _ ⟨c, rfl⟩ ⟨c', rfl⟩
    refine ⟨c + c', ?_⟩
    simp only [Pi.add_apply, map_add]
    ring
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction g using MvPolynomial.induction_on with
  | C a =>
    refine ⟨![a, 0, 0, 0], ?_⟩
    simp
    rfl
  | add g g' h h' =>
    rw [map_add]
    exact add _ _ h h'
  | mul_X g i h =>
    rw [map_mul]
    fin_cases i
    · change ∃ c : Cohomology, _ * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 0) = _
      rw [r0]
      exact mulx _ h
    · change ∃ c : Cohomology, _ * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) = _
      rw [hx]
      exact mulx _ h
    · change ∃ c : Cohomology, _ * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 2) = _
      rw [r2, mul_add, two_mul, mul_add]
      exact add _ _ (add _ _ (mulx _ h) (mulx _ h)) (muly _ h)
    · change ∃ c : Cohomology, _ * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) = _
      rw [hy]
      exact muly _ h

theorem table :
    (star 0 (T 0) = T 1 - (half * f) • T 2 ∧
      star 0 (T 1) = (q₂ * q₄ * (1 + f)) • T 0 - (half * f) • T 3 ∧
      star 0 (T 2) = (-2 * q₂ * q₄ * (1 + f)) • T 0 + (1 + f) • T 3 ∧
      star 0 (T 3) = (q₂ * q₄ * (1 + f)) • T 2 ∧
      star 1 (T 0) = (1 + f) • T 2 ∧
      star 1 (T 1) = -(half * q₂ * f) • T 0 + (1 + f) • T 3 ∧
      star 1 (T 2) = (q₂ * (1 + f)) • T 0 - (2 * (1 + f)) • T 3 ∧
      star 1 (T 3) = q₂ • T 1 - (half * q₂ * f) • T 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [qstar_zero, qstar_one] <;> funext m <;>
    fin_cases m <;> simp [T] <;> ring

end OMA.S_arxiv_2401_00066_c2

open OMA.S_arxiv_2401_00066_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066_c2.main := by
  refine ⟨table, ?_⟩
  obtain ⟨θ, h0, h1⟩ := exists_bat_hom
  let L : BatyrevRing →ₗ[Coeffs] Cohomology :=
    { toFun := fun b => θ b (T 0)
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  have hL : ∀ b, L b = θ b (T 0) := fun b => rfl
  have hval : ∀ c : Cohomology, L (algebraMap Coeffs BatyrevRing (c 0) +
      algebraMap Coeffs BatyrevRing (c 1) * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) +
      algebraMap Coeffs BatyrevRing (c 2) * Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3) +
      algebraMap Coeffs BatyrevRing (c 3) * (Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 1) *
        Ideal.Quotient.mk batyrevIdeal (MvPolynomial.X 3))) =
      ![c 0 - 2 * (1 + f) ^ 2 * q₂ * q₄ * c 3, c 1, -(half * f) * c 1 + (1 + f) * c 2,
        (1 + f) ^ 2 * c 3] := by
    intro c
    have hT : T 0 = ![1, 0, 0, 0] := by funext m; fin_cases m <;> simp [T]
    rw [hL, hT]
    simp only [map_add, map_mul, AlgHom.commutes, h0, h1, LinearMap.add_apply, Module.End.mul_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, qstar_zero, qstar_one]
    funext m
    fin_cases m <;> simp <;> ring
  have hF := F_sq
  have hbij : Function.Bijective L := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro b hb
      obtain ⟨c, rfl⟩ := bat_span b
      rw [hval] at hb
      have e0 := congrFun hb 0
      have e1 := congrFun hb 1
      have e2 := congrFun hb 2
      have e3 := congrFun hb 3
      simp only [Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3
      have c3 : c 3 = 0 := by linear_combination (1 - 4 * q₄) * e3 - c 3 * hF
      have c1 : c 1 = 0 := e1
      have c0 : c 0 = 0 := by rw [c3] at e0; linear_combination e0
      have c2 : c 2 = 0 := by
        rw [c1] at e2
        linear_combination ((1 + f) * (1 - 4 * q₄)) * e2 - c 2 * hF
      rw [c0, c1, c2, c3]
      simp
    · intro v
      refine ⟨_, (hval ![v 0 + 2 * q₂ * q₄ * v 3, v 1,
        (1 + f) * (1 - 4 * q₄) * (v 2 + half * f * v 1), (1 - 4 * q₄) * v 3]).trans ?_⟩
      funext m
      fin_cases m <;> simp
      · linear_combination (-2 * q₂ * q₄ * v 3) * hF
      · linear_combination (v 2 + half * f * v 1) * hF
      · linear_combination (v 3) * hF
  refine ⟨(θ.restrictScalars ℂ).comp batyrevMap, ?_, LinearEquiv.ofBijective L hbij, ?_, ?_⟩
  · intro k
    fin_cases k
    · simpa [batyrevMap] using h0
    · simpa [batyrevMap] using h1
  · change θ 1 (T 0) = T 0
    simp
  · intro ξ b
    change θ (batyrevMap ξ * b) (T 0) = θ (batyrevMap ξ) (θ b (T 0))
    rw [map_mul, Module.End.mul_apply]
