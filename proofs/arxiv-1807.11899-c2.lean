import OMAStatements.S_arxiv_1807_11899_c2

namespace OMA.P_arxiv_1807_11899_c2

open OMA.S_arxiv_1807_11899_c2 PowerSeries

private lemma zmod2_sq (a : ZMod 2) : a ^ 2 = a := by
  fin_cases a <;> rfl

private lemma coeff_sq_char2 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 2) = if n % 2 = 0 then coeff (n / 2) F else 0 := by
  rw [sq, coeff_mul]
  let A : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
  have hmemA : ∀ p : ℕ × ℕ, p ∈ A ↔ p.1 + p.2 = n := fun p => Finset.HasAntidiagonal.mem_antidiagonal
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hmem : (n / 2, n / 2) ∈ A := (hmemA _).2 (by omega)
    change ∑ p ∈ A, coeff p.1 F * coeff p.2 F = coeff (n / 2) F
    rw [← Finset.add_sum_erase _ _ hmem]
    have hdiag : coeff (n / 2) F * coeff (n / 2) F = coeff (n / 2) F := by
      rw [← sq, zmod2_sq]
    rw [hdiag]
    suffices h0 : ∑ x ∈ A.erase (n / 2, n / 2), coeff x.1 F * coeff x.2 F = 0 by
      rw [h0, add_zero]
    let S := A.erase (n / 2, n / 2)
    have hlt : S = S.filter (fun p => p.1 < p.2) ∪ S.filter (fun p => p.2 < p.1) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hp' : p ≠ (n / 2, n / 2) ∧ p.1 + p.2 = n := by
          have ⟨h1, h2⟩ := Finset.mem_erase.1 hp
          exact ⟨h1, (hmemA p).1 h2⟩
        by_cases h1 : p.1 < p.2
        · left; exact ⟨hp, h1⟩
        · right
          refine ⟨hp, ?_⟩
          rcases p with ⟨a, b⟩
          rcases hp' with ⟨hne, hsum⟩
          simp only [Prod.mk.injEq] at hne hsum h1 ⊢
          rcases lt_or_eq_of_le (not_lt.1 h1) with hlt | heq
          · exact hlt
          · exact False.elim (hne (Prod.ext (by omega) (by omega)))
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (S.filter (fun p => p.1 < p.2)) (S.filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hswap : ∑ x ∈ S.filter (fun p => p.2 < p.1), coeff x.1 F * coeff x.2 F =
        ∑ x ∈ S.filter (fun p => p.1 < p.2), coeff x.1 F * coeff x.2 F := by
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, hlt'⟩
        rcases Finset.mem_erase.1 hpS with ⟨hne, hpA⟩
        have hsum := (hmemA p).1 hpA
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, (hmemA _).2 (by omega)⟩, hlt'⟩
        rcases p with ⟨a, b⟩
        intro heq
        simp only [Prod.mk.injEq] at heq hsum hlt'
        omega
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpS, hlt'⟩
        rcases Finset.mem_erase.1 hpS with ⟨hne, hpA⟩
        have hsum := (hmemA p).1 hpA
        refine ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, (hmemA _).2 (by omega)⟩, hlt'⟩, rfl⟩
        rcases p with ⟨a, b⟩
        intro heq
        simp only [Prod.mk.injEq] at heq hsum hlt'
        omega
      · intro p _; exact mul_comm _ _
    change ∑ x ∈ S, coeff x.1 F * coeff x.2 F = 0
    rw [hlt, Finset.sum_union hdisj, hswap]
    exact CharTwo.add_self_eq_zero _
  · simp only [hev, ↓reduceIte]
    have hlt : A = A.filter (fun p => p.1 < p.2) ∪ A.filter (fun p => p.2 < p.1) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hpA
        have hsum := (hmemA p).1 hpA
        by_cases h1 : p.1 < p.2
        · left; exact ⟨hpA, h1⟩
        · right; exact ⟨hpA, by omega⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (A.filter (fun p => p.1 < p.2)) (A.filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; omega
    have hswap : ∑ x ∈ A.filter (fun p => p.2 < p.1), coeff x.1 F * coeff x.2 F =
        ∑ x ∈ A.filter (fun p => p.1 < p.2), coeff x.1 F * coeff x.2 F := by
      refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpA, hlt'⟩
        have hsum := (hmemA p).1 hpA
        exact Finset.mem_filter.2 ⟨(hmemA _).2 (by omega), hlt'⟩
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpA, hlt'⟩
        have hsum := (hmemA p).1 hpA
        exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨(hmemA _).2 (by omega), hlt'⟩, rfl⟩
      · intro p _; exact mul_comm _ _
    change ∑ x ∈ A, coeff x.1 F * coeff x.2 F = 0
    rw [hlt, Finset.sum_union hdisj, hswap]
    exact CharTwo.add_self_eq_zero _

private lemma coeff_pow4_char2 (F : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (F ^ 4) = if n % 4 = 0 then coeff (n / 4) F else 0 := by
  rw [show F ^ 4 = (F ^ 2) ^ 2 by ring, coeff_sq_char2, coeff_sq_char2]
  by_cases h4 : n % 4 = 0
  · have h2 : n % 2 = 0 := by omega
    have h2' : (n / 2) % 2 = 0 := by omega
    simp [h4, h2, h2', show n / 2 / 2 = n / 4 by omega]
  · simp only [h4, ↓reduceIte]
    split_ifs with h2 h2'
    · omega
    · rfl
    · rfl

private lemma coeff_X_mul_eq (F : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff k (X * F) = if k = 0 then 0 else coeff (k - 1) F := by
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k => simp [coeff_succ_X_mul]

private lemma coeff_X2_mul_eq (F : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff k (X ^ 2 * F) = if k < 2 then 0 else coeff (k - 2) F := by
  rw [sq, mul_assoc, coeff_X_mul_eq]
  rcases k with _ | _ | k <;> simp [coeff_X_mul_eq]

private lemma coeff_X3_mul_eq (F : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff k (X ^ 3 * F) = if k < 3 then 0 else coeff (k - 3) F := by
  rw [show (X : PowerSeries (ZMod 2)) ^ 3 * F = X * (X ^ 2 * F) by ring, coeff_X_mul_eq]
  rcases k with _ | _ | _ | k <;> simp [coeff_X2_mul_eq]

private lemma d_even (n : ℕ) : d (2 * n) = 0 := by
  unfold d
  have hodd : ¬ (2 ∣ 2 * n + 1) := by omega
  rw [padicValNat.eq_zero_of_not_dvd hodd]
  simp

private lemma d_odd (n : ℕ) : d (2 * n + 1) = 1 + d n := by
  unfold d
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [hmul, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  push_cast
  rfl

private lemma lemma9 :
    (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2 + (1 + X ^ 2) * D + X = 0 := by
  have hD : ∀ n, coeff n D = d n := fun n => coeff_mk n d
  have hrew : (X : PowerSeries (ZMod 2)) * (1 + X ^ 2) * D ^ 2 + (1 + X ^ 2) * D + X =
      X * D ^ 2 + X ^ 3 * D ^ 2 + D + X ^ 2 * D + X := by ring
  rw [hrew]
  ext n
  rw [map_zero, map_add, map_add, map_add, map_add,
    coeff_X_mul_eq, coeff_X3_mul_eq, coeff_X2_mul_eq, coeff_sq_char2, coeff_sq_char2, coeff_X]
  rcases n with _ | _ | _ | n
  · simp [hD, d_even 0]
  · simp [hD, d_odd 0, d_even 0, CharTwo.add_self_eq_zero]
  · simp [hD, d_even 1, d_even 0]
    exact d_even 0
  · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (n + 3 < 3) by omega,
      show ¬ (n + 3 < 2) by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 3 = n by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 ≠ 1 by omega, add_zero]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 2) % 2 = 0 := by omega
      have h2 : (m + m) % 2 = 0 := by omega
      simp only [h1, h2, ↓reduceIte, show (m + m + 2) / 2 = m + 1 by omega,
        show (m + m) / 2 = m by omega, hD]
      rw [show m + m + 3 = 2 * (m + 1) + 1 by omega, show m + m + 1 = 2 * m + 1 by omega,
        d_odd (m + 1), d_odd m]
      have hchar := CharTwo.add_self_eq_zero (R := ZMod 2)
      calc
        d (m + 1) + d m + (1 + d (m + 1)) + (1 + d m)
          = (d (m + 1) + d (m + 1)) + (d m + d m) + (1 + 1) := by ring
        _ = 0 := by simp [hchar]
    · have h1 : (2 * m + 1 + 2) % 2 ≠ 0 := by omega
      have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte, hD]
      rw [show 2 * m + 1 + 3 = 2 * (m + 2) by omega, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        d_even (m + 2), d_even (m + 1)]
      simp

private def uCoeff : ℕ → ZMod 2
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | n + 3 =>
    (if n % 2 = 0 then uCoeff (n / 2) else 0) +
    (if n % 4 = 0 then uCoeff (n / 4) else 0)
termination_by n => n

private noncomputable def U : PowerSeries (ZMod 2) := PowerSeries.mk uCoeff

private lemma U_eq2 :
    (X : PowerSeries (ZMod 2)) ^ 3 * U ^ 4 + X ^ 3 * U ^ 2 + U + X = 0 := by
  have hU : ∀ n, coeff n U = uCoeff n := fun n => coeff_mk n uCoeff
  ext n
  rw [map_zero, map_add, map_add, map_add, coeff_X3_mul_eq, coeff_X3_mul_eq,
    coeff_pow4_char2, coeff_sq_char2, coeff_X, hU]
  rcases n with _ | _ | _ | n
  · simp [← coeff_zero_eq_constantCoeff, hU, uCoeff]
  · simp [hU, uCoeff, CharTwo.add_self_eq_zero]
  · simp [hU, uCoeff]
  · simp only [show ¬ (n + 3 < 3) by omega, ↓reduceIte, show n + 3 - 3 = n by omega,
      show n + 3 ≠ 1 by omega, add_zero, hU, uCoeff]
    calc
      (if n % 4 = 0 then uCoeff (n / 4) else 0) + (if n % 2 = 0 then uCoeff (n / 2) else 0) +
        ((if n % 2 = 0 then uCoeff (n / 2) else 0) + (if n % 4 = 0 then uCoeff (n / 4) else 0))
        = ((if n % 4 = 0 then uCoeff (n / 4) else 0) + (if n % 4 = 0 then uCoeff (n / 4) else 0)) +
          ((if n % 2 = 0 then uCoeff (n / 2) else 0) + (if n % 2 = 0 then uCoeff (n / 2) else 0)) := by ring
      _ = 0 := by simp [CharTwo.add_self_eq_zero]

private lemma isUnit_of_const_one (F : PowerSeries (ZMod 2)) (hF : constantCoeff F = 1) :
    IsUnit F := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hF]
  exact isUnit_one

private lemma two_eq_zero_ps : (2 : PowerSeries (ZMod 2)) = 0 := by
  ext n
  rw [show (2 : PowerSeries (ZMod 2)) = 1 + 1 by ring, map_add, map_zero]
  exact CharTwo.add_self_eq_zero _

private lemma U_eq1 :
    (X : PowerSeries (ZMod 2)) ^ 2 * U ^ 3 + X * U ^ 2 + (X ^ 2 + 1) * U + X = 0 := by
  have hprod : (1 + X * U) * (X ^ 2 * U ^ 3 + X * U ^ 2 + (X ^ 2 + 1) * U + X) =
      X ^ 3 * U ^ 4 + X ^ 3 * U ^ 2 + U + X := by
    linear_combination (X ^ 2 * U ^ 3 + X * U ^ 2 + X ^ 2 * U) * two_eq_zero_ps
  rw [U_eq2] at hprod
  have hu : IsUnit (1 + X * U) := isUnit_of_const_one _ (by simp)
  exact hu.mul_right_eq_zero.mp hprod

private lemma U_const : constantCoeff U = 0 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [U, uCoeff]

private lemma U_subst : D.subst U = X := by
  have hhas : HasSubst U := HasSubst.of_constantCoeff_zero U_const
  have hsub := congrArg (PowerSeries.subst U) lemma9
  have hzero : (0 : PowerSeries (ZMod 2)).subst U = 0 := by
    simpa using PowerSeries.subst_C (a := U) (0 : ZMod 2)
  have hone : (1 : PowerSeries (ZMod 2)).subst U = 1 := by
    simpa using PowerSeries.subst_C (a := U) (1 : ZMod 2)
  rw [hzero, PowerSeries.subst_add hhas, PowerSeries.subst_add hhas,
    PowerSeries.subst_mul hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_mul hhas,
    PowerSeries.subst_add hhas,
    hone, PowerSeries.subst_pow hhas, PowerSeries.subst_pow hhas,
    PowerSeries.subst_X hhas] at hsub
  set W : PowerSeries (ZMod 2) := D.subst U + X
  have hW : (1 + U ^ 2) * (1 + U * W) * W = 0 := by
    have hEq1 : U * (1 + U ^ 2) * X ^ 2 + (1 + U ^ 2) * X + U = 0 := by
      linear_combination U_eq1
    linear_combination hsub + hEq1 +
      (U * (1 + U ^ 2) * X * D.subst U - U) * two_eq_zero_ps
  have hu1 : IsUnit (1 + U ^ 2) := isUnit_of_const_one _ (by simp [U_const])
  have hu2 : IsUnit (1 + U * W) := isUnit_of_const_one _ (by simp [U_const])
  have hW0 : W = 0 := (hu1.mul hu2).mul_right_eq_zero.mp hW
  have hadd : D.subst U + X = 0 := hW0
  linear_combination hadd - X * two_eq_zero_ps

private lemma U_unique (V : PowerSeries (ZMod 2)) (hV0 : constantCoeff V = 0)
    (hVsub : D.subst V = X) : V = U := by
  have hhas : HasSubst V := HasSubst.of_constantCoeff_zero hV0
  have hsub := congrArg (PowerSeries.subst V) lemma9
  have hzero : (0 : PowerSeries (ZMod 2)).subst V = 0 := by
    simpa using PowerSeries.subst_C (a := V) (0 : ZMod 2)
  have hone : (1 : PowerSeries (ZMod 2)).subst V = 1 := by
    simpa using PowerSeries.subst_C (a := V) (1 : ZMod 2)
  rw [hzero, PowerSeries.subst_add hhas, PowerSeries.subst_add hhas,
    PowerSeries.subst_mul hhas, PowerSeries.subst_mul hhas, PowerSeries.subst_mul hhas,
    PowerSeries.subst_add hhas,
    hone, PowerSeries.subst_pow hhas, PowerSeries.subst_pow hhas,
    PowerSeries.subst_X hhas, hVsub] at hsub
  have hV2 : X ^ 3 * V ^ 4 + X ^ 3 * V ^ 2 + V + X = 0 := by
    have hprod : (1 + X * V) * (V * (1 + V ^ 2) * X ^ 2 + (1 + V ^ 2) * X + V) =
        X ^ 3 * V ^ 4 + X ^ 3 * V ^ 2 + V + X := by
      linear_combination (X ^ 2 * V ^ 3 + X * V ^ 2 + X ^ 2 * V) * two_eq_zero_ps
    rw [hsub, mul_zero] at hprod
    exact hprod.symm
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff n) hV2
    rw [map_zero, map_add, map_add, map_add, coeff_X3_mul_eq, coeff_X3_mul_eq,
      coeff_pow4_char2, coeff_sq_char2, coeff_X] at hc
    rw [show coeff n U = uCoeff n from coeff_mk n uCoeff]
    rcases n with _ | _ | _ | n
    · rw [coeff_zero_eq_constantCoeff, hV0]; simp [uCoeff]
    · simp only [show 1 < 3 by omega, ↓reduceIte, zero_add] at hc
      have : coeff 1 V + 1 = 0 := hc
      have h1 : (coeff 1 V : ZMod 2) = 1 := by
        linear_combination this - (1 : ZMod 2) * (by decide : (2 : ZMod 2) = 0)
      simpa [uCoeff] using h1
    · simp only [show 2 < 3 by omega, ↓reduceIte, show 2 ≠ 1 by omega, zero_add, add_zero] at hc
      simpa [uCoeff] using hc
    · simp only [show ¬ (n + 3 < 3) by omega, ↓reduceIte, show n + 3 - 3 = n by omega,
        show n + 3 ≠ 1 by omega, add_zero] at hc
      have ih2 : coeff (n / 2) V = uCoeff (n / 2) := by
        have := ih (n / 2) (by omega)
        rwa [U, coeff_mk] at this
      have ih4 : coeff (n / 4) V = uCoeff (n / 4) := by
        have := ih (n / 4) (by omega)
        rwa [U, coeff_mk] at this
      rw [ih2, ih4] at hc
      simp only [uCoeff]
      have h2z : (2 : ZMod 2) = 0 := by decide
      linear_combination hc - ((if n % 2 = 0 then uCoeff (n / 2) else 0) +
        (if n % 4 = 0 then uCoeff (n / 4) else 0)) * h2z

private lemma main_proof : type_of% @OMA.S_arxiv_1807_11899_c2.main := by
  refine ⟨lemma9, U, ⟨U_const, U_subst, U_eq1, U_eq2⟩, ?_⟩
  rintro V ⟨hV0, hVsub, -, -⟩
  exact U_unique V hV0 hVsub

end OMA.P_arxiv_1807_11899_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_11899_c2.main :=
  OMA.P_arxiv_1807_11899_c2.main_proof
