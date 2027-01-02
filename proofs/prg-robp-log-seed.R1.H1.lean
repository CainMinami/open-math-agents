import OMAReductions.R_prg_robp_log_seed_R1
import Mathlib

open OMA.S_prg_robp_log_seed

private theorem frac_nonneg {t : ℕ} (P : (Fin t → Bool) → Bool) : 0 ≤ frac P := by
  unfold frac
  positivity

private theorem frac_le_one {t : ℕ} (P : (Fin t → Bool) → Bool) : frac P ≤ 1 := by
  unfold frac
  have hden : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [div_le_one hden]
  have hc : (Finset.univ.filter fun r => P r = true).card ≤ (Finset.univ : Finset (Fin t → Bool)).card :=
    Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin t → Bool)).card = 2 ^ t := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hc
  exact_mod_cast hc

private theorem frac_const {t : ℕ} (b : Bool) :
    frac (fun _ : Fin t → Bool => b) = if b then 1 else 0 := by
  unfold frac
  have hden : (2 : ℝ) ^ t ≠ 0 := by positivity
  cases b
  · simp
  · simp only [↓reduceIte]
    have hc : (Finset.univ.filter fun _ : Fin t → Bool => True).card = 2 ^ t := by
      simp
    rw [hc]
    push_cast
    exact div_self hden

private theorem degenerate_fooling (n w p s : ℕ) (g : (Fin s → Bool) → List Bool)
    (hdeg : n = 0 ∨ w ≤ 1 ∨ p = 0) (B : ROBP n w) :
    |frac (fun r : Fin s → Bool => B.eval (g r)) -
      frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p := by
  rcases hdeg with rfl | hw | rfl
  · have hconst : ∀ x : List Bool, B.eval x = B.accept B.start := fun x => by
      simp [ROBP.eval, List.finRange_zero]
    simp only [hconst, frac_const, sub_self, abs_zero]
    positivity
  · by_cases hw0 : w = 0
    · subst hw0
      exact Fin.elim0 B.start
    · have hw1 : w = 1 := by omega
      subst hw1
      have hconst : ∀ x : List Bool, B.eval x = B.accept B.start := fun x => by
        unfold ROBP.eval
        congr 1
        exact Subsingleton.elim _ _
      simp only [hconst, frac_const, sub_self, abs_zero]
      positivity
  · have h1 := frac_nonneg (fun r : Fin s → Bool => B.eval (g r))
    have h2 := frac_le_one (fun r : Fin s → Bool => B.eval (g r))
    have h3 := frac_nonneg (fun x : Fin n → Bool => B.eval (List.ofFn x))
    have h4 := frac_le_one (fun x : Fin n → Bool => B.eval (List.ofFn x))
    simp only [pow_zero]
    rw [abs_le]
    constructor <;> linarith

private theorem sinh_le_mul_cosh {t : ℝ} (ht : 0 ≤ t) :
    Real.sinh t ≤ t * Real.cosh t := by
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hderiv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x * Real.cosh x)
        (1 * Real.cosh x + x * Real.sinh x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)
    have h2 := h1.sub (Real.hasDerivAt_sinh x)
    exact h2.congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hderiv x).differentiableAt)).continuousOn
    · exact Differentiable.differentiableOn (fun x => (hderiv x).differentiableAt)
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have h0 : g 0 ≤ g t := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

private theorem cosh_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rw [← Real.cosh_eq]
    by_cases ht : 0 ≤ t
    · exact h t ht
    · have hnt : 0 ≤ -t := by linarith
      have := h (-t) hnt
      simpa [Real.cosh_neg] using this
  intro u hu
  let f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hderiv : ∀ x : ℝ, HasDerivAt f
      (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := by
    intro x
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hsq.div_const 2).neg.congr_deriv (by ring)
    have he := hp.exp
    have hm := he.mul (Real.hasDerivAt_cosh x)
    exact hm.congr_deriv (by ring)
  have hanti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hderiv x).differentiableAt)).continuousOn
    · exact Differentiable.differentiableOn (fun x => (hderiv x).differentiableAt)
    · intro x hx
      rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (sinh_le_mul_cosh hx0))
  have hf : f u ≤ f 0 := hanti (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hu hu
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hf
  calc
    Real.cosh u = Real.exp (u ^ 2 / 2) * (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 / 2) := mul_one _

private theorem exp_mul_le_linear {y : ℝ} (hy1 : -1 ≤ y) (hy2 : y ≤ 1) (t : ℝ) :
    Real.exp (t * y) ≤ ((1 + y) / 2) * Real.exp t + ((1 - y) / 2) * Real.exp (-t) := by
  have hc := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1 + y) / 2 by linarith)
    (show 0 ≤ (1 - y) / 2 by linarith)
    (show (1 + y) / 2 + (1 - y) / 2 = 1 by ring)
  simp only [smul_eq_mul] at hc
  rwa [show (1 + y) / 2 * t + (1 - y) / 2 * (-t) = t * y by ring] at hc

private theorem sum_exp_centered_le {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℝ) :
    let μ := frac f
    let Y : (Fin n → Bool) → ℝ := fun u => (if f u = true then 1 else 0) - μ
    ∑ u : Fin n → Bool, Real.exp (t * Y u) ≤ (2 ^ n : ℝ) * Real.exp (t ^ 2 / 2) := by
  intro μ Y
  have hμ0 : 0 ≤ μ := frac_nonneg f
  have hμ1 : μ ≤ 1 := frac_le_one f
  have hsumY : ∑ u : Fin n → Bool, Y u = 0 := by
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h1 : ∑ u : Fin n → Bool, (if f u = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun u => f u = true).card : ℝ) := by
      simp [Finset.sum_boole]
    have h2 : ∑ _u : Fin n → Bool, μ = (2 : ℝ) ^ n * μ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Y, Finset.sum_sub_distrib, h1, h2]
    have hden : (2 : ℝ) ^ n ≠ 0 := by positivity
    simp only [μ, frac]
    field_simp [hden]
    ring
  calc
    ∑ u : Fin n → Bool, Real.exp (t * Y u)
      ≤ ∑ u : Fin n → Bool, (((1 + Y u) / 2) * Real.exp t + ((1 - Y u) / 2) * Real.exp (-t)) := by
        apply Finset.sum_le_sum
        intro u _
        apply exp_mul_le_linear
        · simp only [Y]; split_ifs <;> linarith
        · simp only [Y]; split_ifs <;> linarith
    _ = ∑ _u : Fin n → Bool, ((Real.exp t + Real.exp (-t)) / 2) +
        ((Real.exp t - Real.exp (-t)) / 2) * ∑ u : Fin n → Bool, Y u := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        ring
    _ = (2 ^ n : ℝ) * ((Real.exp t + Real.exp (-t)) / 2) := by
        rw [hsumY, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 ^ n : ℝ) * Real.exp (t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq t) (by positivity)

private theorem card_bad_le {n s : ℕ} (f : (Fin n → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) :
    ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
      ε < |frac (fun r => f (g r)) - frac f|).card : ℝ) ≤
      2 * ((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2)) := by
  let μ := frac f
  let Y : (Fin n → Bool) → ℝ := fun u => (if f u = true then 1 else 0) - μ
  let M : ℝ := (2 : ℝ) ^ s
  have hM_pos : 0 < M := by positivity
  have hmgf : ∀ t : ℝ,
      ∑ g : (Fin s → Bool) → (Fin n → Bool), Real.exp (t * ∑ r : Fin s → Bool, Y (g r)) ≤
        ((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (M * t ^ 2 / 2) := by
    intro t
    have hrewrite :
        ∑ g : (Fin s → Bool) → (Fin n → Bool), Real.exp (t * ∑ r : Fin s → Bool, Y (g r)) =
        ∏ _r : Fin s → Bool, ∑ u : Fin n → Bool, Real.exp (t * Y u) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hrewrite]
    calc
      ∏ _r : Fin s → Bool, ∑ u : Fin n → Bool, Real.exp (t * Y u)
        ≤ ∏ _r : Fin s → Bool, ((2 : ℝ) ^ n * Real.exp (t ^ 2 / 2)) := by
          apply Finset.prod_le_prod
          · intro _ _
            exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
          · intro _ _
            exact sum_exp_centered_le f t
      _ = ((2 : ℝ) ^ n * Real.exp (t ^ 2 / 2)) ^ (2 ^ s) := by
          rw [Finset.prod_const, Finset.card_univ]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ = ((2 : ℝ) ^ n) ^ (2 ^ s) * (Real.exp (t ^ 2 / 2)) ^ (2 ^ s) := mul_pow _ _ _
      _ = ((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (M * t ^ 2 / 2) := by
          congr 1
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [M, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have hsum_eq : ∀ g : (Fin s → Bool) → (Fin n → Bool),
      ∑ r : Fin s → Bool, Y (g r) = M * (frac (fun r => f (g r)) - μ) := by
    intro g
    have hcard : (Fintype.card (Fin s → Bool) : ℝ) = M := by
      simp only [M, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_ofNat]
    have h1 : ∑ r : Fin s → Bool, (if f (g r) = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun r => f (g r) = true).card : ℝ) := by
      simp [Finset.sum_boole]
    have h2 : ∑ _r : Fin s → Bool, μ = M * μ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp only [Y, Finset.sum_sub_distrib, h1, h2]
    have hM_ne : M ≠ 0 := hM_pos.ne'
    simp only [frac]
    change _ - (2 : ℝ) ^ s * μ = (2 : ℝ) ^ s * (_ / (2 : ℝ) ^ s - μ)
    field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
        ε < sgn * (frac (fun r => f (g r)) - μ)).card : ℝ) ≤
        ((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (-(M * ε ^ 2 / 2)) := by
    intro sgn hsgn
    let t := sgn * ε
    have ht_sq : t ^ 2 = ε ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    have hmarkov :
        ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
          ε < sgn * (frac (fun r => f (g r)) - μ)).card : ℝ) * Real.exp (M * ε ^ 2) ≤
        ∑ g : (Fin s → Bool) → (Fin n → Bool), Real.exp (t * ∑ r : Fin s → Bool, Y (g r)) := by
      calc
        ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
          ε < sgn * (frac (fun r => f (g r)) - μ)).card : ℝ) * Real.exp (M * ε ^ 2)
          = ∑ _g ∈ Finset.univ.filter (fun g : (Fin s → Bool) → (Fin n → Bool) =>
              ε < sgn * (frac (fun r => f (g r)) - μ)), Real.exp (M * ε ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ g ∈ Finset.univ.filter (fun g : (Fin s → Bool) → (Fin n → Bool) =>
              ε < sgn * (frac (fun r => f (g r)) - μ)), Real.exp (t * ∑ r : Fin s → Bool, Y (g r)) := by
            apply Finset.sum_le_sum
            intro g hg
            have hgt : ε < sgn * (frac (fun r => f (g r)) - μ) := (Finset.mem_filter.mp hg).2
            rw [hsum_eq g]
            apply Real.exp_le_exp.mpr
            have hprod : t * (M * (frac (fun r => f (g r)) - μ)) =
                (M * ε) * (sgn * (frac (fun r => f (g r)) - μ)) := by
              simp only [t]; ring
            rw [hprod]
            have : M * ε ^ 2 = (M * ε) * ε := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hgt.le (by positivity)
        _ ≤ ∑ g : (Fin s → Bool) → (Fin n → Bool), Real.exp (t * ∑ r : Fin s → Bool, Y (g r)) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro g
            exact (Real.exp_pos _).le
    have hcomb := hmarkov.trans (hmgf t)
    rw [ht_sq] at hcomb
    have hepos : 0 < Real.exp (M * ε ^ 2) := Real.exp_pos _
    calc
      ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
        ε < sgn * (frac (fun r => f (g r)) - μ)).card : ℝ)
        = (((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
            ε < sgn * (frac (fun r => f (g r)) - μ)).card : ℝ) * Real.exp (M * ε ^ 2)) *
            Real.exp (-(M * ε ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (M * ε ^ 2 / 2)) * Real.exp (-(M * ε ^ 2)) :=
          mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
      _ = ((2 : ℝ) ^ n) ^ (2 ^ s) * Real.exp (-(M * ε ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  let badP := Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
    ε < (1 : ℝ) * (frac (fun r => f (g r)) - μ)
  let badN := Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
    ε < (-1 : ℝ) * (frac (fun r => f (g r)) - μ)
  have hsub : (Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
      ε < |frac (fun r => f (g r)) - μ|) ⊆ badP ∪ badN := by
    intro g hg
    have habs : ε < |frac (fun r => f (g r)) - μ| := (Finset.mem_filter.mp hg).2
    rw [Finset.mem_union]
    rcases lt_abs.mp habs with hp | hn
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hcard_le : ((Finset.univ.filter fun g : (Fin s → Bool) → (Fin n → Bool) =>
      ε < |frac (fun r => f (g r)) - μ|).card : ℝ) ≤ (badP.card : ℝ) + (badN.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le badP badN)
  have hP := hone_side 1 (Or.inl rfl)
  have hN := hone_side (-1) (Or.inr rfl)
  linarith

private def robpEquiv (n w : ℕ) :
    ROBP n w ≃ Fin w × (Fin n → Fin w → Bool → Fin w) × (Fin w → Bool) where
  toFun B := (B.start, B.trans, B.accept)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv B := by cases B; rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

private noncomputable instance instFintypeROBP (n w : ℕ) : Fintype (ROBP n w) :=
  Fintype.ofEquiv _ (robpEquiv n w).symm

private theorem card_robp (n w : ℕ) :
    Fintype.card (ROBP n w) = w * (w ^ (2 * w * n) * 2 ^ w) := by
  rw [Fintype.card_congr (robpEquiv n w)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h1 : ((w ^ 2) ^ w) ^ n = w ^ (2 * w * n) := by
    rw [← pow_mul, ← pow_mul, mul_assoc]
  rw [h1]

private theorem exists_prg_nonexplicit :
    ∃ c : ℕ, ∀ (n w p : ℕ),
      let s := c * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
      ∃ g : (Fin s → Bool) → (Fin n → Bool),
        ∀ B : ROBP n w,
          |frac (fun r : Fin s → Bool => B.eval (List.ofFn (g r))) -
            frac (fun x : Fin n → Bool => B.eval (List.ofFn x))| ≤ (2 : ℝ)⁻¹ ^ p := by
  refine ⟨6, fun n w p => ?_⟩
  let s := 6 * (Nat.clog 2 (n + 1) + Nat.clog 2 (w + 1) + p + 1)
  change ∃ g : (Fin s → Bool) → (Fin n → Bool), _
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨fun _ _ => false, fun B => Fin.elim0 B.start⟩
  let ε : ℝ := (2 : ℝ)⁻¹ ^ p
  have hε : 0 < ε := by positivity
  let bad : ROBP n w → Finset ((Fin s → Bool) → (Fin n → Bool)) := fun B =>
    Finset.univ.filter fun g =>
      ε < |frac (fun r : Fin s → Bool => B.eval (List.ofFn (g r))) -
        frac (fun x : Fin n → Bool => B.eval (List.ofFn x))|
  let total : ℝ := ((2 : ℝ) ^ n) ^ (2 ^ s)
  have htotal_pos : 0 < total := by positivity
  have hsum_bad : ((Finset.univ.biUnion bad).card : ℝ) ≤
      (Fintype.card (ROBP n w) : ℝ) * (2 * total * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2))) := by
    calc
      ((Finset.univ.biUnion bad).card : ℝ)
        ≤ ∑ B : ROBP n w, ((bad B).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _B : ROBP n w, (2 * total * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2))) := by
          apply Finset.sum_le_sum
          intro B _
          exact card_bad_le (fun x : Fin n → Bool => B.eval (List.ofFn x)) hε
      _ = (Fintype.card (ROBP n w) : ℝ) * (2 * total * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlogn : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
  have hlogw : w + 1 ≤ 2 ^ Nat.clog 2 (w + 1) := Nat.le_pow_clog (by decide) (w + 1)
  have hrobp_lt : 2 * Fintype.card (ROBP n w) < 2 ^ (2 ^ (s - 2 * p - 1)) := by
    rw [card_robp]
    set ln := Nat.clog 2 (n + 1)
    set lw := Nat.clog 2 (w + 1)
    have hs_ge : s - 2 * p - 1 ≥ 2 * ln + 2 * lw + 4 := by
      simp only [s]; omega
    have hw_le : w ≤ 2 ^ lw := by omega
    have hpow_bound : 2 * (w * (w ^ (2 * w * n) * 2 ^ w)) ≤
        2 ^ (1 + lw + lw * (2 * w * n) + w) := by
      calc
        2 * (w * (w ^ (2 * w * n) * 2 ^ w))
          ≤ 2 ^ 1 * (2 ^ lw * ((2 ^ lw) ^ (2 * w * n) * 2 ^ w)) := by
            have := Nat.pow_le_pow_left hw_le (2 * w * n)
            gcongr
            norm_num
        _ = 2 ^ (1 + lw + lw * (2 * w * n) + w) := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    have hlin_lt : 1 + lw + lw * (2 * w * n) + w < 2 ^ (2 * ln + 2 * lw + 4) := by
      have hn_le : n ≤ 2 ^ ln := by omega
      have h1 : lw ≤ 2 ^ lw := (Nat.lt_two_pow_self (n := lw)).le
      have h2 : 2 ^ (2 * ln + 2 * lw + 4) = 16 * (2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw)) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        ring_nf
      rw [h2]
      have hA : 2 ^ ln ≥ 1 := Nat.one_le_two_pow
      have hB : 2 ^ lw ≥ 1 := Nat.one_le_two_pow
      have hterm : lw * (2 * w * n) ≤ 2 * (2 ^ lw * 2 ^ lw * 2 ^ ln) := by
        calc
          lw * (2 * w * n) ≤ 2 ^ lw * (2 * 2 ^ lw * 2 ^ ln) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw_le) hn_le)
          _ = 2 * (2 ^ lw * 2 ^ lw * 2 ^ ln) := by ring
      have hmono1 : 2 ^ lw * 2 ^ lw * 2 ^ ln ≤ 2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw) := by
        calc
          2 ^ lw * 2 ^ lw * 2 ^ ln = 2 ^ ln * 1 * (2 ^ lw * 2 ^ lw) := by ring
          _ ≤ 2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
      have hmono2 : 2 ^ lw ≤ 2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw) := by
        have : 1 ≤ 2 ^ ln * 2 ^ ln * 2 ^ lw := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc
          2 ^ lw = 1 * 2 ^ lw := by ring
          _ ≤ (2 ^ ln * 2 ^ ln * 2 ^ lw) * 2 ^ lw := Nat.mul_le_mul_right _ this
          _ = 2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw) := by ring
      have h1_le : 1 ≤ 2 ^ ln * 2 ^ ln * (2 ^ lw * 2 ^ lw) :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact lt_of_le_of_lt hpow_bound
      (Nat.pow_lt_pow_right (by decide)
        (lt_of_lt_of_le hlin_lt (Nat.pow_le_pow_right (by decide) hs_ge)))
  have h2_le_exp : (2 : ℝ) ^ (2 ^ (s - 2 * p - 1)) ≤ Real.exp ((2 : ℝ) ^ s * ε ^ 2 / 2) := by
    have hpow_eq : (2 : ℝ) ^ s * ε ^ 2 / 2 = ((2 ^ (s - 2 * p - 1) : ℕ) : ℝ) := by
      have hs_eq : s = (s - 2 * p - 1) + 2 * p + 1 := by simp only [s]; omega
      simp only [ε, inv_pow, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 2 * p - 1) * (2 : ℝ) ^ (p * 2) * 2 := by
        conv_lhs => rw [hs_eq]
        rw [pow_add, pow_add, pow_one, mul_comm 2 p]
      rw [this]
      field_simp
    rw [hpow_eq]
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      (2 : ℝ) ^ (2 ^ (s - 2 * p - 1)) ≤ (Real.exp 1) ^ (2 ^ (s - 2 * p - 1)) :=
        pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp ((2 ^ (s - 2 * p - 1) : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 _).symm
      _ = Real.exp ((2 ^ (s - 2 * p - 1) : ℕ) : ℝ) := by rw [mul_one]
  have hlt_real : (2 * Fintype.card (ROBP n w) : ℝ) < Real.exp ((2 : ℝ) ^ s * ε ^ 2 / 2) :=
    lt_of_lt_of_le (by exact_mod_cast hrobp_lt) h2_le_exp
  have hcard_lt : (Finset.univ.biUnion bad).card <
      (Finset.univ : Finset ((Fin s → Bool) → (Fin n → Bool))).card := by
    have huniv : ((Finset.univ : Finset ((Fin s → Bool) → (Fin n → Bool))).card : ℝ) = total := by
      simp only [total, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
    have hstrict : ((Finset.univ.biUnion bad).card : ℝ) < total := by
      calc
        ((Finset.univ.biUnion bad).card : ℝ)
          ≤ (2 * Fintype.card (ROBP n w) : ℝ) * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2)) * total := by
            linarith [hsum_bad]
        _ < Real.exp ((2 : ℝ) ^ s * ε ^ 2 / 2) * Real.exp (-((2 : ℝ) ^ s * ε ^ 2 / 2)) * total := by
            apply mul_lt_mul_of_pos_right _ htotal_pos
            exact mul_lt_mul_of_pos_right hlt_real (Real.exp_pos _)
        _ = total := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← huniv] at hstrict
    exact_mod_cast hstrict
  obtain ⟨g, _, hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨g, fun B => ?_⟩
  by_contra hgt
  push Not at hgt
  apply hg
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩

theorem OMA.solution : OMA.R_prg_robp_log_seed_R1.H1 :=
  ⟨exists_prg_nonexplicit, degenerate_fooling⟩
