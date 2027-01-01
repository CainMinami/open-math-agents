import OMAStatements.S_mo_345774_c2
import Mathlib

/-!
# Proof for mo-345774-c2: aggregate domination holds exactly for finite cotype

The plan (domination through independent draws from the average law, thinning by random classes with
cotype and the Kahane inequality, symmetrization, densities for infinite families) follows the
comment of ckpxgfnksd-max of 2026-12-09 on issue 235305, with a fixed number of draws in place of
Poisson counts. Necessity is proved without the Maurey–Pisier theorem.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Nat

namespace OMA.P_mo_345774_c2

open OMA.S_mo_345774_c2

universe u

/-! ### Fixed vectors: contraction, Kahane inequality, use of cotype -/

section partA

theorem sign_beq (a b : Bool) : sign (a == b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

theorem sign_sq (a : Bool) : sign a * sign a = 1 := by cases a <;> simp [sign]

theorem sign_true : sign true = 1 := rfl
theorem sign_false : sign false = -1 := rfl

section mean
variable {n : ℕ} {f g : (Fin n → Bool) → ℝ}

theorem signMean_mono (h : ∀ ε, f ε ≤ g ε) : signMean f ≤ signMean g := by
  unfold signMean
  gcongr with ε
  exact h ε

theorem signMean_nonneg (h : ∀ ε, 0 ≤ f ε) : 0 ≤ signMean f := by
  unfold signMean
  have := Finset.sum_nonneg (fun ε (_ : ε ∈ Finset.univ) => h ε)
  positivity

theorem signMean_add : signMean (fun ε => f ε + g ε) = signMean f + signMean g := by
  simp [signMean, Finset.sum_add_distrib, add_div]

theorem signMean_mul (c : ℝ) : signMean (fun ε => c * f ε) = c * signMean f := by
  simp [signMean, ← Finset.mul_sum, mul_div_assoc]

theorem signMean_const (c : ℝ) : signMean (fun _ : Fin n → Bool => c) = c := by
  simp [signMean]

theorem signMean_sum {κ : Type*} (s : Finset κ) (F : κ → (Fin n → Bool) → ℝ) :
    signMean (fun ε => ∑ k ∈ s, F k ε) = ∑ k ∈ s, signMean (F k) := by
  simp only [signMean]
  rw [Finset.sum_comm, Finset.sum_div]

theorem signMean_flip (τ : Fin n → Bool) (f : (Fin n → Bool) → ℝ) :
    signMean (fun ε => f (fun i => ε i == τ i)) = signMean f := by
  unfold signMean
  congr 1
  have h : Function.Involutive (fun (ε : Fin n → Bool) i => ε i == τ i) := by
    intro ε; funext i; cases h1 : ε i <;> cases h2 : τ i <;> simp [h1, h2]
  exact Equiv.sum_comp h.toPerm f

theorem signMean_succ (f : (Fin (n + 1) → Bool) → ℝ) :
    signMean f = (signMean (fun ε : Fin n → Bool => f (Fin.cons true ε)) +
      signMean (fun ε : Fin n → Bool => f (Fin.cons false ε))) / 2 := by
  unfold signMean
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk]
  rw [pow_succ]
  field_simp

end mean

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem two_mean {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ p ≤ (a ^ p + b ^ p) / 2 := by
  have := (convexOn_rpow hp).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  calc ((a + b) / 2) ^ p = (1 / 2 * a + 1 / 2 * b) ^ p := by ring_nf
    _ ≤ _ := this
    _ = _ := by ring

theorem norm_cvx {p : ℝ} (hp : 1 ≤ p) (u v : X) :
    ‖u‖ ^ p ≤ (‖u + v‖ ^ p + ‖u - v‖ ^ p) / 2 := by
  refine le_trans ?_ (two_mean hp (norm_nonneg _) (norm_nonneg _))
  gcongr
  have h : (2 : ℝ) • u = (u + v) + (u - v) := by rw [two_smul]; abel
  have := norm_add_le (u + v) (u - v)
  rw [← h, norm_smul] at this
  simp at this
  linarith

/-- The mean of `‖∑ ε i x i‖ ^ p`. -/
noncomputable def Phi (p : ℝ) {n : ℕ} (x : Fin n → X) : ℝ :=
  signMean fun ε : Fin n → Bool => ‖∑ i, sign (ε i) • x i‖ ^ p

theorem Phi_nonneg (p : ℝ) {n : ℕ} (x : Fin n → X) : 0 ≤ Phi p x :=
  signMean_nonneg fun _ => by positivity

theorem Phi_indicator {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → X) (c : Fin n → Prop)
    [DecidablePred c] : Phi p (fun i => if c i then x i else 0) ≤ Phi p x := by
  let τ : Fin n → Bool := fun i => decide (c i)
  have h2 : Phi p x = signMean fun ε : Fin n → Bool =>
      ‖∑ i, sign (ε i == τ i) • x i‖ ^ p :=
    (signMean_flip τ (fun ε => ‖∑ i, sign (ε i) • x i‖ ^ p)).symm
  have key : ∀ ε : Fin n → Bool, ‖∑ i, sign (ε i) • (if c i then x i else 0)‖ ^ p ≤
      1 / 2 * (‖∑ i, sign (ε i) • x i‖ ^ p + ‖∑ i, sign (ε i == τ i) • x i‖ ^ p) := by
    intro ε
    have := norm_cvx hp (∑ i, sign (ε i) • (if c i then x i else 0))
      (∑ i, sign (ε i) • (if c i then 0 else x i))
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at this
    refine this.trans (le_of_eq ?_)
    rw [div_eq_inv_mul, one_div]
    congr 4 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · by_cases h : c i <;> simp [h]
    · by_cases h : c i <;> cases ε i <;> simp [h, τ, sign]
  calc _ ≤ _ := signMean_mono key
    _ = 1 / 2 * (Phi p x + Phi p x) := by rw [signMean_mul, signMean_add, ← h2]; rfl
    _ = _ := by ring

theorem Phi_smul {p : ℝ} {n : ℕ} (x : Fin n → X) {c : ℝ} (hc : 0 ≤ c) :
    Phi p (fun i => c • x i) = c ^ p * Phi p x := by
  unfold Phi
  rw [← signMean_mul]
  congr 1; funext ε
  rw [← Real.mul_rpow hc (norm_nonneg _)]
  congr 1
  rw [← Real.norm_of_nonneg hc, ← norm_smul, Finset.smul_sum, Real.norm_of_nonneg hc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem norm_le_Phi {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (x : Fin n → X) (i : Fin n) :
    ‖x i‖ ^ p ≤ Phi p x := by
  refine le_trans (le_of_eq ?_) (Phi_indicator hp x (fun j => j = i))
  unfold Phi
  rw [show (fun ε : Fin n → Bool => ‖∑ j, sign (ε j) • (if j = i then x j else 0)‖ ^ p) =
    fun _ => ‖x i‖ ^ p from ?_, signMean_const]
  funext ε
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases ε i <;> simp [sign]

theorem signMean_pow_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ ε, 0 ≤ f ε) :
    signMean (fun ε => f ε ^ p) ≤ (signMean fun ε => f ε ^ q) ^ (p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin n → Bool))
    (fun _ => 1 / 2 ^ n) (fun ε => f ε ^ p) (fun _ _ => by positivity) (by simp)
    (fun ε _ => by have := hf ε; positivity) ((one_le_div hp).2 hpq)
  have e1 : signMean (fun ε => f ε ^ p) = ∑ ε : Fin n → Bool, 1 / 2 ^ n * f ε ^ p := by
    simp [signMean, ← Finset.mul_sum, div_eq_inv_mul]
  have e2 : signMean (fun ε => f ε ^ q) = ∑ ε : Fin n → Bool, 1 / 2 ^ n * (f ε ^ p) ^ (q / p) := by
    simp only [← Real.rpow_mul (hf _), mul_div_cancel₀ _ hp.ne']
    simp [signMean, ← Finset.mul_sum, div_eq_inv_mul]
  rw [← e1, ← e2] at h1
  have h0 : 0 ≤ signMean (fun ε => f ε ^ p) :=
    signMean_nonneg fun ε => by have := hf ε; positivity
  calc _ = (signMean (fun ε => f ε ^ p) ^ (q / p)) ^ (p / q) := by
        rw [← Real.rpow_mul h0, div_mul_div_cancel₀ hp.ne', div_self hq.ne', Real.rpow_one]
    _ ≤ _ := by gcongr

/-- First passage estimate behind the Kahane inequality. -/
theorem passage {q : ℝ} (hq : 1 ≤ q) {t : ℝ} : ∀ (n : ℕ) (x : Fin n → X) (y : X), ‖y‖ ≤ t →
    signMean (fun ε : Fin n → Bool => (max (‖y + ∑ i, sign (ε i) • x i‖ - t) 0) ^ q) ≤
      2 * Phi q x *
        signMean (fun ε : Fin n → Bool => if t < ‖y + ∑ i, sign (ε i) • x i‖ then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro x y hy
    have h1 : max (‖y‖ - t) 0 = 0 := max_eq_right (by linarith)
    simp [signMean, h1, not_lt.2 hy, Real.zero_rpow (by linarith : q ≠ 0)]
  | succ n ih =>
    intro x y hy
    set T : Fin n → X := fun i => x i.succ with hT
    have hsum : ∀ (b : Bool) (ε : Fin n → Bool),
        ∑ i, sign ((Fin.cons b ε : Fin (n + 1) → Bool) i) • x i =
          sign b • x 0 + ∑ i, sign (ε i) • T i := by
      intro b ε; rw [Fin.sum_univ_succ]; simp [hT]
    have hb0 : ∀ b : Bool, signMean (fun ε : Fin n → Bool =>
        ‖sign b • x 0 + ∑ i, sign (ε i) • T i‖ ^ q) = Phi q x := by
      have hsym : signMean (fun ε : Fin n → Bool =>
          ‖sign false • x 0 + ∑ i, sign (ε i) • T i‖ ^ q) = signMean (fun ε : Fin n → Bool =>
          ‖sign true • x 0 + ∑ i, sign (ε i) • T i‖ ^ q) := by
        rw [← signMean_flip (fun _ => false)]
        congr 1; funext ε
        rw [← norm_neg]
        congr 2
        simp only [sign_beq, sign_false, sign_true, mul_neg, mul_one, neg_smul,
          Finset.sum_neg_distrib, one_smul]
        abel
      have h3 : Phi q x = (signMean (fun ε : Fin n → Bool =>
          ‖sign true • x 0 + ∑ i, sign (ε i) • T i‖ ^ q) + signMean (fun ε : Fin n → Bool =>
          ‖sign false • x 0 + ∑ i, sign (ε i) • T i‖ ^ q)) / 2 := by
        unfold Phi; rw [signMean_succ]; simp only [hsum]
      intro b
      cases b <;> rw [h3, hsym] <;> ring
    have hTx : Phi q T ≤ Phi q x := by
      have : Phi q T ≤ signMean (fun ε : Fin n → Bool => 1 / 2 *
          (‖sign true • x 0 + ∑ i, sign (ε i) • T i‖ ^ q +
            ‖sign false • x 0 + ∑ i, sign (ε i) • T i‖ ^ q)) := by
        refine signMean_mono fun ε => ?_
        have h := norm_cvx hq (∑ i, sign (ε i) • T i) (x 0)
        refine h.trans (le_of_eq ?_)
        simp only [sign_true, sign_false, one_smul, neg_smul]
        rw [add_comm (x 0), neg_add_eq_sub]; ring
      rw [signMean_mul, signMean_add, hb0, hb0] at this
      linarith
    have hP := Phi_nonneg q x
    have hbr : ∀ b : Bool, signMean (fun ε : Fin n → Bool =>
        (max (‖y + (sign b • x 0 + ∑ i, sign (ε i) • T i)‖ - t) 0) ^ q) ≤ 2 * Phi q x *
        signMean (fun ε : Fin n → Bool =>
          if t < ‖y + (sign b • x 0 + ∑ i, sign (ε i) • T i)‖ then 1 else 0) := by
      intro b
      simp only [← add_assoc]
      by_cases hy' : ‖y + sign b • x 0‖ ≤ t
      · refine (ih T _ hy').trans ?_
        gcongr
        exact signMean_nonneg fun ε => by split_ifs <;> norm_num
      · push Not at hy'
        set y' := y + sign b • x 0 with hy'def
        have h1 : signMean (fun ε : Fin n → Bool =>
            (max (‖y' + ∑ i, sign (ε i) • T i‖ - t) 0) ^ q) ≤ Phi q x := by
          rw [← hb0 b]
          refine signMean_mono fun ε => ?_
          gcongr
          refine max_le ?_ (norm_nonneg _)
          have := norm_add_le y (sign b • x 0 + ∑ i, sign (ε i) • T i)
          rw [← add_assoc, ← hy'def] at this
          linarith
        have h2 : (1 : ℝ) / 2 ≤ signMean (fun ε : Fin n → Bool =>
            if t < ‖y' + ∑ i, sign (ε i) • T i‖ then 1 else 0) := by
          have h3 : (1 : ℝ) ≤ signMean (fun ε : Fin n → Bool =>
              (if t < ‖y' + ∑ i, sign (ε i) • T i‖ then (1 : ℝ) else 0) +
              (if t < ‖y' + ∑ i, sign (ε i == false) • T i‖ then 1 else 0)) := by
            refine (signMean_const (n := n) 1).ge.trans (signMean_mono fun ε => ?_)
            have h4 : ∑ i, sign (ε i == false) • T i = - ∑ i, sign (ε i) • T i := by
              simp only [sign_beq, sign_false, mul_neg, mul_one, neg_smul,
                Finset.sum_neg_distrib]
            rw [h4]
            by_contra hcon
            have h5 : ¬ t < ‖y' + ∑ i, sign (ε i) • T i‖ ∧
                ¬ t < ‖y' + -∑ i, sign (ε i) • T i‖ := by
              constructor <;> intro h <;> apply hcon <;> simp only [h, if_true] <;>
                split_ifs <;> norm_num
            have h6 := norm_cvx le_rfl y' (∑ i, sign (ε i) • T i)
            simp only [Real.rpow_one, sub_eq_add_neg] at h6
            linarith [h5.1, h5.2]
          rw [signMean_add, signMean_flip (fun _ => false)
            (fun ε => if t < ‖y' + ∑ i, sign (ε i) • T i‖ then (1 : ℝ) else 0)] at h3
          linarith
        calc _ ≤ Phi q x := h1
          _ = 2 * Phi q x * (1 / 2) := by ring
          _ ≤ _ := by gcongr
    rw [signMean_succ, signMean_succ]
    simp only [hsum]
    have := hbr true
    have := hbr false
    linarith

/-- Kahane inequality with an explicit constant. -/
theorem kahane {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (n : ℕ) (x : Fin n → X), Phi q x ≤ K * Phi p x ^ (q / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨2 * 2 ^ q * (4 * 2 ^ q) ^ (q / p), by positivity, fun n x => ?_⟩
  have hPp := Phi_nonneg p x
  have hPq := Phi_nonneg q x
  set D : ℝ := 4 * 2 ^ q with hD
  have hDpos : 0 < D := by positivity
  set t : ℝ := (D * Phi p x) ^ (1 / p) with ht
  have ht0 : 0 ≤ t := by positivity
  have htp : t ^ p = D * Phi p x := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have htq : t ^ q = D ^ (q / p) * Phi p x ^ (q / p) := by
    rw [ht, ← Real.rpow_mul (by positivity), one_div_mul_eq_div, Real.mul_rpow hDpos.le hPp]
  -- Markov
  set Q : ℝ := signMean (fun ε : Fin n → Bool =>
    if t < ‖(0 : X) + ∑ i, sign (ε i) • x i‖ then 1 else 0) with hQ
  have hQ0 : 0 ≤ Q := signMean_nonneg fun ε => by split_ifs <;> norm_num
  have hmarkov : D * Q ≤ 1 := by
    rcases hPp.eq_or_lt with h0 | h0
    · -- all sums vanish
      have : Q = 0 := by
        have hall : ∀ ε : Fin n → Bool, ‖∑ i, sign (ε i) • x i‖ ^ p = 0 := by
          have h1 : ∑ ε : Fin n → Bool, ‖∑ i, sign (ε i) • x i‖ ^ p = 0 := by
            have := h0.symm
            unfold Phi signMean at this
            rcases div_eq_zero_iff.1 this with h | h
            · exact h
            · exact absurd h (by positivity)
          intro ε
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).1 h1 ε
            (Finset.mem_univ _)
        refine Eq.trans ?_ (signMean_const (n := n) 0)
        rw [hQ]
        congr 1; funext ε
        have h2 := (Real.rpow_eq_zero (norm_nonneg _) hp0.ne').1 (hall ε)
        rw [if_neg]
        rw [zero_add, h2]; exact not_lt.2 ht0
      rw [this]; simp
    · have h1 : D * Phi p x * Q ≤ Phi p x := by
        rw [← htp, hQ, ← signMean_mul]
        refine signMean_mono fun ε => ?_
        split_ifs with h
        · rw [zero_add] at h
          rw [mul_one]; gcongr
        · rw [mul_zero]; positivity
      have : Phi p x * (D * Q) ≤ Phi p x * 1 := by linarith
      exact le_of_mul_le_mul_left this h0
  have hpas := passage hq n x (0 : X) (t := t) (by simpa using ht0)
  rw [← hQ] at hpas
  have hsplit : Phi q x ≤ 2 ^ q * t ^ q + 2 ^ q * (2 * Phi q x * Q) := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpas (by positivity)))
    rw [← signMean_mul]
    nth_rewrite 1 [← signMean_const (n := n) (2 ^ q * t ^ q)]
    rw [← signMean_add]
    refine signMean_mono fun ε => ?_
    rw [zero_add, ← Real.mul_rpow (by norm_num) ht0,
      ← Real.mul_rpow (by norm_num) (le_max_right _ _)]
    set s := ‖∑ i, sign (ε i) • x i‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    rcases le_total s (2 * t) with h | h
    · have : s ^ q ≤ (2 * t) ^ q := by gcongr
      have : 0 ≤ (2 * max (s - t) 0) ^ q := by positivity
      linarith
    · have : s ^ q ≤ (2 * max (s - t) 0) ^ q := by
        gcongr
        have := le_max_left (s - t) 0
        linarith
      have : 0 ≤ (2 * t) ^ q := by positivity
      linarith
  have h4 : 2 ^ q * (2 * Phi q x * Q) ≤ Phi q x / 2 := by
    calc _ = Phi q x / 2 * (D * Q) := by rw [hD]; ring
      _ ≤ Phi q x / 2 * 1 := by gcongr
      _ = _ := by ring
  rw [mul_assoc, ← htq]
  linarith

/-- The form in which finite cotype is used. -/
theorem cotype_use (h : FiniteCotype X) {p : ℝ} (hp : 1 ≤ p) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (y : Fin m → X),
      ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y := by
  obtain ⟨q₀, hq₀, C, hC⟩ := h
  have hq₀0 : 0 < q₀ := by linarith
  have hp0 : 0 < p := by linarith
  set q := max q₀ p with hqdef
  have hqp : p ≤ q := le_max_right _ _
  have hqq : q₀ ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  obtain ⟨K, hK0, hK⟩ := kahane (X := X) hp (by linarith : 1 ≤ q)
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- cotype `q`
  have hq : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ q ≤ C' ^ q * Phi q y := by
    intro m y
    have h1 : (∑ i, ‖y i‖ ^ q₀) ^ (1 / q₀) ≤ C' * Phi q y ^ (1 / q) := by
      refine (hC m y).trans ?_
      have h0 : 0 ≤ Phi q₀ y ^ (1 / q₀) := by have := Phi_nonneg q₀ y; positivity
      have h2 : Phi q₀ y ^ (1 / q₀) ≤ Phi q y ^ (1 / q) := by
        have h3 := signMean_pow_le hq₀0 hqq (fun ε : Fin m → Bool => ‖∑ i, sign (ε i) • y i‖)
          (fun _ => norm_nonneg _)
        calc Phi q₀ y ^ (1 / q₀) ≤ (Phi q y ^ (q₀ / q)) ^ (1 / q₀) := by
              have := Phi_nonneg q₀ y
              gcongr; exact h3
          _ = _ := by
              rw [← Real.rpow_mul (Phi_nonneg _ _)]; congr 1; field_simp
      calc C * Phi q₀ y ^ (1 / q₀) ≤ C' * Phi q₀ y ^ (1 / q₀) := by
            gcongr; exact le_max_left _ _
        _ ≤ _ := by gcongr
    set L := (∑ i, ‖y i‖ ^ q₀) ^ (1 / q₀) with hL
    have hS0 : 0 ≤ ∑ i, ‖y i‖ ^ q₀ := Finset.sum_nonneg fun _ _ => by positivity
    have hL0 : 0 ≤ L := by positivity
    have hLq : L ^ q₀ = ∑ i, ‖y i‖ ^ q₀ := by
      rw [hL, ← Real.rpow_mul hS0, one_div_mul_cancel hq₀0.ne', Real.rpow_one]
    have hyL : ∀ i, ‖y i‖ ≤ L := by
      intro i
      rw [← Real.rpow_le_rpow_iff (norm_nonneg _) hL0 hq₀0, hLq]
      exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ q₀) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have h5 : ∑ i, ‖y i‖ ^ q ≤ L ^ q := by
      calc ∑ i, ‖y i‖ ^ q ≤ ∑ i, ‖y i‖ ^ q₀ * L ^ (q - q₀) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ‖y i‖ ^ q = ‖y i‖ ^ q₀ * ‖y i‖ ^ (q - q₀) := by
                  rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hq₀0.le (by linarith)]
                  congr 1; ring
              _ ≤ _ := by
                  have := hyL i
                  have h7 : 0 ≤ q - q₀ := by linarith
                  gcongr
        _ = L ^ q := by
            rw [← Finset.sum_mul, ← hLq, ← Real.rpow_add_of_nonneg hL0 hq₀0.le (by linarith)]
            congr 1; ring
    calc _ ≤ L ^ q := h5
      _ ≤ (C' * Phi q y ^ (1 / q)) ^ q := by gcongr
      _ = _ := by
        have := Phi_nonneg q y
        rw [Real.mul_rpow hC'0 (by positivity), ← Real.rpow_mul this,
          one_div_mul_cancel hq0.ne', Real.rpow_one]
  refine ⟨p / q, by positivity, (div_le_one hq0).2 hqp, (C' ^ q * K) ^ (p / q), by positivity,
    fun m y => ?_⟩
  have hPp := Phi_nonneg p y
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  -- power means
  have h1 := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin m))
    (fun _ => 1 / (m : ℝ)) (fun i => ‖y i‖ ^ p) (fun _ _ => by positivity)
    (by simp [hm0.ne']) (fun i _ => by positivity) ((one_le_div hp0).2 hqp)
  simp only [← Finset.mul_sum, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne'] at h1
  set U := ∑ i, ‖y i‖ ^ p with hU
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun _ _ => by positivity
  have h2 : ∑ i, ‖y i‖ ^ q ≤ (C' ^ q * K) * Phi p y ^ (q / p) := by
    calc _ ≤ C' ^ q * Phi q y := hq m y
      _ ≤ C' ^ q * (K * Phi p y ^ (q / p)) := by gcongr; exact hK m y
      _ = _ := by ring
  have h3 : (1 / (m : ℝ) * U) ^ (q / p) ≤ 1 / (m : ℝ) * ((C' ^ q * K) * Phi p y ^ (q / p)) :=
    h1.trans (by gcongr)
  have h4 : 1 / (m : ℝ) * U ≤
      (1 / (m : ℝ) * ((C' ^ q * K) * Phi p y ^ (q / p))) ^ (p / q) := by
    calc _ = ((1 / (m : ℝ) * U) ^ (q / p)) ^ (p / q) := by
          rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hp0.ne', div_self hq0.ne',
            Real.rpow_one]
      _ ≤ _ := by gcongr
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul hPp, div_mul_div_cancel₀ hp0.ne', div_self hq0.ne',
    Real.rpow_one] at h4
  calc U = m * (1 / (m : ℝ) * U) := by field_simp
    _ ≤ m * ((1 / (m : ℝ)) ^ (p / q) * ((C' ^ q * K) ^ (p / q) * Phi p y)) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hm0, Real.rpow_one, one_div, Real.inv_rpow hm0.le]; ring

end partA

/-! ### Fixed vectors: from block sums to finite cotype -/

section partB

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sample space of one block: `k + 1` draws of a position and a sign. -/
abbrev V (k : ℕ) := Fin (k + 1) → Fin (k + 1) × Bool

/-- One thinned sign. -/
def hh {k : ℕ} (a : Fin (k + 1) × Bool) : ℝ := if a.1 = 0 then sign a.2 else 0

/-- The sum of the thinned signs of a block. -/
def MM {k : ℕ} (v : V k) : ℝ := ∑ j, hh (v j)

def v0 (k : ℕ) : V k := fun _ => (0, true)

theorem MM_v0 (k : ℕ) : MM (v0 k) = k + 1 := by simp [MM, hh, v0, sign]

theorem sum_block_flip {k N : ℕ} (p : ℝ) (x : Fin N → X) :
    ∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p =
      ∑ u : Fin N → V k, Phi p (fun i => MM (u i) • x i) := by
  have h : ∀ ε : Fin N → Bool, ∑ u : Fin N → V k, ‖∑ i, sign (ε i) • MM (u i) • x i‖ ^ p =
      ∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p := by
    intro ε
    let flp : (Fin N → V k) → (Fin N → V k) := fun u i j => ((u i j).1, (u i j).2 == ε i)
    have hflp : Function.Involutive flp := by
      intro u; funext i j
      refine Prod.ext rfl ?_
      simp only [flp]
      cases (u i j).2 <;> cases ε i <;> rfl
    rw [← Equiv.sum_comp hflp.toPerm (fun u : Fin N → V k => ‖∑ i, MM (u i) • x i‖ ^ p)]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    simp only [MM, Finset.mul_sum, Function.Involutive.coe_toPerm, flp, hh]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (u i j).1 = 0
    · simp [h, sign_beq, mul_comm]
    · simp [h]
  simp only [Phi, signMean]
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun ε _ => h ε]
  simp

theorem sum_pi_two {V : Type*} [Fintype V] {N : ℕ} (i j : Fin N) (hij : i ≠ j)
    (F : V → ℝ) (hF : ∑ v, F v = 0) : ∑ u : Fin N → V, F (u i) * F (u j) = 0 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset V))
    (fun l v => if l = i then F v else if l = j then F v else 1)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hF)] at h
  rw [Fintype.piFinset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.prod_eq_one]
  · simp [hij.symm]
  · intro l hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp [hl.1, hl.2]

theorem sum_pi_one {V : Type*} [Fintype V] {N : ℕ} (i : Fin N) (F : V → ℝ) :
    (Fintype.card V : ℝ) * ∑ u : Fin N → V, F (u i) = (Fintype.card (Fin N → V) : ℝ) * ∑ v, F v := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset V))
    (fun l v => if l = i then F v else 1)
  rw [Fintype.piFinset_univ] at h
  have h2 : ∀ u : Fin N → V, (∏ l, if l = i then F (u l) else 1) = F (u i) := by
    intro u; simp
  simp only [h2] at h
  rw [← h, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have h3 : ∀ l ∈ Finset.univ.erase i, (∑ v : V, if l = i then F v else 1) = Fintype.card V := by
    intro l hl
    simp [Finset.ne_of_mem_erase hl]
  rw [Finset.prod_congr rfl h3]
  simp only [if_true, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := i.2; omega⟩
  push_cast
  rw [pow_succ]
  ring

/-- Second moment bound for a sum of thinned nonnegative numbers. -/
theorem var_bound {V : Type*} [Fintype V] [DecidableEq V] (w : V) {N : ℕ} (b : Fin N → ℝ) :
    ∑ u : Fin N → V, (∑ i, (if u i = w then b i else 0) - (∑ i, b i) / Fintype.card V) ^ 2 ≤
      Fintype.card (Fin N → V) * ((∑ i, b i ^ 2) / Fintype.card V) := by
  have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨w⟩
  set c : ℝ := ((Fintype.card V : ℕ) : ℝ) with hcdef
  let F : V → ℝ := fun v => (if v = w then 1 else 0) - 1 / c
  have hF : ∑ v, F v = 0 := by
    simp [F, Finset.sum_sub_distrib, ← hcdef, hc.ne']
  have hF2 : ∑ v, F v * F v ≤ 1 := by
    have h1 : ∀ v, F v * F v = (if v = w then 1 else 0) * (1 - 1 / c) - 1 / c * F v := by
      intro v; simp only [F]; split_ifs <;> ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hF]
    simp
    positivity
  have hsq : ∀ u : Fin N → V,
      (∑ i, (if u i = w then b i else 0) - (∑ i, b i) / c) ^ 2 =
        ∑ i, ∑ j, b i * b j * (F (u i) * F (u j)) := by
    intro u
    have h1 : ∑ i, (if u i = w then b i else 0) - (∑ i, b i) / c = ∑ i, b i * F (u i) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [F]; split_ifs <;> ring
    rw [h1, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hdiag : ∀ i : Fin N, ∑ u : Fin N → V, F (u i) * F (u i) ≤
      Fintype.card (Fin N → V) / c := by
    intro i
    have h1 := sum_pi_one i (fun v => F v * F v)
    rw [le_div_iff₀ hc, mul_comm, h1]
    calc _ ≤ (Fintype.card (Fin N → V) : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  calc _ = ∑ i, ∑ j, b i * b j * ∑ u : Fin N → V, F (u i) * F (u j) := by
        simp only [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    _ = ∑ i, b i * b i * ∑ u : Fin N → V, F (u i) * F (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · intro j _ hj
          rw [sum_pi_two i j hj.symm F hF, mul_zero]
        · simp
    _ ≤ ∑ i, b i * b i * (Fintype.card (Fin N → V) / c) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left (hdiag i) (mul_self_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]; simp only [← sq]; ring

/-- The bootstrapping step for the cotype constant of `N` vectors. -/
theorem cotype_step {p q s c C C' A : ℝ} {k : ℕ} (hp : 1 ≤ p) (hq0 : 0 < q) (hs : s = p / q)
    (hs0 : 0 < s) (hC'1 : 1 ≤ C') (hCC : C ≤ C') (hkp : 8 * C' ≤ ((k : ℝ) + 1) ^ p)
    (hcdef : c = ((Fintype.card (V k) : ℕ) : ℝ)) (hc : 0 < c)
    (hθ : (1 : ℝ) / 2 ≤ (1 / (2 * c)) ^ s) (hA : A = (8 * c) ^ s) (hA0 : 0 < A)
    {N : ℕ} (hC : ∀ x : Fin N → X, (∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p) /
      Fintype.card (Fin N → V k) ≤ C * Phi p x) {K : ℝ} (hK : 0 < K)
    (hyp : ∀ x : Fin N → X, (∑ i, ‖x i‖ ^ q) ^ s ≤ K * Phi p x) (x : Fin N → X) :
    (∑ i, ‖x i‖ ^ q) ^ s ≤ max A (K / 2) * Phi p x := by
  have hpow : ∀ x : X, (‖x‖ ^ q) ^ s = ‖x‖ ^ p := by
    intro x; rw [← Real.rpow_mul (norm_nonneg _), hs, mul_div_cancel₀ _ hq0.ne']
  have hPhi := Phi_nonneg p x
  set b : Fin N → ℝ := fun i => ‖x i‖ ^ q with hb
  have hb0 : ∀ i, 0 ≤ b i := fun i => by positivity
  set B := ∑ i, b i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hb0 i
  rcases hB0.eq_or_lt with h0 | hBpos
  · rw [← h0, Real.zero_rpow hs0.ne']
    have : 0 ≤ max A (K / 2) := hA0.le.trans (le_max_left _ _)
    positivity
  by_cases hbig : ∃ i, B ≤ 8 * c * b i
  · obtain ⟨i, hi⟩ := hbig
    calc B ^ s ≤ (8 * c * b i) ^ s := by gcongr
      _ = A * ‖x i‖ ^ p := by rw [hA, Real.mul_rpow (by positivity) (hb0 i), hpow]
      _ ≤ max A (K / 2) * Phi p x := by
          have := norm_le_Phi hp x i
          gcongr
          exact le_max_left _ _
  · push Not at hbig
    have hsq : (∑ i, b i ^ 2) / c ≤ (B / c) ^ 2 / 8 := by
      have h1 : ∑ i, b i ^ 2 ≤ ∑ i, b i * (B / (8 * c)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_left ?_ (hb0 i)
        rw [le_div_iff₀ (by positivity)]
        linarith [hbig i]
      rw [← Finset.sum_mul, ← hB] at h1
      calc _ ≤ B * (B / (8 * c)) / c := by gcongr
        _ = _ := by field_simp
    set m := B / c with hm
    have hm0 : 0 < m := by positivity
    set G : ℝ := ((Fintype.card (Fin N → V k) : ℕ) : ℝ) with hG
    have hG0 : 0 < G := by
      rw [hG]; exact_mod_cast Fintype.card_pos_iff.2 ⟨fun _ => v0 k⟩
    let Y : (Fin N → V k) → ℝ := fun u => ∑ i, (if u i = v0 k then b i else 0)
    have hvar : ∑ u, (Y u - m) ^ 2 ≤ G * (m ^ 2 / 8) := by
      have h := var_bound (v0 k) b
      rw [← hcdef] at h
      exact h.trans (by gcongr)
    have hY0 : ∀ u, 0 ≤ Y u := fun u => Finset.sum_nonneg fun i _ => by
      split_ifs; exacts [hb0 i, le_rfl]
    have hlow : ∀ u, (m / 2) ^ s * (1 - 4 / m ^ 2 * (Y u - m) ^ 2) ≤ Y u ^ s := by
      intro u
      have h2 : 0 ≤ 4 / m ^ 2 * (Y u - m) ^ 2 := by positivity
      rcases le_total (m / 2) (Y u) with h | h
      · calc _ ≤ (m / 2) ^ s * 1 := by gcongr; linarith
          _ ≤ _ := by rw [mul_one]; gcongr
      · have h3 : 1 ≤ 4 / m ^ 2 * (Y u - m) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
        have h4 : 0 ≤ Y u ^ s := by have := hY0 u; positivity
        have h5 : 0 ≤ (m / 2) ^ s := by positivity
        nlinarith
    have hsumlow : G * ((m / 2) ^ s / 2) ≤ ∑ u, Y u ^ s := by
      refine le_trans ?_ (Finset.sum_le_sum fun u _ => hlow u)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h6 : 4 / m ^ 2 * ∑ u, (Y u - m) ^ 2 ≤ G / 2 := by
        calc _ ≤ 4 / m ^ 2 * (G * (m ^ 2 / 8)) := by gcongr
          _ = _ := by field_simp; norm_num
      have h7 : ∑ _u : Fin N → V k, (1 : ℝ) = G := by simp [hG]
      rw [h7]
      calc _ = (m / 2) ^ s * (G / 2) := by ring
        _ ≤ _ := by gcongr; linarith
    -- lower bound for the block sums
    have hblock : ∀ u : Fin N → V k, ((k : ℝ) + 1) ^ p * (K⁻¹ * Y u ^ s) ≤
        Phi p (fun i => MM (u i) • x i) := by
      intro u
      have h1 := Phi_indicator hp (fun i => MM (u i) • x i) (fun i => u i = v0 k)
      have h2 : (fun i => if u i = v0 k then MM (u i) • x i else 0) =
          fun i => ((k : ℝ) + 1) • (if u i = v0 k then x i else 0) := by
        funext i
        split_ifs with h
        · rw [h, MM_v0]
        · simp
      rw [h2, Phi_smul _ (by positivity)] at h1
      refine le_trans ?_ h1
      gcongr
      have h3 := hyp (fun i => if u i = v0 k then x i else 0)
      have h4 : ∑ i, ‖(if u i = v0 k then x i else 0)‖ ^ q = Y u := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rfl
        · rw [norm_zero, Real.zero_rpow hq0.ne']
      rw [h4] at h3
      rw [inv_mul_le_iff₀ hK]
      exact h3
    have h8 := hC x
    rw [sum_block_flip, div_le_iff₀ hG0] at h8
    have h9 : ((k : ℝ) + 1) ^ p * (K⁻¹ * (G * ((m / 2) ^ s / 2))) ≤ C' * Phi p x * G := by
      calc _ ≤ ((k : ℝ) + 1) ^ p * (K⁻¹ * ∑ u, Y u ^ s) := by gcongr
        _ ≤ ∑ u : Fin N → V k, Phi p (fun i => MM (u i) • x i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_le_sum fun u _ => hblock u
        _ ≤ C * Phi p x * G := h8
        _ ≤ _ := by gcongr
    have h10 : (m / 2) ^ s = B ^ s * (1 / (2 * c)) ^ s := by
      rw [← Real.mul_rpow hB0 (by positivity)]; congr 1; rw [hm]; field_simp
    have h11 : 8 * C' * (K⁻¹ * (G * (B ^ s * (1 / 2) / 2))) ≤ C' * Phi p x * G := by
      refine le_trans ?_ h9
      rw [h10]
      gcongr
    have h12 : (C' * G) * (2 * K⁻¹ * B ^ s) ≤ (C' * G) * Phi p x := by
      calc _ = _ := by ring
        _ ≤ _ := h11
        _ = _ := by ring
    have h13 := le_of_mul_le_mul_left h12 (by positivity)
    calc B ^ s = K / 2 * (2 * K⁻¹ * B ^ s) := by field_simp
      _ ≤ K / 2 * Phi p x := by gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- Iterating the step removes the dependence on the number of vectors. -/
theorem cotype_iter {p q s A : ℝ} (hp : 1 ≤ p) (hq0 : 0 < q) (hs : s = p / q)
    (hs0 : 0 < s) (hA0 : 0 < A)
    (step : ∀ (N : ℕ) (K : ℝ), 0 < K →
      (∀ x : Fin N → X, (∑ i, ‖x i‖ ^ q) ^ s ≤ K * Phi p x) →
      ∀ x : Fin N → X, (∑ i, ‖x i‖ ^ q) ^ s ≤ max A (K / 2) * Phi p x) (N : ℕ) :
    ∀ x : Fin N → X, (∑ i, ‖x i‖ ^ q) ^ s ≤ A * Phi p x := by
  have hp0 : 0 < p := by linarith
  have hbase : ∀ x : Fin N → X, (∑ i, ‖x i‖ ^ q) ^ s ≤ ((N : ℝ) + 1) ^ s * Phi p x := by
    intro x
    have hPhi := Phi_nonneg p x
    have h1 : ∑ i, ‖x i‖ ^ q ≤ ((N : ℝ) + 1) * Phi p x ^ (q / p) := by
      calc _ ≤ ∑ _i : Fin N, Phi p x ^ (q / p) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc ‖x i‖ ^ q = (‖x i‖ ^ p) ^ (q / p) := by
                  rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp0.ne']
              _ ≤ _ := by have := norm_le_Phi hp x i; gcongr
        _ = N * Phi p x ^ (q / p) := by simp
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ (((N : ℝ) + 1) * Phi p x ^ (q / p)) ^ s := by gcongr
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hPhi, hs,
          div_mul_div_cancel₀ hp0.ne', div_self hq0.ne', Real.rpow_one]
  have hj : ∀ j : ℕ, ∀ x : Fin N → X,
      (∑ i, ‖x i‖ ^ q) ^ s ≤ max A (((N : ℝ) + 1) ^ s * (1 / 2) ^ j) * Phi p x := by
    intro j
    induction j with
    | zero =>
      intro x
      refine (hbase x).trans ?_
      have := Phi_nonneg p x
      rw [pow_zero, mul_one]
      gcongr
      exact le_max_right _ _
    | succ j ih =>
      intro x
      refine (step N _ (lt_max_of_lt_left hA0) ih x).trans ?_
      have := Phi_nonneg p x
      refine mul_le_mul_of_nonneg_right ?_ this
      refine max_le (le_max_left A _) ?_
      have h1 := le_max_left A (((N : ℝ) + 1) ^ s * (1 / 2) ^ (j + 1))
      have h2 := le_max_right A (((N : ℝ) + 1) ^ s * (1 / 2) ^ (j + 1))
      rw [pow_succ] at h1 h2 ⊢
      rw [div_le_iff₀ (by norm_num)]
      exact max_le (by linarith) (by linarith)
  intro x
  obtain ⟨j, hj'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < A / ((N : ℝ) + 1) ^ s by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := hj j x
  rw [max_eq_left (b := ((N : ℝ) + 1) ^ s * (1 / 2) ^ j)] at h1
  · exact h1
  · rw [lt_div_iff₀ (by positivity)] at hj'
    linarith

/-- The comparison of block sums with sign sums implies finite cotype. -/
theorem finiteCotype_of_blocks {p : ℝ} (hp : 1 ≤ p) {C : ℝ}
    (hC : ∀ (k N : ℕ) (x : Fin N → X), (∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p) /
      Fintype.card (Fin N → V k) ≤ C * Phi p x) : FiniteCotype X := by
  have hp0 : 0 < p := by linarith
  set C' := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨k, hk⟩ := exists_nat_ge (8 * C')
  have hkp : 8 * C' ≤ ((k : ℝ) + 1) ^ p := by
    calc 8 * C' ≤ (k : ℝ) + 1 := by linarith
      _ = ((k : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hp
  set c : ℝ := ((Fintype.card (V k) : ℕ) : ℝ) with hcdef
  have hc : 0 < c := by
    rw [hcdef]; exact_mod_cast Fintype.card_pos_iff.2 ⟨v0 k⟩
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * c) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set q : ℝ := max 2 (max p (L * p)) with hq
  have hq2 : 2 ≤ q := le_max_left _ _
  have hqp : p ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqL : L * p ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hq0 : 0 < q := by linarith
  set s : ℝ := p / q with hs
  have hs0 : 0 < s := by positivity
  have hθ : (1 : ℝ) / 2 ≤ (1 / (2 * c)) ^ s := by
    calc (1 : ℝ) / 2 = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (L * s) := by
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          rw [hs, ← mul_div_assoc]; exact (div_le_one hq0).2 hqL
      _ = ((1 / 2 : ℝ) ^ L) ^ s := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ _ := by gcongr
  set A : ℝ := (8 * c) ^ s with hA
  have hA0 : 0 < A := by positivity
  have iter : ∀ (N : ℕ) (x : Fin N → X), (∑ i, ‖x i‖ ^ q) ^ s ≤ A * Phi p x :=
    cotype_iter hp hq0 hs hs0 hA0 fun N K hK hyp x =>
      cotype_step hp hq0 hs hs0 hC'1 (le_max_left _ _) hkp hcdef hc hθ hA hA0 (hC k N) hK hyp x
  refine ⟨q, hq2, A ^ (1 / p), fun N x => ?_⟩
  have h1 := iter N x
  have h2 := signMean_pow_le hp0 hqp (fun ε : Fin N → Bool => ‖∑ i, sign (ε i) • x i‖)
    (fun _ => norm_nonneg _)
  have hS0 : 0 ≤ ∑ i, ‖x i‖ ^ q := Finset.sum_nonneg fun _ _ => by positivity
  have hQ0 := Phi_nonneg q x
  have h3 : (∑ i, ‖x i‖ ^ q) ^ s ≤ A * Phi q x ^ s := h1.trans (by gcongr; exact h2)
  have e : s * (1 / p) = 1 / q := by rw [hs]; field_simp
  calc (∑ i, ‖x i‖ ^ q) ^ (1 / q) = ((∑ i, ‖x i‖ ^ q) ^ s) ^ (1 / p) := by
        rw [← Real.rpow_mul hS0, e]
    _ ≤ (A * Phi q x ^ s) ^ (1 / p) := by gcongr
    _ = A ^ (1 / p) * Phi q x ^ (1 / q) := by
        rw [Real.mul_rpow hA0.le (by positivity), ← Real.rpow_mul hQ0, e]

end partB

/-! ### Symmetric laws and independent draws -/

section partC

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem enorm_rpow_eq {p : ℝ} (hp : 0 ≤ p) (x : X) : ‖x‖ₑ ^ p = ENNReal.ofReal (‖x‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

theorem enorm_cvx {p : ℝ} (hp : 1 ≤ p) (u v : X) :
    ‖u‖ₑ ^ p ≤ (‖u + v‖ₑ ^ p + ‖u - v‖ₑ ^ p) / 2 := by
  have hp0 : 0 ≤ p := by linarith
  simp only [enorm_rpow_eq hp0]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (norm_cvx hp u v)

theorem half_add_half (a : ℝ≥0∞) : (a + a) / 2 = a := by
  rw [← two_mul, mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]

theorem enorm_sign_smul (b : Bool) (x : X) : ‖sign b • x‖ₑ = ‖x‖ₑ := by
  cases b <;> simp [sign]

theorem enorm_sum_layers {p : ℝ} (hp : 1 ≤ p) : ∀ (M : ℕ) (y : ℕ → X),
    ‖∑ l ∈ Finset.range M, y l‖ₑ ^ p ≤
      ∑ l ∈ Finset.range M, (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) * ‖y l‖ₑ ^ p := by
  intro M
  induction M with
  | zero => intro y; simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  | succ M ih =>
    intro y
    have h2 : (2 : ℝ≥0∞) ^ (p - 1) ≤ 2 ^ p :=
      ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    calc _ ≤ (‖∑ l ∈ Finset.range M, y (l + 1)‖ₑ + ‖y 0‖ₑ) ^ p := by
          gcongr; exact enorm_add_le _ _
      _ ≤ 2 ^ (p - 1) * (‖∑ l ∈ Finset.range M, y (l + 1)‖ₑ ^ p + ‖y 0‖ₑ ^ p) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
      _ ≤ 2 ^ p * (∑ l ∈ Finset.range M, (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) * ‖y (l + 1)‖ₑ ^ p +
            ‖y 0‖ₑ ^ p) := by gcongr; exact ih _
      _ = _ := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [← mul_assoc, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
            congr 2
            push_cast; ring
          · simp

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- A measure invariant under `x ↦ -x`. -/
def Sym (ρ : Measure X) : Prop := ρ.map (fun x => -x) = ρ

theorem Sym.smul_sign {ρ : Measure X} (h : Sym ρ) (b : Bool) :
    ρ.map (fun x => sign b • x) = ρ := by
  cases b
  · have h' : ρ.map (fun x => -x) = ρ := h
    simpa [sign] using h'
  · simp [sign]

section family
variable {ι : Type*} [Fintype ι]

/-- `∫ ‖∑_{i ∈ R} a i‖ ^ p` for independent `a i` with laws `lam i`. -/
noncomputable def NN (p : ℝ) (lam : ι → Measure X) (R : Finset ι) : ℝ≥0∞ :=
  ∫⁻ a, ‖∑ i ∈ R, a i‖ₑ ^ p ∂Measure.pi lam

theorem flip {lam : ι → Measure X} [∀ i, IsProbabilityMeasure (lam i)] (h : ∀ i, Sym (lam i))
    (τ : ι → Bool) {g : (ι → X) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, g (fun i => sign (τ i) • a i) ∂Measure.pi lam = ∫⁻ a, g a ∂Measure.pi lam := by
  have h1 : (Measure.pi lam).map (fun a i => sign (τ i) • a i) = Measure.pi lam := by
    have hs : ∀ i, SigmaFinite ((lam i).map (fun x => sign (τ i) • x)) := fun i => by
      rw [(h i).smul_sign]; infer_instance
    rw [Measure.pi_map_pi (f := fun i x => sign (τ i) • x) (fun i => by fun_prop)]
    simp only [fun i => (h i).smul_sign (τ i)]
  conv_rhs => rw [← h1]
  rw [lintegral_map hg (by fun_prop)]

theorem NN_mono {p : ℝ} (hp : 1 ≤ p) {lam : ι → Measure X} [∀ i, IsProbabilityMeasure (lam i)]
    (h : ∀ i, Sym (lam i)) {R R' : Finset ι} (hR : R ⊆ R') : NN p lam R ≤ NN p lam R' := by
  classical
  have hf := flip h (fun i => decide (i ∈ R)) (g := fun a => ‖∑ i ∈ R', a i‖ₑ ^ p) (by fun_prop)
  unfold NN
  calc _ ≤ ∫⁻ a, (‖∑ i ∈ R', a i‖ₑ ^ p + ‖∑ i ∈ R', sign (decide (i ∈ R)) • a i‖ₑ ^ p) / 2
        ∂Measure.pi lam := by
        refine lintegral_mono fun a => ?_
        refine (enorm_cvx hp _ (∑ i ∈ R' \ R, a i)).trans (le_of_eq ?_)
        rw [← Finset.sum_sdiff hR, ← Finset.sum_sdiff hR]
        have e1 : ∑ i ∈ R' \ R, sign (decide (i ∈ R)) • a i = - ∑ i ∈ R' \ R, a i := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [(Finset.mem_sdiff.1 hi).2, sign]
        have e2 : ∑ i ∈ R, sign (decide (i ∈ R)) • a i = ∑ i ∈ R, a i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp [hi, sign]
        rw [e1, e2, add_comm (∑ i ∈ R, a i), neg_add_eq_sub]
    _ = _ := by
        simp only [div_eq_mul_inv]
        rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left (by fun_prop), hf,
          ← div_eq_mul_inv, half_add_half]

/-- Comparison of disjoint partial sums, from finite cotype. -/
theorem NN_disjoint {p s A : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) {m : ℕ}
    (hcot : ∀ y : Fin m → X, ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    {lam : ι → Measure X} [∀ i, IsProbabilityMeasure (lam i)]
    (h : ∀ i, Sym (lam i)) (R : Fin m → Finset ι) (hR : Pairwise fun k l => Disjoint (R k) (R l)) :
    ∑ k, NN p lam (R k) ≤ ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) * NN p lam Finset.univ := by
  classical
  have hp0 : 0 ≤ p := by linarith
  have hpt : ∀ a : ι → X, ∑ k, ‖∑ i ∈ R k, a i‖ₑ ^ p ≤ ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) *
      ((∑ ε : Fin m → Bool, ‖∑ k, sign (ε k) • ∑ i ∈ R k, a i‖ₑ ^ p) / 2 ^ m) := by
    intro a
    have h1 := ENNReal.ofReal_le_ofReal (hcot fun k => ∑ i ∈ R k, a i)
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ENNReal.ofReal_mul (by positivity)] at h1
    simp only [enorm_rpow_eq hp0]
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [Phi, signMean, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  have hsgn : ∀ ε : Fin m → Bool,
      ∫⁻ a, ‖∑ k, sign (ε k) • ∑ i ∈ R k, a i‖ₑ ^ p ∂Measure.pi lam ≤ NN p lam Finset.univ := by
    intro ε
    let τ : ι → Bool := fun i => if h : ∃ k, i ∈ R k then ε h.choose else true
    have hτ : ∀ k, ∀ i ∈ R k, τ i = ε k := by
      intro k i hi
      have hex : ∃ k, i ∈ R k := ⟨k, hi⟩
      simp only [τ, dif_pos hex]
      congr 1
      by_contra hne
      exact Finset.disjoint_left.1 (hR hne) hex.choose_spec hi
    have h2 := flip h τ (g := fun a => ‖∑ i ∈ Finset.univ.biUnion R, a i‖ₑ ^ p) (by fun_prop)
    refine le_trans (le_of_eq ?_) (NN_mono hp h (Finset.subset_univ (Finset.univ.biUnion R)))
    refine Eq.trans (lintegral_congr fun a => ?_) h2
    congr 2
    rw [Finset.sum_biUnion fun k _ l _ hkl => hR hkl]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hτ k i hi]
  calc ∑ k, NN p lam (R k) = ∫⁻ a, ∑ k, ‖∑ i ∈ R k, a i‖ₑ ^ p ∂Measure.pi lam := by
        rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]; rfl
    _ ≤ ∫⁻ a, ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) *
      ((∑ ε : Fin m → Bool, ‖∑ k, sign (ε k) • ∑ i ∈ R k, a i‖ₑ ^ p) / 2 ^ m)
        ∂Measure.pi lam := lintegral_mono hpt
    _ = ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) * ((∑ ε : Fin m → Bool,
        ∫⁻ a, ‖∑ k, sign (ε k) • ∑ i ∈ R k, a i‖ₑ ^ p ∂Measure.pi lam) / 2 ^ m) := by
        simp only [div_eq_mul_inv]
        rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop),
          lintegral_finsetSum _ (fun _ _ => by fun_prop)]
    _ ≤ _ := by
        gcongr
        refine ENNReal.div_le_of_le_mul ?_
        refine (Finset.sum_le_sum fun ε _ => hsgn ε).trans (le_of_eq ?_)
        simp [mul_comm]

end family

section avg
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The average of finitely many measures. -/
noncomputable def avg (lam : κ → Measure X) : Measure X :=
  (Fintype.card κ : ℝ≥0∞)⁻¹ • ∑ k, lam k

instance [Nonempty κ] (lam : κ → Measure X) [∀ i, IsProbabilityMeasure (lam i)] :
    IsProbabilityMeasure (avg lam) := ⟨by
  simp only [avg, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- A product of averages is the average of the products. -/
theorem pi_avg [Nonempty κ] (lam : ι → κ → Measure X)
    [∀ i k, IsProbabilityMeasure (lam i k)] [DecidableEq ι] :
    Measure.pi (fun i => avg (lam i)) =
      ((Fintype.card κ : ℝ≥0∞)⁻¹) ^ Fintype.card ι • ∑ J : ι → κ, Measure.pi fun i => lam i (J i) := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [avg, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    Measure.pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

theorem lintegral_pi_avg [Nonempty κ] (lam : ι → κ → Measure X)
    [∀ i k, IsProbabilityMeasure (lam i k)] [DecidableEq ι] (g : (ι → X) → ℝ≥0∞) :
    ∫⁻ a, g a ∂Measure.pi (fun i => avg (lam i)) =
      ((Fintype.card κ : ℝ≥0∞)⁻¹) ^ Fintype.card ι *
        ∑ J : ι → κ, ∫⁻ a, g a ∂Measure.pi fun i => lam i (J i) := by
  rw [pi_avg, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]

/-- A partial sum over indices on which `J` is injective. -/
theorem layer_law {p : ℝ} (lam : κ → Measure X) [∀ k, IsProbabilityMeasure (lam k)]
    [DecidableEq κ] (J : ι → κ) (L : Finset ι) (hJ : Set.InjOn J L) :
    ∫⁻ a, ‖∑ t ∈ L, a t‖ₑ ^ p ∂Measure.pi (fun t => lam (J t)) = NN p lam (L.image J) := by
  have h1 : (Measure.pi fun t => lam (J t)).map (fun a (t : L) => a t) =
      Measure.pi fun t : L => lam (J t) := by
    have hi := (iIndepFun_pi (μ := fun t => lam (J t)) (X := fun _ x => x)
      (fun _ => aemeasurable_id)).precomp (g := fun t : L => (t : ι)) Subtype.val_injective
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map
      (fun t => (measurable_pi_apply _).aemeasurable)).1 hi
    refine h2.trans ?_
    congr 1; funext t
    exact (measurePreserving_eval (fun t => lam (J t)) (t : ι)).map_eq
  have h3 : (Measure.pi lam).map (fun b (t : L) => b (J t)) =
      Measure.pi fun t : L => lam (J t) := by
    have hi := (iIndepFun_pi (μ := lam) (X := fun _ x => x)
      (fun _ => aemeasurable_id)).precomp (g := fun t : L => J t)
        (fun a b hab => Subtype.ext (hJ a.2 b.2 hab))
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map
      (fun t => (measurable_pi_apply _).aemeasurable)).1 hi
    refine h2.trans ?_
    congr 1; funext t
    exact (measurePreserving_eval lam (J t)).map_eq
  have hm : Measurable fun c : L → X => ‖∑ t, c t‖ₑ ^ p := by fun_prop
  have e1 : ∫⁻ a, ‖∑ t ∈ L, a t‖ₑ ^ p ∂Measure.pi (fun t => lam (J t)) =
      ∫⁻ c : L → X, ‖∑ t, c t‖ₑ ^ p ∂Measure.pi fun t : L => lam (J t) := by
    rw [← h1, lintegral_map hm (by fun_prop)]
    refine lintegral_congr fun a => ?_
    rw [← Finset.sum_coe_sort L]
  rw [e1, ← h3, lintegral_map hm (by fun_prop)]
  unfold NN
  refine lintegral_congr fun b => ?_
  rw [Finset.sum_image hJ, ← Finset.sum_coe_sort L]

end avg

section conv

/-- The `p`-th absolute moment of a law. -/
noncomputable def EE (p : ℝ) (ρ : Measure X) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ ^ p ∂ρ

theorem Sym.conv {ρ σ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    (hρ : Sym ρ) (hσ : Sym σ) : Sym (ρ ∗ σ) := by
  have h := Measure.map_conv_addMonoidHom (μ := ρ) (ν := σ) (negAddMonoidHom : X →+ X)
    measurable_neg
  have e : (⇑(negAddMonoidHom : X →+ X)) = fun x => -x := rfl
  rw [e] at h
  unfold Sym
  rw [h, hρ, hσ]

theorem EE_conv_mono {p : ℝ} (hp : 1 ≤ p) {τ μ ν : Measure X} [IsProbabilityMeasure τ]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hτ : Sym τ)
    (h : ∀ A, MeasurableSet A → (0 : X) ∉ A → μ A ≤ ν A) : EE p (τ ∗ μ) ≤ EE p (τ ∗ ν) := by
  set ψ : X → ℝ≥0∞ := fun y => ∫⁻ x, ‖x + y‖ₑ ^ p ∂τ with hψ
  have hψm : Measurable ψ := by
    have : Measurable (Function.uncurry fun (y x : X) => ‖x + y‖ₑ ^ p) := by
      simp only [Function.uncurry_def]; fun_prop
    exact this.lintegral_prod_right'
  have hform : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], EE p (τ ∗ ρ) = ∫⁻ y, ψ y ∂ρ := by
    intro ρ _
    unfold EE
    rw [Measure.lintegral_conv (by fun_prop), lintegral_lintegral_swap (by fun_prop)]
  have h0 : ∀ y, ψ 0 ≤ ψ y := by
    intro y
    have h1 : ∫⁻ x, ‖x - y‖ₑ ^ p ∂τ = ψ y := by
      simp only [hψ]
      conv_rhs => rw [← hτ]
      rw [lintegral_map (by fun_prop) (by fun_prop)]
      refine lintegral_congr fun x => ?_
      rw [← enorm_neg]; congr 2; abel
    calc ψ 0 ≤ ∫⁻ x, (‖x + y‖ₑ ^ p + ‖x - y‖ₑ ^ p) / 2 ∂τ := by
          refine lintegral_mono fun x => ?_
          simp only [add_zero]; exact enorm_cvx hp x y
      _ = _ := by
          simp only [div_eq_mul_inv]
          rw [lintegral_mul_const _ (by fun_prop), lintegral_add_left (by fun_prop), h1,
            ← div_eq_mul_inv, half_add_half]
  have hsplit : ∀ (ρ : Measure X) [IsProbabilityMeasure ρ],
      ∫⁻ y, ψ y ∂ρ = ψ 0 + ∫⁻ y, (ψ y - ψ 0) ∂(ρ.restrict {0}ᶜ) := by
    intro ρ _
    have e : ∫⁻ y, (ψ y - ψ 0) ∂(ρ.restrict {0}ᶜ) = ∫⁻ y, (ψ y - ψ 0) ∂ρ := by
      rw [← lintegral_indicator (measurableSet_singleton _).compl]
      refine lintegral_congr fun y => ?_
      by_cases hy : y = 0
      · simp [hy]
      · simp [hy]
    rw [e]
    calc _ = ∫⁻ y, (ψ 0 + (ψ y - ψ 0)) ∂ρ :=
          lintegral_congr fun y => (add_tsub_cancel_of_le (h0 y)).symm
      _ = _ := by rw [lintegral_add_left measurable_const]; simp
  rw [hform, hform, hsplit μ, hsplit ν]
  refine add_le_add le_rfl (lintegral_mono' ?_ le_rfl)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
  exact h _ (hA.inter (measurableSet_singleton _).compl) (by simp)

/-- The law of a sum of `M` independent variables with law `μ`. -/
noncomputable def sumLaw (μ : Measure X) (M : ℕ) : Measure X :=
  (Measure.pi fun _ : Fin M => μ).map fun a => ∑ i, a i

instance (μ : Measure X) [IsProbabilityMeasure μ] (M : ℕ) : IsProbabilityMeasure (sumLaw μ M) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem sumLaw_succ (μ : Measure X) [IsProbabilityMeasure μ] (M : ℕ) :
    sumLaw μ (M + 1) = μ ∗ sumLaw μ M := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ) 0
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  unfold sumLaw
  rw [Measure.lintegral_conv hg, lintegral_map hg (by fun_prop)]
  have h2 : ∫⁻ q : X × (Fin M → X), g (q.1 + ∑ i, q.2 i) ∂(μ.prod (Measure.pi fun _ => μ)) =
      ∫⁻ a : Fin (M + 1) → X, g (∑ i, a i) ∂Measure.pi fun _ => μ := by
    rw [← h.map_eq, lintegral_map (by fun_prop) h.measurable]
    refine lintegral_congr fun a => ?_
    rw [Fin.sum_univ_succ]
    rfl
  rw [← h2, lintegral_prod _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_map (by fun_prop) (by fun_prop)]

theorem sumLaw_sym {μ : Measure X} [IsProbabilityMeasure μ] (h : Sym μ) (M : ℕ) :
    Sym (sumLaw μ M) := by
  induction M with
  | zero => simp [Sym, sumLaw, Measure.map_dirac]
  | succ M ih => rw [sumLaw_succ]; exact h.conv ih

theorem iid_mono {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Sym μ) (hν : Sym ν)
    (h : ∀ A, MeasurableSet A → (0 : X) ∉ A → μ A ≤ ν A) (M : ℕ) :
    ∀ (ρ : Measure X) [IsProbabilityMeasure ρ], Sym ρ →
      EE p (ρ ∗ sumLaw μ M) ≤ EE p (ρ ∗ sumLaw ν M) := by
  induction M with
  | zero => intro ρ _ _; simp [sumLaw]
  | succ M ih =>
    intro ρ _ hρ
    rw [sumLaw_succ, sumLaw_succ]
    calc EE p (ρ ∗ (μ ∗ sumLaw μ M)) = EE p ((ρ ∗ sumLaw μ M) ∗ μ) := by
          rw [Measure.conv_comm μ, Measure.conv_assoc]
      _ ≤ EE p ((ρ ∗ sumLaw μ M) ∗ ν) := EE_conv_mono hp (hρ.conv (sumLaw_sym hμ M)) h
      _ = EE p ((ρ ∗ ν) ∗ sumLaw μ M) := by
          rw [Measure.conv_assoc, Measure.conv_comm _ ν, ← Measure.conv_assoc]
      _ ≤ EE p ((ρ ∗ ν) ∗ sumLaw ν M) := ih _ (hρ.conv hν)
      _ = _ := by rw [Measure.conv_assoc]

theorem iid_mono' {p : ℝ} (hp : 1 ≤ p) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Sym μ) (hν : Sym ν)
    (h : ∀ A, MeasurableSet A → (0 : X) ∉ A → μ A ≤ ν A) (M : ℕ) :
    ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun _ : Fin M => μ) ≤
      ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun _ : Fin M => ν) := by
  have h1 := iid_mono hp hμ hν h M (Measure.dirac 0) (by simp [Sym, Measure.map_dirac])
  rw [Measure.dirac_zero_conv, Measure.dirac_zero_conv] at h1
  unfold EE sumLaw at h1
  rwa [lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)] at h1

end conv

end partC

/-! ### Averaging over maps and permutations -/

section partD

section count
variable {M : ℕ}

/-- The values taken more than `l` times by `J`. -/
def RR (J : Fin M → Fin M) (l : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun j => l < (Finset.univ.filter fun t => J t = j).card

/-- The rank of `t` within its fibre. -/
def rk (J : Fin M → Fin M) (t : Fin M) : ℕ :=
  (Finset.univ.filter fun s => s < t ∧ J s = J t).card

theorem rk_lt (J : Fin M → Fin M) (t : Fin M) : rk J t < M := by
  have : rk J t < (Finset.univ : Finset (Fin M)).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨t, Finset.mem_univ _, by simp⟩)
  simpa using this

theorem rk_injOn (J : Fin M → Fin M) (l : ℕ) :
    Set.InjOn J (Finset.univ.filter fun t => rk J t = l : Finset (Fin M)) := by
  have key : ∀ a b : Fin M, a < b → J a = J b → rk J a < rk J b := by
    intro a b hab hJ
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨a, ?_, ?_⟩)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨hs.1.trans hab, hs.2.trans hJ⟩
    · simp [hab, hJ]
    · simp
  intro a ha b hb hJ
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · have := key a b h hJ; omega
  · exact h
  · have := key b a h hJ.symm; omega

theorem image_rk (J : Fin M → Fin M) (l : ℕ) :
    (Finset.univ.filter fun t => rk J t = l).image J ⊆ RR J l := by
  intro j hj
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  obtain ⟨t, ht, rfl⟩ := hj
  simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← ht]
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨t, ?_, ?_⟩)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs.2
  · simp
  · simp

theorem RR_perm (J : Fin M → Fin M) (l : ℕ) (σ : Equiv.Perm (Fin M)) :
    RR (fun t => σ (J t)) l = (RR J l).map σ.toEmbedding := by
  ext j
  simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    ← Equiv.eq_symm_apply]

theorem card_pinned (T : Finset (Fin M)) (j : Fin M) :
    (Finset.univ.filter fun J : Fin M → Fin M => ∀ t ∈ T, J t = j).card = M ^ (M - T.card) := by
  classical
  have h : (Finset.univ.filter fun J : Fin M → Fin M => ∀ t ∈ T, J t = j) =
      Fintype.piFinset fun t => if t ∈ T then {j} else Finset.univ := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun t => ?_
    split_ifs with ht <;> simp [ht]
  rw [h, Fintype.card_piFinset]
  have h2 : ∀ t, (if t ∈ T then ({j} : Finset (Fin M)) else Finset.univ).card =
      if t ∈ T then 1 else M := by intro t; split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h3 : (Finset.univ.filter fun t => t ∉ T) = Tᶜ := by ext; simp
  rw [h3, Finset.card_compl, Fintype.card_fin]

theorem sum_card_RR (l : ℕ) :
    ∑ J : Fin M → Fin M, ((RR J l).card : ℝ) ≤ M * ((M : ℝ) ^ M / (l + 1)!) := by
  classical
  have h1 : ∀ j : Fin M, ((Finset.univ.filter fun J : Fin M → Fin M => j ∈ RR J l).card : ℝ) ≤
      (M : ℝ) ^ M / (l + 1)! := by
    intro j
    have hsub : (Finset.univ.filter fun J : Fin M → Fin M => j ∈ RR J l) ⊆
        (Finset.powersetCard (l + 1) Finset.univ).biUnion fun T =>
          Finset.univ.filter fun J : Fin M → Fin M => ∀ t ∈ T, J t = j := by
      intro J hJ
      simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and] at hJ
      obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hJ)
      simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ]
      exact ⟨T, hTc, fun t ht => by simpa using hT ht⟩
    have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h3 : ∑ T ∈ Finset.powersetCard (l + 1) (Finset.univ : Finset (Fin M)),
        (Finset.univ.filter fun J : Fin M → Fin M => ∀ t ∈ T, J t = j).card =
        M.choose (l + 1) * M ^ (M - (l + 1)) := by
      rw [Finset.sum_congr rfl fun T hT => by
        rw [card_pinned, (Finset.mem_powersetCard.1 hT).2], Finset.sum_const,
        Finset.card_powersetCard]
      simp
    rw [h3] at h2
    rcases lt_or_ge M (l + 1) with hlt | hge
    · rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at h2
      have : ((Finset.univ.filter fun J : Fin M → Fin M => j ∈ RR J l).card : ℝ) ≤ 0 := by
        exact_mod_cast h2
      exact this.trans (by positivity)
    · calc ((Finset.univ.filter fun J : Fin M → Fin M => j ∈ RR J l).card : ℝ)
          ≤ (M.choose (l + 1) : ℝ) * (M : ℝ) ^ (M - (l + 1)) := by exact_mod_cast h2
        _ ≤ (M : ℝ) ^ (l + 1) / (l + 1)! * (M : ℝ) ^ (M - (l + 1)) := by
            gcongr; exact Nat.choose_le_pow_div (α := ℝ) _ _
        _ = _ := by
            rw [div_mul_eq_mul_div, ← pow_add, Nat.add_sub_cancel' hge]
  have h4 : ∀ J : Fin M → Fin M, ((RR J l).card : ℝ) = ∑ j, if j ∈ RR J l then (1 : ℝ) else 0 := by
    intro J; simp
  simp only [h4]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ _j : Fin M, (M : ℝ) ^ M / (l + 1)! := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_boole]
        exact h1 j
    _ = _ := by simp

/-- Averaging a power of the size of `RR J l`. -/
theorem sum_rpow_RR [NeZero M] {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (l : ℕ) :
    ∑ J : Fin M → Fin M, (2 * ((RR J l).card : ℝ) / M) ^ s ≤
      2 * (2 / ((l + 1)! : ℝ)) ^ s * (M : ℝ) ^ M := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hf : (0 : ℝ) < (l + 1)! := by exact_mod_cast Nat.factorial_pos _
  set θ : ℝ := 2 / ((l + 1)! : ℝ) with hθ
  have hθ0 : 0 < θ := by positivity
  have h1 : ∀ x : ℝ, 0 ≤ x → x ^ s ≤ θ ^ s * (1 + x / θ) := by
    intro x hx
    have h2 : x ^ s = θ ^ s * (x / θ) ^ s := by
      rw [← Real.mul_rpow hθ0.le (by positivity), mul_div_cancel₀ _ hθ0.ne']
    rw [h2]
    gcongr
    have hy : 0 ≤ x / θ := by positivity
    rcases le_total (x / θ) 1 with h | h
    · linarith [Real.rpow_le_one hy h hs0.le]
    · have := Real.rpow_le_rpow_of_exponent_le h hs1
      rw [Real.rpow_one] at this
      linarith
  calc _ ≤ ∑ J : Fin M → Fin M, θ ^ s * (1 + 2 * ((RR J l).card : ℝ) / M / θ) :=
        Finset.sum_le_sum fun J _ => h1 _ (by positivity)
    _ = θ ^ s * ((M : ℝ) ^ M + 2 / M / θ * ∑ J : Fin M → Fin M, ((RR J l).card : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum]
        congr 2
        · simp
        · exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ θ ^ s * ((M : ℝ) ^ M + 2 / M / θ * (M * ((M : ℝ) ^ M / (l + 1)!))) := by
        gcongr; exact sum_card_RR l
    _ = _ := by rw [hθ]; field_simp; ring

theorem card_missing [NeZero M] (j : Fin M) :
    ((Finset.univ.filter fun J : Fin M → Fin M => j ∉ Finset.univ.image J).card : ℝ) ≤
      (M : ℝ) ^ M / 2 := by
  classical
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h : (Finset.univ.filter fun J : Fin M → Fin M => j ∉ Finset.univ.image J) =
      Fintype.piFinset fun _ => {j}ᶜ := by
    ext J; simp
  rw [h, Fintype.card_piFinset]
  simp only [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Finset.prod_const,
    Finset.card_univ]
  have h1 := Real.one_sub_div_pow_le_exp_neg (n := M) (t := 1) hM1
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  push_cast [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne M))]
  calc ((M : ℝ) - 1) ^ M = (M : ℝ) ^ M * (1 - 1 / M) ^ M := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (M : ℝ) ^ M * (1 / 2) := by gcongr; exact h1.trans h2
    _ = _ := by ring

theorem series_bound {p s A : ℝ} (hs0 : 0 < s) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, ∑ l ∈ Finset.range M,
      (2 : ℝ) ^ (((l : ℝ) + 1) * p) * (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) ≤ C := by
  set B : ℝ := 2 * 2 ^ (p / s) with hB
  have hB0 : 0 < B := by positivity
  set r : ℝ := (1 / 2) ^ s with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs0
  set D : ℝ := A * 2 * (2 * Real.exp B) ^ s with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨∑' l : ℕ, D * r ^ l, tsum_nonneg fun l => by positivity, fun M => ?_⟩
  have hsum : Summable fun l : ℕ => D * r ^ l :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left D
  refine le_trans (Finset.sum_le_sum fun l _ => ?_)
    (hsum.sum_le_tsum (Finset.range M) fun l _ => by positivity)
  have hf : (0 : ℝ) < (l + 1)! := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp (x := B) hB0.le (l + 1)
  have h2 : (2 : ℝ) ^ (((l : ℝ) + 1) * p) = (((2 : ℝ) ^ (p / s)) ^ (l + 1)) ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; push_cast; field_simp
  have h3 : ((2 : ℝ) ^ (p / s)) ^ (l + 1) * (2 / ((l + 1)! : ℝ)) ≤
      (2 * Real.exp B) * (1 / 2) ^ l := by
    have e : ((2 : ℝ) ^ (p / s)) ^ (l + 1) = B ^ (l + 1) * (1 / 2) ^ (l + 1) := by
      rw [← mul_pow, hB]; congr 1; ring
    calc _ = 2 * (B ^ (l + 1) / (l + 1)!) * (1 / 2) ^ (l + 1) := by rw [e]; ring
      _ ≤ 2 * Real.exp B * (1 / 2) ^ l := by
          gcongr ?_ * ?_
          · gcongr
          · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ l)
  calc _ = A * 2 * (((2 : ℝ) ^ (p / s)) ^ (l + 1) * (2 / ((l + 1)! : ℝ))) ^ s := by
        rw [h2, Real.mul_rpow (by positivity) (by positivity)]; ring
    _ ≤ A * 2 * ((2 * Real.exp B) * (1 / 2) ^ l) ^ s := by gcongr
    _ = D * r ^ l := by
        rw [Real.mul_rpow (by positivity) (by positivity), hD, hr, ← Real.rpow_natCast,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          mul_comm s]
        ring

end count

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

section finite
variable {M : ℕ}

/-- Averaging over all permutations. -/
theorem NN_perm [NeZero M] {p s A : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hA : 0 ≤ A)
    (hcot : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    {lam : Fin M → Measure X} [∀ i, IsProbabilityMeasure (lam i)] (h : ∀ i, Sym (lam i))
    (R : Finset (Fin M)) :
    ∑ σ : Equiv.Perm (Fin M), NN p lam (R.map σ.toEmbedding) ≤
      (M ! : ℝ≥0∞) * (ENNReal.ofReal (A * (2 * (R.card : ℝ) / M) ^ s) *
        NN p lam Finset.univ) := by
  classical
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos R.card with hr | hr
  · rw [Finset.card_eq_zero] at hr
    subst hr
    simp [NN, ENNReal.zero_rpow_of_pos hp0]
  set r := R.card with hrdef
  have hrM : r ≤ M := by simpa using Finset.card_le_univ R
  set m := M / r with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff hr).2 hrM
  have hmr : m * r ≤ M := Nat.div_mul_le_self M r
  have hcard : Fintype.card (Fin m × Fin r) ≤ Fintype.card (Fin M) := by simpa using hmr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let Q : Fin m → Finset (Fin M) := fun k => Finset.univ.image fun j : Fin r => e (k, j)
  have hQc : ∀ k, (Q k).card = r := by
    intro k
    simp only [Q]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab; simpa using e.injective hab
  have hQd : Pairwise fun k l => Disjoint (Q k) (Q l) := by
    intro k l hkl
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Q, Finset.mem_image, Finset.mem_univ, true_and] at hi hi'
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, hb⟩ := hi'
    exact hkl (congrArg Prod.fst (e.injective hb)).symm
  have hσ : ∀ k, ∃ σ : Equiv.Perm (Fin M), R.map σ.toEmbedding = Q k := by
    intro k
    let e' : {x // x ∈ R} ≃ {x // x ∈ Q k} := Finset.equivOfCardEq (by rw [hQc k])
    refine ⟨e'.extendSubtype, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      exact e'.extendSubtype_mem a ha
    · rw [Finset.card_map, hQc k]
  have hsame : ∀ k, ∑ σ : Equiv.Perm (Fin M), NN p lam ((Q k).map σ.toEmbedding) =
      ∑ σ : Equiv.Perm (Fin M), NN p lam (R.map σ.toEmbedding) := by
    intro k
    obtain ⟨τ, hτ⟩ := hσ k
    rw [← Equiv.sum_comp (Equiv.mulRight τ)
      (fun σ : Equiv.Perm (Fin M) => NN p lam (R.map σ.toEmbedding))]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hτ, Finset.map_map]
    rfl
  set S := ∑ σ : Equiv.Perm (Fin M), NN p lam (R.map σ.toEmbedding) with hS
  have hmain : (m : ℝ≥0∞) * S ≤
      (M ! : ℝ≥0∞) * (ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) * NN p lam Finset.univ) := by
    calc (m : ℝ≥0∞) * S = ∑ k : Fin m, ∑ σ : Equiv.Perm (Fin M),
          NN p lam ((Q k).map σ.toEmbedding) := by simp [hsame]
      _ = ∑ σ : Equiv.Perm (Fin M), ∑ k : Fin m, NN p lam ((Q k).map σ.toEmbedding) :=
          Finset.sum_comm
      _ ≤ ∑ _σ : Equiv.Perm (Fin M),
          ENNReal.ofReal (A * (m : ℝ) ^ (1 - s)) * NN p lam Finset.univ := by
          refine Finset.sum_le_sum fun σ _ => NN_disjoint hp hA (hcot m) h _ ?_
          intro k l hkl
          exact (Finset.disjoint_map _).2 (hQd hkl)
      _ = _ := by simp [Fintype.card_perm]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM0
  have hreal : A * (m : ℝ) ^ (1 - s) ≤ m * (A * (2 * (r : ℝ) / M) ^ s) := by
    have h1 : 1 / (m : ℝ) ≤ 2 * (r : ℝ) / M := by
      rw [div_le_div_iff₀ hmR hMR]
      have h2 : M < (m + 1) * r := by
        rw [hm]
        have h5 := Nat.div_add_mod M r
        have h6 := Nat.mod_lt M hr
        nlinarith
      have h3 : (M : ℝ) < ((m : ℝ) + 1) * r := by exact_mod_cast h2
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    calc A * (m : ℝ) ^ (1 - s) = m * (A * (1 / (m : ℝ)) ^ s) := by
          rw [Real.rpow_sub hmR, Real.rpow_one, one_div, Real.inv_rpow hmR.le]; ring
      _ ≤ _ := by gcongr
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hm0 hmt]
  refine hmain.trans ?_
  calc _ ≤ (M ! : ℝ≥0∞) * (ENNReal.ofReal (m * (A * (2 * (r : ℝ) / M) ^ s)) *
        NN p lam Finset.univ) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul hmR.le, ENNReal.ofReal_natCast]; ring

/-- The average of one layer. -/
theorem layer_avg [NeZero M] {p s A : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (hcot : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    {lam : Fin M → Measure X} [∀ i, IsProbabilityMeasure (lam i)] (h : ∀ i, Sym (lam i))
    (l : ℕ) :
    ∑ J : Fin M → Fin M, NN p lam (RR J l) ≤
      (M : ℝ≥0∞) ^ M * (ENNReal.ofReal (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) *
        NN p lam Finset.univ) := by
  have hinv : ∀ σ : Equiv.Perm (Fin M), ∑ J : Fin M → Fin M, NN p lam (RR J l) =
      ∑ J : Fin M → Fin M, NN p lam ((RR J l).map σ.toEmbedding) := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin M)) σ)]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← RR_perm]
    rfl
  have hfac0 : (M ! : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero M
  have hfact : (M ! : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hfac0 hfact]
  calc (M ! : ℝ≥0∞) * ∑ J : Fin M → Fin M, NN p lam (RR J l)
      = ∑ σ : Equiv.Perm (Fin M), ∑ J : Fin M → Fin M,
          NN p lam ((RR J l).map σ.toEmbedding) := by
        rw [← Finset.sum_congr rfl fun σ _ => hinv σ]
        simp [Fintype.card_perm]
    _ = ∑ J : Fin M → Fin M, ∑ σ : Equiv.Perm (Fin M),
          NN p lam ((RR J l).map σ.toEmbedding) := Finset.sum_comm
    _ ≤ ∑ J : Fin M → Fin M, (M ! : ℝ≥0∞) *
          (ENNReal.ofReal (A * (2 * ((RR J l).card : ℝ) / M) ^ s) * NN p lam Finset.univ) :=
        Finset.sum_le_sum fun J _ => NN_perm hp hs0 hA hcot h _
    _ = (M ! : ℝ≥0∞) * (ENNReal.ofReal (A * ∑ J : Fin M → Fin M,
          (2 * ((RR J l).card : ℝ) / M) ^ s) * NN p lam Finset.univ) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    _ ≤ (M ! : ℝ≥0∞) * (ENNReal.ofReal (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s * (M : ℝ) ^ M)) *
          NN p lam Finset.univ) := by
        gcongr; exact sum_rpow_RR hs0 hs1 l
    _ = _ := by
        rw [← mul_assoc A, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_natCast]
        ring

/-- Upper bound for the independent copies drawn from the average law. -/
theorem iid_le [NeZero M] {p s A C : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (hcot : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    (hC : ∑ l ∈ Finset.range M,
      (2 : ℝ) ^ (((l : ℝ) + 1) * p) * (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) ≤ C)
    {lam : Fin M → Measure X} [∀ i, IsProbabilityMeasure (lam i)] (h : ∀ i, Sym (lam i)) :
    ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun _ : Fin M => avg lam) ≤
      ENNReal.ofReal C * NN p lam Finset.univ := by
  have hJ : ∀ J : Fin M → Fin M, ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun i => lam (J i)) ≤
      ∑ l ∈ Finset.range M, (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) * NN p lam (RR J l) := by
    intro J
    have hpt : ∀ a : Fin M → X, ‖∑ i, a i‖ₑ ^ p ≤ ∑ l ∈ Finset.range M,
        (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) *
          ‖∑ t ∈ Finset.univ.filter (fun t => rk J t = l), a t‖ₑ ^ p := by
      intro a
      refine le_trans (le_of_eq ?_) (enorm_sum_layers hp M _)
      rw [Finset.sum_fiberwise_of_maps_to]
      intro t _
      exact Finset.mem_range.2 (rk_lt J t)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [lintegral_const_mul _ (by fun_prop), layer_law lam J _ (rk_injOn J l)]
    gcongr
    exact NN_mono hp h (image_rk J l)
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [lintegral_pi_avg (fun _ : Fin M => lam)]
  simp only [Fintype.card_fin]
  calc _ ≤ ((M : ℝ≥0∞)⁻¹) ^ M * ∑ J : Fin M → Fin M, ∑ l ∈ Finset.range M,
        (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) * NN p lam (RR J l) := by
        gcongr with J; exact hJ J
    _ = ((M : ℝ≥0∞)⁻¹) ^ M * ∑ l ∈ Finset.range M, (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) *
        ∑ J : Fin M → Fin M, NN p lam (RR J l) := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ((M : ℝ≥0∞)⁻¹) ^ M * ∑ l ∈ Finset.range M, (2 : ℝ≥0∞) ^ (((l : ℝ) + 1) * p) *
        ((M : ℝ≥0∞) ^ M * (ENNReal.ofReal (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) *
        NN p lam Finset.univ)) := by
        gcongr with l; exact layer_avg hp hs0 hs1 hA hcot h l
    _ = (((M : ℝ≥0∞)⁻¹) ^ M * (M : ℝ≥0∞) ^ M) * ((∑ l ∈ Finset.range M,
        ENNReal.ofReal ((2 : ℝ) ^ (((l : ℝ) + 1) * p) *
          (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)))) * NN p lam Finset.univ) := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [ENNReal.ofReal_mul (p := (2 : ℝ) ^ (((l : ℝ) + 1) * p)) (by positivity),
          ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring
    _ ≤ _ := by
        rw [← mul_pow, ENNReal.inv_mul_cancel hM0 (ENNReal.natCast_ne_top _), one_pow, one_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        gcongr

/-- Lower bound for the independent copies drawn from the average law. -/
theorem le_iid [NeZero M] {p : ℝ} (hp : 1 ≤ p)
    {lam : Fin M → Measure X} [∀ i, IsProbabilityMeasure (lam i)] (h : ∀ i, Sym (lam i)) :
    NN p lam Finset.univ ≤
      2 ^ p * ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun _ : Fin M => avg lam) := by
  classical
  have hp0 : 0 < p := by linarith
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hJ : ∀ J : Fin M → Fin M, NN p lam (Finset.univ.image J) ≤
      ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun i => lam (J i)) := by
    intro J
    obtain ⟨L, -, hL, hLi⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := J)
      (Set.univ) (Finset.univ.image J) (by intro x hx; simpa using hx)
    rw [← hLi, ← layer_law lam J L hL]
    exact NN_mono hp (fun i => h (J i)) (Finset.subset_univ L)
  have hpt : ∀ a : Fin M → X, ‖∑ i, a i‖ₑ ^ p ≤ 2 ^ p * (((M : ℝ≥0∞)⁻¹) ^ M *
      ∑ J : Fin M → Fin M, ‖∑ j ∈ Finset.univ.image J, a j‖ₑ ^ p) := by
    intro a
    set n : ℝ := (M : ℝ) ^ M with hn
    have hn0 : 0 < n := by positivity
    let w : Fin M → ℝ := fun j =>
      ((Finset.univ.filter fun J : Fin M → Fin M => j ∈ Finset.univ.image J).card : ℝ)
    have hcardJ : ((Finset.univ : Finset (Fin M → Fin M)).card : ℝ) = n := by simp [hn]
    have hw : ∀ j, n / 2 ≤ w j := by
      intro j
      have h1 := card_missing j
      have h2 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin M → Fin M))) (fun J => j ∈ Finset.univ.image J)
      have h3 : w j + ((Finset.univ.filter fun J : Fin M → Fin M =>
          j ∉ Finset.univ.image J).card : ℝ) = n := by
        rw [← hcardJ, ← h2]; push_cast; rfl
      linarith
    -- the weights do not depend on `j`
    have hwc : ∀ i j, w i = w j := by
      intro i j
      simp only [w]
      congr 1
      refine Finset.card_bij' (fun J _ => Equiv.swap i j ∘ J) (fun J _ => Equiv.swap i j ∘ J)
        ?_ ?_ ?_ ?_
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hJ ⊢
        obtain ⟨t, ht⟩ := hJ
        exact ⟨t, by simp [ht]⟩
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hJ ⊢
        obtain ⟨t, ht⟩ := hJ
        exact ⟨t, by simp [ht]⟩
      · intro J _; funext t; simp
      · intro J _; funext t; simp
    let i₀ : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
    have hsum : ∑ J : Fin M → Fin M, ∑ j ∈ Finset.univ.image J, a j = w i₀ • ∑ i, a i := by
      have h1 : ∀ J : Fin M → Fin M, ∑ j ∈ Finset.univ.image J, a j =
          ∑ j, if j ∈ Finset.univ.image J then a j else 0 := by
        intro J; rw [Finset.sum_ite_mem, Finset.univ_inter]
      simp only [h1]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, hwc i₀ j, ← Nat.cast_smul_eq_nsmul ℝ]
    have hnorm : ‖∑ i, a i‖ ≤ 2 * ∑ J : Fin M → Fin M, 1 / n *
        ‖∑ j ∈ Finset.univ.image J, a j‖ := by
      have h1 : w i₀ * ‖∑ i, a i‖ ≤ ∑ J : Fin M → Fin M, ‖∑ j ∈ Finset.univ.image J, a j‖ := by
        calc _ = ‖w i₀ • ∑ i, a i‖ := by
              rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ _ := by rw [← hsum]; exact norm_sum_le _ _
      have h2 : n / 2 * ‖∑ i, a i‖ ≤ w i₀ * ‖∑ i, a i‖ := by
        gcongr; exact hw i₀
      rw [← Finset.mul_sum]
      calc ‖∑ i, a i‖ = 2 * (1 / n * (n / 2 * ‖∑ i, a i‖)) := by field_simp
        _ ≤ _ := by gcongr; exact h2.trans h1
    have hreal : ‖∑ i, a i‖ ^ p ≤ 2 ^ p * ∑ J : Fin M → Fin M, 1 / n *
        ‖∑ j ∈ Finset.univ.image J, a j‖ ^ p := by
      have h1 := Real.rpow_arith_mean_le_arith_mean_rpow
        (Finset.univ : Finset (Fin M → Fin M)) (fun _ => 1 / n)
        (fun J => ‖∑ j ∈ Finset.univ.image J, a j‖) (fun _ _ => by positivity)
        (by rw [Finset.sum_const, nsmul_eq_mul, hcardJ]; field_simp)
        (fun _ _ => norm_nonneg _) hp
      calc _ ≤ (2 * ∑ J : Fin M → Fin M, 1 / n * ‖∑ j ∈ Finset.univ.image J, a j‖) ^ p := by
            gcongr
        _ = 2 ^ p * (∑ J : Fin M → Fin M, 1 / n * ‖∑ j ∈ Finset.univ.image J, a j‖) ^ p :=
            Real.mul_rpow (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
        _ ≤ _ := by gcongr
    have h5 := ENNReal.ofReal_le_ofReal hreal
    rw [← enorm_rpow_eq hp0.le, ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum,
      ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_rpow_of_pos (by norm_num)] at h5
    refine h5.trans (le_of_eq ?_)
    simp only [enorm_rpow_eq hp0.le, ENNReal.ofReal_ofNat]
    congr 2
    rw [one_div, ENNReal.ofReal_inv_of_pos hn0, hn, ENNReal.ofReal_pow hM.le,
      ENNReal.ofReal_natCast, ENNReal.inv_pow]
  rw [lintegral_pi_avg (fun _ : Fin M => lam)]
  simp only [Fintype.card_fin]
  calc NN p lam Finset.univ ≤ ∫⁻ a, 2 ^ p * (((M : ℝ≥0∞)⁻¹) ^ M *
      ∑ J : Fin M → Fin M, ‖∑ j ∈ Finset.univ.image J, a j‖ₑ ^ p) ∂Measure.pi lam :=
        lintegral_mono hpt
    _ = 2 ^ p * (((M : ℝ≥0∞)⁻¹) ^ M *
      ∑ J : Fin M → Fin M, NN p lam (Finset.univ.image J)) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_finsetSum _ (fun _ _ => by fun_prop)]
        rfl
    _ ≤ _ := by gcongr with J; exact hJ J

/-- The comparison for finite families of symmetric laws. -/
theorem finite_sym {p s A C : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (hcot : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    (hC : ∀ M : ℕ, ∑ l ∈ Finset.range M,
      (2 : ℝ) ^ (((l : ℝ) + 1) * p) * (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) ≤ C)
    [NeZero M] {kap lam : Fin M → Measure X}
    [∀ i, IsProbabilityMeasure (kap i)] [∀ i, IsProbabilityMeasure (lam i)]
    (hk : ∀ i, Sym (kap i)) (hl : ∀ i, Sym (lam i))
    (hdom : ∀ A, MeasurableSet A → (0 : X) ∉ A → ∑ i, kap i A ≤ ∑ i, lam i A) :
    NN p kap Finset.univ ≤ 2 ^ p * ENNReal.ofReal C * NN p lam Finset.univ := by
  have hsym : ∀ (rho : Fin M → Measure X), (∀ i, Sym (rho i)) → Sym (avg rho) := by
    intro rho h
    unfold Sym avg
    rw [Measure.map_smul, ← Measure.mapₗ_apply_of_measurable measurable_neg, map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_neg]
    rw [Finset.sum_congr rfl fun i _ => h i]
  have h1 := iid_mono' hp (hsym kap hk) (hsym lam hl) (fun A hA h0 => by
    simp only [avg, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (hdom A hA h0)) M
  calc _ ≤ 2 ^ p * ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi (fun _ : Fin M => avg kap) := le_iid hp hk
    _ ≤ 2 ^ p * (ENNReal.ofReal C * NN p lam Finset.univ) := by
        gcongr
        exact h1.trans (iid_le hp hs0 hs1 hA hcot (hC M) hl)
    _ = _ := by rw [mul_assoc]

end finite

end partD

/-! ### Symmetrization and infinite families -/

section partE

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X]

theorem enorm_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp : 1 ≤ p) {f : Ω → X} (hf : AEStronglyMeasurable f P) :
    ‖∫ ω, f ω ∂P‖ₑ ^ p ≤ ∫⁻ ω, ‖f ω‖ₑ ^ p ∂P := by
  have hp0 : 0 < p := by linarith
  have h1 : eLpNorm f 1 P ≤ eLpNorm f (ENNReal.ofReal p) P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp) hf
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by simpa using hp0) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le] at h1
  calc _ ≤ ((∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) ^ (1 / p)) ^ p := by
        gcongr; exact (enorm_integral_le_lintegral_enorm f).trans h1
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

variable [BorelSpace X] [SecondCountableTopology X]

/-- Adding an independent variable and Jensen. -/
theorem indep_jensen [CompleteSpace X] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {U W : Ω → X} (hU : Measurable U) (hW : Measurable W)
    (hWi : Integrable W P) (h : IndepFun U W P) :
    ∫⁻ ω, ‖U ω + ∫ ω', W ω' ∂P‖ₑ ^ p ∂P ≤ ∫⁻ ω, ‖U ω + W ω‖ₑ ^ p ∂P := by
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hW.aemeasurable).1 h
  have hpU : IsProbabilityMeasure (P.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  have hpW : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have h2 : ∫⁻ ω, ‖U ω + W ω‖ₑ ^ p ∂P = ∫⁻ u, ∫⁻ ω, ‖u + W ω‖ₑ ^ p ∂P ∂(P.map U) := by
    have h3 : ∫⁻ q : X × X, ‖q.1 + q.2‖ₑ ^ p ∂(P.map fun ω => (U ω, W ω)) =
        ∫⁻ ω, ‖U ω + W ω‖ₑ ^ p ∂P := lintegral_map (by fun_prop) (by fun_prop)
    rw [← h3, h1, lintegral_prod _ (by fun_prop)]
    refine lintegral_congr fun u => ?_
    rw [lintegral_map (by fun_prop) hW]
  rw [h2, ← lintegral_map (f := fun u => ‖u + ∫ ω', W ω' ∂P‖ₑ ^ p) (by fun_prop) hU]
  refine lintegral_mono fun u => ?_
  have h4 : u + ∫ ω', W ω' ∂P = ∫ ω', (u + W ω') ∂P := by
    rw [integral_add (integrable_const u) hWi]; simp
  simp only [h4]
  exact enorm_integral_rpow_le hp (by fun_prop)

/-- The symmetrised law. -/
noncomputable def symm (ρ : Measure X) : Measure X := avg fun b : Bool => ρ.map fun x => sign b • x

instance (ρ : Measure X) [IsProbabilityMeasure ρ] (b : Bool) :
    IsProbabilityMeasure (ρ.map fun x => sign b • x) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance (ρ : Measure X) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (symm ρ) := by
  unfold symm; infer_instance

theorem symm_sym (ρ : Measure X) : Sym (symm ρ) := by
  unfold Sym symm avg
  rw [Measure.map_smul]
  congr 1
  simp only [Fintype.sum_bool]
  rw [Measure.map_add _ _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), add_comm]
  congr 2 <;> funext x <;> simp [sign]

theorem symm_apply (ρ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    symm ρ A = 2⁻¹ * (ρ A + ρ ((fun x => -x) ⁻¹' A)) := by
  simp only [symm, avg, Measure.smul_apply, Fintype.sum_bool, Measure.add_apply, smul_eq_mul,
    Fintype.card_bool]
  rw [Measure.map_apply (by fun_prop) hA, Measure.map_apply (by fun_prop) hA]
  simp [sign]

/-- The mean over signs of `‖∑ ε i a i‖ ^ p` in `[0, ∞]`. -/
noncomputable def FF (p : ℝ) {N : ℕ} (a : Fin N → X) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) ^ N * ∑ ε : Fin N → Bool, ‖∑ i, sign (ε i) • a i‖ₑ ^ p

theorem FF_measurable (p : ℝ) {N : ℕ} : Measurable (FF p : (Fin N → X) → ℝ≥0∞) := by
  unfold FF; fun_prop

theorem NN_symm (p : ℝ) {N : ℕ} (rho : Fin N → Measure X) [∀ i, IsProbabilityMeasure (rho i)] :
    NN p (fun i => symm (rho i)) Finset.univ = ∫⁻ a, FF p a ∂Measure.pi rho := by
  unfold NN symm FF
  rw [lintegral_pi_avg (fun i b => (rho i).map fun x => sign b • x),
    lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat]
  congr 1
  refine Finset.sum_congr rfl fun ε _ => ?_
  have h := Measure.pi_map_pi (μ := rho) (f := fun i x => sign (ε i) • x)
    (fun i => by fun_prop)
  rw [← h, lintegral_map (by fun_prop) (by fun_prop)]

/-- Changing signs of independent centred summands costs at most a factor `2 ^ p`. -/
theorem sign_change [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (rho : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (rho i)] (hi : ∀ i, Integrable (fun x => x) (rho i))
    (h0 : ∀ i, ∫ x, x ∂(rho i) = 0) (ε ε' : Fin N → Bool) :
    ∫⁻ a, ‖∑ i, sign (ε' i) • a i‖ₑ ^ p ∂Measure.pi rho ≤
      2 ^ p * ∫⁻ a, ‖∑ i, sign (ε i) • a i‖ₑ ^ p ∂Measure.pi rho := by
  classical
  let P := Measure.pi rho
  have hind : iIndepFun (fun i (a : Fin N → X) => sign (ε i) • a i) P :=
    iIndepFun_pi (X := fun i x => sign (ε i) • x) (fun i => by fun_prop)
  let S : Finset (Fin N) := Finset.univ.filter fun i => ε i = ε' i
  let U : Finset (Fin N) → (Fin N → X) → X := fun T a => ∑ i ∈ T, sign (ε i) • a i
  have hint : ∀ i, Integrable (fun a : Fin N → X => sign (ε i) • a i) P := by
    intro i
    refine Integrable.smul _ ?_
    exact (measurePreserving_eval rho i).integrable_comp_of_integrable (hi i)
  have hmean : ∀ T, ∫ a, U T a ∂P = 0 := by
    intro T
    simp only [U]
    rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_smul]
    have : ∫ a : Fin N → X, a i ∂P = ∫ x, x ∂(rho i) := by
      have := (measurePreserving_eval rho i).map_eq
      rw [← this, integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)]
    rw [this, h0, smul_zero]
  have hUm : ∀ T, Measurable (U T) := fun T => by simp only [U]; fun_prop
  have hpart : ∀ T : Finset (Fin N), ∫⁻ a, ‖U T a‖ₑ ^ p ∂P ≤
      ∫⁻ a, ‖∑ i, sign (ε i) • a i‖ₑ ^ p ∂P := by
    intro T
    have h1 : IndepFun (U T) (U Tᶜ) P := by
      have := hind.indepFun_finset T Tᶜ disjoint_compl_right (fun i => by fun_prop)
      have hm1 : Measurable fun c : T → X => ∑ i, c i := by fun_prop
      have hm2 : Measurable fun c : (Tᶜ : Finset _) → X => ∑ i, c i := by fun_prop
      have h2 := this.comp hm1 hm2
      convert h2 using 1
      · funext a; simp only [U, Function.comp]; rw [← Finset.sum_coe_sort T]
      · funext a; simp only [U, Function.comp]; rw [← Finset.sum_coe_sort Tᶜ]
    have h2 := indep_jensen hp (hUm T) (hUm Tᶜ) (integrable_finsetSum _ fun i _ => hint i) h1
    rw [hmean] at h2
    simp only [add_zero] at h2
    refine h2.trans (le_of_eq (lintegral_congr fun a => ?_))
    simp only [U]; rw [Finset.sum_add_sum_compl]
  have hpt : ∀ a : Fin N → X, ‖∑ i, sign (ε' i) • a i‖ₑ ^ p ≤
      2 ^ (p - 1) * (‖U S a‖ₑ ^ p + ‖U Sᶜ a‖ₑ ^ p) := by
    intro a
    have e : ∑ i, sign (ε' i) • a i = U S a - U Sᶜ a := by
      rw [← Finset.sum_add_sum_compl S, sub_eq_add_neg]
      simp only [U]
      rw [← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have : ¬ ε i = ε' i := by simpa [S] using hi
        revert this
        cases ε i <;> cases ε' i <;> simp [sign]
    rw [e]
    refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
    gcongr
    exact enorm_sub_le
  calc _ ≤ ∫⁻ a, 2 ^ (p - 1) * (‖U S a‖ₑ ^ p + ‖U Sᶜ a‖ₑ ^ p) ∂P := lintegral_mono hpt
    _ = 2 ^ (p - 1) * (∫⁻ a, ‖U S a‖ₑ ^ p ∂P + ∫⁻ a, ‖U Sᶜ a‖ₑ ^ p ∂P) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]
    _ ≤ 2 ^ (p - 1) * (∫⁻ a, ‖∑ i, sign (ε i) • a i‖ₑ ^ p ∂P +
          ∫⁻ a, ‖∑ i, sign (ε i) • a i‖ₑ ^ p ∂P) := by
        exact mul_le_mul' le_rfl (add_le_add (hpart _) (hpart _))
    _ = _ := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one 2]
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1; ring

theorem half_pow_card (N : ℕ) (c : ℝ≥0∞) :
    (2⁻¹ : ℝ≥0∞) ^ N * ∑ _ε : Fin N → Bool, c = c := by
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow, one_mul]

theorem symm_lower [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (rho : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (rho i)] (hi : ∀ i, Integrable (fun x => x) (rho i))
    (h0 : ∀ i, ∫ x, x ∂(rho i) = 0) :
    ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi rho ≤
      2 ^ p * NN p (fun i => symm (rho i)) Finset.univ := by
  rw [NN_symm]
  unfold FF
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  calc _ = (2⁻¹ : ℝ≥0∞) ^ N * ∑ _ε : Fin N → Bool, ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi rho :=
        (half_pow_card N _).symm
    _ ≤ (2⁻¹ : ℝ≥0∞) ^ N * ∑ ε : Fin N → Bool,
        2 ^ p * ∫⁻ a, ‖∑ i, sign (ε i) • a i‖ₑ ^ p ∂Measure.pi rho := by
        gcongr with ε
        simpa [sign_true] using sign_change hp rho hi h0 ε (fun _ => true)
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem symm_upper [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (rho : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (rho i)] (hi : ∀ i, Integrable (fun x => x) (rho i))
    (h0 : ∀ i, ∫ x, x ∂(rho i) = 0) :
    NN p (fun i => symm (rho i)) Finset.univ ≤
      2 ^ p * ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi rho := by
  rw [NN_symm]
  unfold FF
  rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  calc _ ≤ (2⁻¹ : ℝ≥0∞) ^ N * ∑ _ε : Fin N → Bool,
        2 ^ p * ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi rho := by
        gcongr with ε
        simpa [sign_true] using sign_change hp rho hi h0 (fun _ => true) ε
    _ = _ := half_pow_card N _

/-- The comparison inequality for symmetrised laws and one fixed number of terms. -/
def SymComp (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (p : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ (M : ℕ) [NeZero M] (kap lam : Fin M → Measure X)
    [∀ i, IsProbabilityMeasure (kap i)] [∀ i, IsProbabilityMeasure (lam i)],
    (∀ A, MeasurableSet A → (0 : X) ∉ A → ∑ i, kap i A ≤ ∑ i, lam i A) →
    NN p (fun i => symm (kap i)) Finset.univ ≤ K * NN p (fun i => symm (lam i)) Finset.univ

theorem symComp {p s A C : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (hcot : ∀ (m : ℕ) (y : Fin m → X), ∑ i, ‖y i‖ ^ p ≤ A * (m : ℝ) ^ (1 - s) * Phi p y)
    (hC : ∀ M : ℕ, ∑ l ∈ Finset.range M,
      (2 : ℝ) ^ (((l : ℝ) + 1) * p) * (A * (2 * (2 / ((l + 1)! : ℝ)) ^ s)) ≤ C) :
    SymComp X p (2 ^ p * ENNReal.ofReal C) := by
  intro M _ kap lam _ _ hdom
  refine finite_sym hp hs0 hs1 hA hcot hC (fun i => symm_sym _) (fun i => symm_sym _)
    fun B hB h0 => ?_
  simp only [symm_apply _ hB, ← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  · exact hdom B hB h0
  · exact hdom _ (measurable_neg hB) (by simpa using h0)

/-- Density of increasing partial sums of measures with respect to a dominated finite measure. -/
theorem density_exists {μ : Measure X} [IsFiniteMeasure μ] {lam : ℕ → Measure X}
    [∀ n, IsFiniteMeasure (lam n)]
    (h : ∀ A, MeasurableSet A → μ A ≤ ∑' n, lam n A) :
    ∃ G : ℕ → X → ℝ≥0∞, (∀ M, Measurable (G M)) ∧ (∀ M x, G M x ≤ 1) ∧
      (∀ M A, MeasurableSet A → ∫⁻ x in A, G M x ∂μ ≤ ∑ n ∈ Finset.range M, lam n A) ∧
      ∀ᵐ x ∂μ, Tendsto (fun M => G M x) atTop (𝓝 1) := by
  let f : ℕ → X → ℝ≥0∞ := fun n => (lam n).rnDeriv μ
  have hf : ∀ n, Measurable (f n) := fun n => Measure.measurable_rnDeriv _ _
  have hle : ∀ n A, ∫⁻ x in A, f n x ∂μ ≤ lam n A := fun n A => Measure.setLIntegral_rnDeriv_le A
  have hone : ∀ᵐ x ∂μ, 1 ≤ ∑' n, f n x := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun A hA _ => ?_
    have hsing : ∀ n, ∃ Z, MeasurableSet Z ∧ (lam n).singularPart μ Z = 0 ∧ μ Zᶜ = 0 := fun n =>
      Measure.mutuallySingular_singularPart (lam n) μ
    choose Z hZm hZ0 hZ1 using hsing
    set B : Set X := A ∩ ⋂ n, Z n with hB
    have hBm : MeasurableSet B := hA.inter (MeasurableSet.iInter hZm)
    have hnull : μ (⋂ n, Z n)ᶜ = 0 := by
      rw [Set.compl_iInter]; exact measure_iUnion_null hZ1
    have hAB : μ A = μ B := by
      refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
      calc μ A ≤ μ (B ∪ (⋂ n, Z n)ᶜ) := measure_mono fun x hx => by
            by_cases hx' : x ∈ ⋂ n, Z n
            · exact Or.inl ⟨hx, hx'⟩
            · exact Or.inr hx'
        _ ≤ μ B + 0 := by rw [← hnull]; exact measure_union_le _ _
        _ = _ := add_zero _
    have hlamB : ∀ n, lam n B = ∫⁻ x in B, f n x ∂μ := by
      intro n
      conv_lhs => rw [Measure.haveLebesgueDecomposition_add (lam n) μ]
      rw [Measure.add_apply, withDensity_apply _ hBm,
        measure_mono_null (Set.inter_subset_right.trans (Set.iInter_subset _ n)) (hZ0 n), zero_add]
    calc ∫⁻ _ in A, 1 ∂μ = μ A := by simp
      _ = μ B := hAB
      _ ≤ ∑' n, lam n B := h B hBm
      _ = ∫⁻ x in B, ∑' n, f n x ∂μ := by
          rw [lintegral_tsum fun n => (hf n).aemeasurable]
          exact tsum_congr hlamB
      _ ≤ _ := lintegral_mono_set Set.inter_subset_left
  refine ⟨fun M x => min 1 (∑ n ∈ Finset.range M, f n x), fun M => ?_, fun M x => min_le_left _ _,
    fun M A hA => ?_, ?_⟩
  · exact measurable_const.min (by fun_prop)
  · calc _ ≤ ∫⁻ x in A, ∑ n ∈ Finset.range M, f n x ∂μ := lintegral_mono fun x => min_le_right _ _
      _ = ∑ n ∈ Finset.range M, ∫⁻ x in A, f n x ∂μ :=
          lintegral_finsetSum _ fun n _ => hf n
      _ ≤ _ := Finset.sum_le_sum fun n _ => hle n A
  · filter_upwards [hone] with x hx
    have h1 : Tendsto (fun M => min 1 (∑ n ∈ Finset.range M, f n x)) atTop
        (𝓝 (min 1 (∑' n, f n x))) :=
      tendsto_const_nhds.min ENNReal.summable.hasSum.tendsto_sum_nat
    rwa [min_eq_left hx] at h1

/-- Thinning of a vector by a uniform variable. -/
noncomputable def thin (G : X → ℝ≥0∞) (q : X × ℝ) : X := if ENNReal.ofReal q.2 < G q.1 then q.1 else 0

theorem thin_measurable {G : X → ℝ≥0∞} (hG : Measurable G) : Measurable (thin G) := by
  unfold thin
  exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- The uniform law on `[0, 1)`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

theorem thin_law {G : X → ℝ≥0∞} (hG : Measurable G) (hG1 : ∀ x, G x ≤ 1) (ρ : Measure X)
    [IsProbabilityMeasure ρ] {A : Set X} (hA : MeasurableSet A) (h0 : (0 : X) ∉ A) :
    (ρ.prod unif).map (thin G) A = ∫⁻ x in A, G x ∂ρ := by
  rw [Measure.map_apply (thin_measurable hG) hA,
    Measure.prod_apply (thin_measurable hG hA), ← lintegral_indicator hA]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    have hne : G x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hG1 x)
    have e : Prod.mk x ⁻¹' (thin G ⁻¹' A) = {u : ℝ | ENNReal.ofReal u < G x} := by
      ext u
      simp only [Set.mem_preimage, thin, Set.mem_ofPred_eq]
      split_ifs with h
      · simp [h, hx]
      · simp [h, h0]
    have hms : MeasurableSet {u : ℝ | ENNReal.ofReal u < G x} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have e2 : {u : ℝ | ENNReal.ofReal u < G x} ∩ Set.Ico 0 1 = Set.Ico 0 (G x).toReal := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2 hne).1 h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1 hne).2 h2, h1, h2.trans_le ?_⟩
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hG1 x)
    rw [e, unif, Measure.restrict_apply hms, e2, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_toReal hne]
  · rw [Set.indicator_of_notMem hx]
    have e : Prod.mk x ⁻¹' (thin G ⁻¹' A) = ∅ := by
      ext u
      simp only [Set.mem_preimage, thin, Set.mem_empty_iff_false, iff_false]
      split_ifs <;> assumption
    rw [e, measure_empty]

theorem restrict_fsum {ι : Type*} (s : Finset ι) (m : ι → Measure X) (A : Set X) :
    (∑ i ∈ s, m i).restrict A = ∑ i ∈ s, (m i).restrict A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.restrict_add, ih]

/-- The comparison of a finite family with an infinite one. -/
theorem seq_sym {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞} (hK : SymComp X p K) {N : ℕ}
    (kap : Fin N → Measure X) (lam : ℕ → Measure X)
    [∀ i, IsProbabilityMeasure (kap i)] [∀ i, IsProbabilityMeasure (lam i)]
    (hdom : ∀ A, MeasurableSet A → (0 : X) ∉ A → ∑ i, kap i A ≤ ∑' n, lam n A) :
    NN p (fun i => symm (kap i)) Finset.univ ≤
      K * ⨆ M : ℕ, NN p (fun i : Fin M => symm (lam i)) Finset.univ := by
  classical
  have hp0 : 0 ≤ p := by linarith
  let μ : Measure X := (∑ i, kap i).restrict {0}ᶜ
  have hc : MeasurableSet ({0}ᶜ : Set X) := (measurableSet_singleton _).compl
  obtain ⟨G, hGm, hG1, hGle, hGlim⟩ := density_exists (μ := μ)
    (lam := fun n => (lam n).restrict {0}ᶜ) (fun A hA => by
      simp only [μ, Measure.restrict_apply hA, Measure.coe_finsetSum, Finset.sum_apply]
      exact hdom _ (hA.inter hc) (by simp))
  let Q : Measure (Fin N → X × ℝ) := Measure.pi fun i => (kap i).prod unif
  let kapM : ℕ → Fin N → Measure X := fun M i => ((kap i).prod unif).map (thin (G M))
  have hkapM : ∀ M i, IsProbabilityMeasure (kapM M i) := fun M i =>
    Measure.isProbabilityMeasure_map (thin_measurable (hGm M)).aemeasurable
  -- Fatou
  have hae : ∀ᵐ q ∂Q, ∀ i, ∀ᶠ M in atTop, thin (G M) (q i) = (q i).1 := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ r ∂((kap i).prod unif), ∀ᶠ M in atTop, thin (G M) r = r.1 := by
      have h2 : ∀ᵐ x ∂(kap i), x ≠ 0 → Tendsto (fun M => G M x) atTop (𝓝 1) := by
        have h3 : (kap i).restrict {0}ᶜ ≤ μ := by
          refine Measure.restrict_mono le_rfl ?_
          exact Finset.single_le_sum (f := kap) (fun _ _ => Measure.zero_le _) (Finset.mem_univ i)
        have h4 := (Measure.absolutelyContinuous_of_le h3).ae_le hGlim
        exact (ae_restrict_iff' hc).1 h4
      have h5 : ∀ᵐ v ∂unif, v < 1 := by
        unfold unif
        filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv using hv.2
      have h6 := Measure.quasiMeasurePreserving_fst (μ := kap i) (ν := unif) |>.ae h2
      have h7 := Measure.quasiMeasurePreserving_snd (μ := kap i) (ν := unif) |>.ae h5
      filter_upwards [h6, h7] with r hr hr'
      by_cases h0 : r.1 = 0
      · exact Eventually.of_forall fun M => by simp [thin, h0]
      · have h8 : ENNReal.ofReal r.2 < 1 := by
          rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hr'
        filter_upwards [(hr h0).eventually_const_lt h8] with M hM
        simp [thin, hM]
    exact (measurePreserving_eval (fun i => (kap i).prod unif) i).quasiMeasurePreserving.ae h1
  have hcomp : ∀ M, ∫⁻ q, FF p (fun i => thin (G M) (q i)) ∂Q =
      NN p (fun i => symm (kapM M i)) Finset.univ := by
    intro M
    have h := Measure.pi_map_pi (μ := fun i => (kap i).prod unif) (f := fun _ => thin (G M))
      (hμ := fun i => by have := hkapM M i; infer_instance)
      (fun i => (thin_measurable (hGm M)).aemeasurable)
    have hm : Measurable fun (q : Fin N → X × ℝ) i => thin (G M) (q i) :=
      measurable_pi_lambda _ fun i => (thin_measurable (hGm M)).comp (measurable_pi_apply i)
    rw [NN_symm]
    simp only [kapM]
    rw [← h, lintegral_map (FF_measurable p) hm]
  have hbase : NN p (fun i => symm (kap i)) Finset.univ = ∫⁻ q, FF p (fun i => (q i).1) ∂Q := by
    have hfst : ∀ i, ((kap i).prod unif).map Prod.fst = kap i := fun i => by simp
    have h := Measure.pi_map_pi (μ := fun i => (kap i).prod unif) (f := fun _ => Prod.fst)
      (hμ := fun i => by rw [hfst i]; infer_instance)
      (fun i => measurable_fst.aemeasurable)
    simp only [hfst] at h
    rw [NN_symm]
    conv_lhs => rw [← h]
    rw [lintegral_map (FF_measurable p) (by fun_prop)]
  have hfatou : NN p (fun i => symm (kap i)) Finset.univ ≤
      liminf (fun M => NN p (fun i => symm (kapM M i)) Finset.univ) atTop := by
    rw [hbase]
    simp only [← hcomp]
    refine le_trans ?_ (lintegral_liminf_le fun M => (FF_measurable p).comp
      (measurable_pi_lambda _ fun i => (thin_measurable (hGm M)).comp (measurable_pi_apply i)))
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with q hq
    have h1 : ∀ᶠ M in atTop, FF p (fun i => thin (G M) (q i)) = FF p (fun i => (q i).1) := by
      filter_upwards [eventually_all.2 hq] with M hM
      simp only [hM]
    rw [Tendsto.liminf_eq (tendsto_const_nhds.congr' (h1.mono fun M h => h.symm))]
  refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨M, hbM, hMN⟩ := (hb.and (eventually_ge_atTop (N + 1))).exists
  refine hbM.trans ?_
  have : NeZero M := ⟨by omega⟩
  -- extend the thinned family by zeros to `M` terms
  let kapE : Fin M → Measure X := fun j => if h : (j : ℕ) < N then kapM M ⟨j, h⟩ else Measure.dirac 0
  have hkapE : ∀ j, IsProbabilityMeasure (kapE j) := fun j => by
    simp only [kapE]; split_ifs <;> infer_instance
  let e : Fin N → Fin M := Fin.castLE (by omega)
  have hke : ∀ i, kapE (e i) = kapM M i := fun i => by simp [kapE, e]
  have hsumE : ∀ A, MeasurableSet A → (0 : X) ∉ A → ∑ j, kapE j A = ∑ i, kapM M i A := by
    intro A hA h0
    have hinj : Function.Injective e := Fin.castLE_injective _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
      Finset.sum_image hinj.injOn]
    · simp only [hke]
    · intro j _ hj
      have : ¬ (j : ℕ) < N := fun h => hj (Finset.mem_image.2 ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
      simp only [kapE, dif_neg this, Measure.dirac_apply' _ hA]
      simp [h0]
  have h1 := hK M kapE (fun i => lam i) (fun A hA h0 => by
    rw [hsumE A hA h0]
    simp only [kapM, thin_law (hGm M) (hG1 M) _ hA h0]
    have h2 : ∑ i, ∫⁻ x in A, G M x ∂(kap i) = ∫⁻ x in A, G M x ∂μ := by
      simp only [μ]
      rw [Measure.restrict_restrict hA, Set.inter_eq_left.2 (by
        intro x hx hx0; exact h0 (by simpa using hx0 ▸ hx)), restrict_fsum,
        lintegral_finsetSum_measure]
    rw [h2]
    refine (hGle M A hA).trans ?_
    rw [← Fin.sum_univ_eq_sum_range (fun n => (lam n).restrict {0}ᶜ A) M]
    exact Finset.sum_le_sum fun n _ => Measure.restrict_apply_le _ _)
  calc _ ≤ NN p (fun j => symm (kapE j)) Finset.univ := by
        have h3 := layer_law (p := p) (fun j => symm (kapE j)) e Finset.univ
          (Fin.castLE_injective _).injOn
        simp only [hke] at h3
        unfold NN at h3 ⊢
        rw [h3]
        exact NN_mono hp (fun j => symm_sym _) (Finset.subset_univ _)
    _ ≤ K * NN p (fun i : Fin M => symm (lam i)) Finset.univ := h1
    _ ≤ _ := by
        gcongr
        exact le_iSup (fun M : ℕ => NN p (fun i : Fin M => symm (lam i)) Finset.univ) M

end partE

/-! ### Random variables: finite cotype is sufficient -/

section partF

section separable
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem sum_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    {ξ : ℕ → Ω → X} (hm : ∀ n, Measurable (ξ n)) (h : iIndepFun ξ μ) (N : ℕ) :
    ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p ∂μ =
      ∫⁻ a, ‖∑ i, a i‖ₑ ^ p ∂Measure.pi fun i : Fin N => μ.map (ξ i) := by
  have h1 := h.precomp (g := fun i : Fin N => (i : ℕ)) Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin N => (hm i).aemeasurable)).1 h1
  have h3 : Measurable fun ω (i : Fin N) => ξ i ω := measurable_pi_lambda _ fun i => hm i
  rw [← h2, lintegral_map (by fun_prop) h3]
  refine lintegral_congr fun ω => ?_
  rw [Fin.sum_univ_eq_sum_range (fun n => ξ n ω) N]

/-- Partial sums, separable case. -/
theorem partial_sep [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p) {K : ℝ≥0∞} (hK : SymComp X p K)
    {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ξ : ℕ → Ω → X} {η : ℕ → Ω' → X}
    (hξm : ∀ n, Measurable (ξ n)) (hηm : ∀ n, Measurable (η n))
    (hξ : IndepCentered μ ξ) (hη : IndepCentered ν η) (hdom : AggregateDominated μ ν ξ η) (N : ℕ) :
    ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p ∂μ ≤
      2 ^ p * K * 2 ^ p * ⨆ M, ∫⁻ ω, ‖∑ n ∈ Finset.range M, η n ω‖ₑ ^ p ∂ν := by
  have hk : ∀ n, IsProbabilityMeasure (μ.map (ξ n)) := fun n =>
    Measure.isProbabilityMeasure_map (hξm n).aemeasurable
  have hl : ∀ n, IsProbabilityMeasure (ν.map (η n)) := fun n =>
    Measure.isProbabilityMeasure_map (hηm n).aemeasurable
  have hki : ∀ n, Integrable (fun x => x) (μ.map (ξ n)) := fun n =>
    (integrable_map_measure (by fun_prop) (hξm n).aemeasurable).2 (hξ.2 n).1
  have hli : ∀ n, Integrable (fun x => x) (ν.map (η n)) := fun n =>
    (integrable_map_measure (by fun_prop) (hηm n).aemeasurable).2 (hη.2 n).1
  have hk0 : ∀ n, ∫ x, x ∂(μ.map (ξ n)) = 0 := fun n => by
    rw [integral_map (hξm n).aemeasurable (by fun_prop)]; exact (hξ.2 n).2
  have hl0 : ∀ n, ∫ x, x ∂(ν.map (η n)) = 0 := fun n => by
    rw [integral_map (hηm n).aemeasurable (by fun_prop)]; exact (hη.2 n).2
  rw [sum_law hξm hξ.1]
  calc _ ≤ 2 ^ p * NN p (fun i : Fin N => symm (μ.map (ξ i))) Finset.univ :=
        symm_lower hp _ (fun i => hki i) (fun i => hk0 i)
    _ ≤ 2 ^ p * (K * ⨆ M : ℕ, NN p (fun i : Fin M => symm (ν.map (η i))) Finset.univ) := by
        gcongr
        refine seq_sym hp hK (fun i : Fin N => μ.map (ξ i)) (fun n => ν.map (η n))
          fun A hA h0 => ?_
        simp only [Measure.map_apply (hξm _) hA, Measure.map_apply (hηm _) hA]
        refine le_trans ?_ (hdom A hA h0)
        rw [Fin.sum_univ_eq_sum_range (fun n => μ (ξ n ⁻¹' A)) N]
        exact ENNReal.sum_le_tsum _
    _ ≤ 2 ^ p * (K * ⨆ M : ℕ, 2 ^ p * ∫⁻ ω, ‖∑ n ∈ Finset.range M, η n ω‖ₑ ^ p ∂ν) := by
        gcongr with M
        rw [sum_law hηm hη.1]
        exact symm_upper hp _ (fun i => hli i) (fun i => hl0 i)
    _ = _ := by rw [← ENNReal.mul_iSup]; ring

/-- Partial sums are controlled by the sum of an almost surely convergent series. -/
theorem partial_le_limit [CompleteSpace X] {p : ℝ} (hp : 1 ≤ p)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {η : ℕ → Ω → X}
    (hηm : ∀ n, Measurable (η n)) (hη : IndepCentered ν η) {T : Ω → X}
    (hT : ∀ᵐ ω ∂ν, Tendsto (fun N => ∑ n ∈ Finset.range N, η n ω) atTop (𝓝 (T ω))) (M : ℕ) :
    ∫⁻ ω, ‖∑ n ∈ Finset.range M, η n ω‖ₑ ^ p ∂ν ≤ 2 ^ p * ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  by_cases htop : ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν = ⊤
  · rw [htop, ENNReal.mul_top (by simp)]
    exact le_top
  have hTm : AEStronglyMeasurable T ν :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (Finset.measurable_fun_sum _ fun n _ => hηm n).aestronglyMeasurable) hT
  have hTL : MemLp T (ENNReal.ofReal p) ν := by
    refine ⟨hTm, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact lt_top_iff_ne_top.2 htop
  have hTi : Integrable T ν := hTL.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  let U : Ω → X := fun ω => ∑ n ∈ Finset.range M, η n ω
  let W : Ω → X := fun ω => limUnder atTop fun N => ∑ n ∈ Finset.range N, η (M + n) ω
  have hUm : Measurable U := Finset.measurable_fun_sum _ fun n _ => hηm n
  have hUi : Integrable U ν := integrable_finsetSum _ fun n _ => (hη.2 n).1
  have hWm : Measurable W := by
    refine (StronglyMeasurable.limUnder (l := atTop) fun N => ?_).measurable
    exact (Finset.measurable_fun_sum _ fun n _ => hηm _).stronglyMeasurable
  have hWae : ∀ᵐ ω ∂ν, U ω + W ω = T ω := by
    filter_upwards [hT] with ω hω
    have h1 := (tendsto_add_atTop_iff_nat M).2 hω
    have h2 : Tendsto (fun N => ∑ n ∈ Finset.range N, η (M + n) ω) atTop (𝓝 (T ω - U ω)) := by
      have h3 := h1.sub_const (U ω)
      refine h3.congr fun N => ?_
      rw [add_comm N M, Finset.sum_range_add]
      simp [U]
    simp only [W]
    rw [h2.limUnder_eq]; abel
  have hWi : Integrable W ν := by
    refine (hTi.sub hUi).congr ?_
    filter_upwards [hWae] with ω hω
    simp [← hω]
  have hind : IndepFun U W ν := by
    have h1 := indep_iSup_of_disjoint (m := fun n => MeasurableSpace.comap (η n) inferInstance)
      (fun n => (hηm n).comap_le) hη.1 (S := {n | n < M}) (T := {n | M ≤ n})
      (Set.disjoint_left.2 fun n hn hn' => by
        simp only [Set.mem_ofPred_eq] at hn hn'; omega)
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 ?_) ?_
    · rw [← measurable_iff_comap_le]
      refine (@StronglyMeasurable.limUnder _ _ _
        (⨆ n ∈ {n | M ≤ n}, MeasurableSpace.comap (η n) inferInstance) _ _ _ _ _ _ _
        fun N => ?_).measurable
      refine Measurable.stronglyMeasurable ?_
      refine Finset.measurable_fun_sum _ fun n _ => ?_
      refine measurable_iff_comap_le.2 ?_
      exact le_iSup₂_of_le (M + n) (by simp) le_rfl
    · rw [← measurable_iff_comap_le]
      refine Finset.measurable_fun_sum _ fun n hn => ?_
      refine measurable_iff_comap_le.2 ?_
      exact le_iSup₂_of_le n (by simpa using hn) le_rfl
  set c : X := ∫ ω, W ω ∂ν with hc
  have hTeq : ∫⁻ ω, ‖U ω + W ω‖ₑ ^ p ∂ν = ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν :=
    lintegral_congr_ae (hWae.mono fun ω h => by simp only [h])
  have hJ1 : ∫⁻ ω, ‖U ω + c‖ₑ ^ p ∂ν ≤ ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν := by
    rw [← hTeq]; exact indep_jensen hp hUm hWm hWi hind
  have hJ2 : ‖c‖ₑ ^ p ≤ ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν := by
    have h1 : ∫ ω, T ω ∂ν = c := by
      rw [← integral_congr_ae hWae, integral_add hUi hWi]
      have : ∫ ω, U ω ∂ν = 0 := by
        simp only [U]
        rw [integral_finsetSum _ fun n _ => (hη.2 n).1]
        exact Finset.sum_eq_zero fun n _ => (hη.2 n).2
      rw [this, zero_add]
    rw [← h1]; exact enorm_integral_rpow_le hp hTm
  calc ∫⁻ ω, ‖U ω‖ₑ ^ p ∂ν ≤ ∫⁻ ω, 2 ^ (p - 1) * (‖U ω + c‖ₑ ^ p + ‖c‖ₑ ^ p) ∂ν := by
        refine lintegral_mono fun ω => ?_
        refine le_trans ?_ (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
        gcongr
        calc ‖U ω‖ₑ = ‖(U ω + c) - c‖ₑ := by rw [add_sub_cancel_right]
          _ ≤ _ := enorm_sub_le
    _ = 2 ^ (p - 1) * (∫⁻ ω, ‖U ω + c‖ₑ ^ p ∂ν + ‖c‖ₑ ^ p) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop)]; simp
    _ ≤ 2 ^ (p - 1) * (∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν + ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν) := by gcongr
    _ = _ := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        nth_rewrite 2 [← ENNReal.rpow_one 2]
        rw [← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
        congr 1; ring

end separable

section general
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- Restriction of a centred independent sequence to a closed subspace containing its values. -/
theorem lift_sub {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → X}
    (hξ : IndepCentered μ ξ) (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    [SecondCountableTopology Y]
    (ξ' : ℕ → Ω → Y) (hm : ∀ n, Measurable (ξ' n)) (hae : ∀ n, (fun ω => (ξ' n ω : X)) =ᵐ[μ] ξ n) :
    IndepCentered μ ξ' ∧ ∀ n (B : Set Y), μ (ξ' n ⁻¹' B) = μ (ξ n ⁻¹' (Subtype.val '' B)) := by
  have : CompleteSpace Y := hY.completeSpace_coe
  have hemb : MeasurableEmbedding (Subtype.val : Y → X) :=
    MeasurableEmbedding.subtype_coe hY.measurableSet
  have hpre : ∀ n (B : Set Y), (fun ω => (ξ' n ω : X)) ⁻¹' (Subtype.val '' B) = ξ' n ⁻¹' B := by
    intro n B
    change ξ' n ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' B)) = _
    rw [Set.preimage_image_eq _ Subtype.val_injective]
  have hind : iIndepFun (fun n ω => (ξ' n ω : X)) μ := hξ.1.congr fun n => (hae n).symm
  refine ⟨⟨?_, fun n => ?_⟩, fun n B => ?_⟩
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
    intro S B hB
    have h1 := hind S (sets := fun n => Subtype.val '' B n)
      fun n hn => hemb.measurableSet_image.2 (hB n hn)
    simpa only [hpre] using h1
  · have hi : Integrable (fun ω => (ξ' n ω : X)) μ := (hξ.2 n).1.congr (hae n).symm
    have hi' : Integrable (ξ' n) μ :=
      Integrable.mono hi (hm n).aestronglyMeasurable (Eventually.of_forall fun ω => le_rfl)
    refine ⟨hi', Subtype.val_injective ?_⟩
    have h1 := Y.subtypeL.integral_comp_comm hi'
    have h2 : ∫ ω, (ξ' n ω : X) ∂μ = 0 := by rw [integral_congr_ae (hae n)]; exact (hξ.2 n).2
    exact h1.symm.trans h2
  · rw [← hpre]
    refine measure_congr ?_
    filter_upwards [hae n] with ω hω
    exact propext (by
      change (ξ' n ω : X) ∈ _ ↔ ξ n ω ∈ _
      rw [hω])

/-- Reduction to a separable closed subspace. -/
theorem reduce {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {ξ : ℕ → Ω → X} {η : ℕ → Ω' → X}
    (hξ : IndepCentered μ ξ) (hη : IndepCentered ν η) (hdom : AggregateDominated μ ν ξ η) :
    ∃ Y : Submodule ℝ X, IsClosed (Y : Set X) ∧ SecondCountableTopology Y ∧
      ∃ (ξ' : ℕ → Ω → Y) (η' : ℕ → Ω' → Y), (∀ n, Measurable (ξ' n)) ∧ (∀ n, Measurable (η' n)) ∧
        IndepCentered μ ξ' ∧ IndepCentered ν η' ∧ AggregateDominated μ ν ξ' η' ∧
        (∀ n, (fun ω => (ξ' n ω : X)) =ᵐ[μ] ξ n) ∧ (∀ n, (fun ω => (η' n ω : X)) =ᵐ[ν] η n) := by
  let f : ℕ → Ω → X := fun n => (hξ.2 n).1.1.mk
  let g : ℕ → Ω' → X := fun n => (hη.2 n).1.1.mk
  have hf : ∀ n, StronglyMeasurable (f n) := fun n => (hξ.2 n).1.1.stronglyMeasurable_mk
  have hg : ∀ n, StronglyMeasurable (g n) := fun n => (hη.2 n).1.1.stronglyMeasurable_mk
  let s : Set X := (⋃ n, Set.range (f n)) ∪ ⋃ n, Set.range (g n)
  have hs : TopologicalSpace.IsSeparable s :=
    (TopologicalSpace.IsSeparable.iUnion fun n => (hf n).isSeparable_range).union
      (TopologicalSpace.IsSeparable.iUnion fun n => (hg n).isSeparable_range)
  let Y : Submodule ℝ X := (Submodule.span ℝ s).topologicalClosure
  have hYc : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
  have hYs : TopologicalSpace.IsSeparable (Y : Set X) := by
    have := (hs.span (R := ℝ)).closure
    rwa [← Submodule.topologicalClosure_coe] at this
  have hsY : s ⊆ Y := fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have : TopologicalSpace.SeparableSpace Y := hYs.separableSpace
  have hsc : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  let ξ' : ℕ → Ω → Y := fun n ω => ⟨f n ω, hsY (Or.inl (Set.mem_iUnion.2 ⟨n, ω, rfl⟩))⟩
  let η' : ℕ → Ω' → Y := fun n ω => ⟨g n ω, hsY (Or.inr (Set.mem_iUnion.2 ⟨n, ω, rfl⟩))⟩
  have hξ'm : ∀ n, Measurable (ξ' n) := fun n => (hf n).measurable.subtype_mk
  have hη'm : ∀ n, Measurable (η' n) := fun n => (hg n).measurable.subtype_mk
  have hξae : ∀ n, (fun ω => (ξ' n ω : X)) =ᵐ[μ] ξ n := fun n => (hξ.2 n).1.1.ae_eq_mk.symm
  have hηae : ∀ n, (fun ω => (η' n ω : X)) =ᵐ[ν] η n := fun n => (hη.2 n).1.1.ae_eq_mk.symm
  obtain ⟨h1, h2⟩ := lift_sub hξ Y hYc ξ' hξ'm hξae
  obtain ⟨h3, h4⟩ := lift_sub hη Y hYc η' hη'm hηae
  refine ⟨Y, hYc, hsc, ξ', η', hξ'm, hη'm, h1, h3, fun B hB h0 => ?_, hξae, hηae⟩
  simp only [h2, h4]
  refine hdom _ ((MeasurableEmbedding.subtype_coe hYc.measurableSet).measurableSet_image.2 hB) ?_
  rintro ⟨y, hy, hy0⟩
  exact h0 (by rwa [← Subtype.val_injective (a₁ := y) (a₂ := 0) (by simpa using hy0)])

theorem symComp_exists (h : FiniteCotype X) {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (Y : Submodule ℝ X) [SecondCountableTopology Y], SymComp Y p K := by
  obtain ⟨s, hs0, hs1, A, hA, hcot⟩ := cotype_use h hp
  obtain ⟨C, hC0, hC⟩ := series_bound (p := p) hs0 hA
  refine ⟨2 ^ p * ENNReal.ofReal C, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) ENNReal.ofReal_ne_top,
    fun Y _ => symComp hp hs0 hs1 hA (fun m y => ?_) hC⟩
  have h1 := hcot m fun i => (y i : X)
  have h2 : Phi p (fun i => (y i : X)) = Phi p y := by
    unfold Phi
    congr 1; funext ε
    have e : ∑ i, sign (ε i) • (y i : X) = ((∑ i, sign (ε i) • y i : Y) : X) := by push_cast; rfl
    simp only [e]
    rfl
  rw [h2] at h1
  exact h1

theorem coe_partial {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → X}
    {Y : Submodule ℝ X} {ξ' : ℕ → Ω → Y} (hae : ∀ n, (fun ω => (ξ' n ω : X)) =ᵐ[μ] ξ n) :
    ∀ᵐ ω ∂μ, ∀ N, ((∑ n ∈ Finset.range N, ξ' n ω : Y) : X) = ∑ n ∈ Finset.range N, ξ n ω := by
  filter_upwards [ae_all_iff.2 hae] with ω hω N
  push_cast
  exact Finset.sum_congr rfl fun n _ => hω n

theorem lintegral_partial {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ξ : ℕ → Ω → X}
    {Y : Submodule ℝ X} {ξ' : ℕ → Ω → Y} (hae : ∀ n, (fun ω => (ξ' n ω : X)) =ᵐ[μ] ξ n)
    (p : ℝ) (N : ℕ) : ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ' n ω‖ₑ ^ p ∂μ =
      ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [coe_partial hae] with ω hω
  rw [← hω N]
  rfl

theorem partial_of_cotype (h : FiniteCotype X) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, PartialSumInequality X p C := by
  obtain ⟨K, hK, hKY⟩ := symComp_exists h hp
  have h2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  refine ⟨(2 ^ p * K * 2 ^ p).toNNReal, fun Ω Ω' _ _ μ ν _ _ ξ η hξ hη hdom N => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 hK) h2)]
  obtain ⟨Y, hYc, _, ξ', η', hm, hm', hi, hi', hd, hae, hae'⟩ := reduce hξ hη hdom
  have : CompleteSpace Y := hYc.completeSpace_coe
  have h3 := partial_sep hp (hKY Y) hm hm' hi hi' hd N
  simpa only [lintegral_partial hae, lintegral_partial hae'] using h3

theorem series_of_partial {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} (h : PartialSumInequality X p C) :
    SeriesInequality X p (C * 2 ^ p) := by
  intro Ω Ω' _ _ μ ν _ _ ξ η S T hξ hη hdom hS hT
  have hp0 : 0 < p := by linarith
  have h1 := h Ω Ω' μ ν ξ η hξ hη hdom
  have hsup : ⨆ M, ∫⁻ ω, ‖∑ n ∈ Finset.range M, η n ω‖ₑ ^ p ∂ν ≤
      2 ^ p * ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν := by
    refine iSup_le fun M => ?_
    obtain ⟨Y, hYc, _, -, η', -, hm', -, hi', -, -, hae'⟩ := reduce hξ hη hdom
    have : CompleteSpace Y := hYc.completeSpace_coe
    classical
    let T' : Ω' → Y := fun ω => if h : T ω ∈ Y then ⟨T ω, h⟩ else 0
    have hTT : ∀ᵐ ω ∂ν, (T' ω : X) = T ω ∧
        Tendsto (fun N => ∑ n ∈ Finset.range N, η' n ω) atTop (𝓝 (T' ω)) := by
      filter_upwards [hT, coe_partial hae'] with ω hω hc
      have hmem : T ω ∈ Y := hYc.mem_of_tendsto hω (Eventually.of_forall fun N => by
        rw [← hc N]; exact Subtype.coe_prop _)
      have e : (T' ω : X) = T ω := by simp only [T', dif_pos hmem]
      refine ⟨e, tendsto_subtype_rng.2 ?_⟩
      rw [e]
      exact hω.congr fun N => (hc N).symm
    have h2 := partial_le_limit hp hm' hi' (hTT.mono fun ω h => h.2) M
    rw [lintegral_partial hae'] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr_ae (hTT.mono fun ω h => ?_)
    simp only [← h.1]
    rfl
  have hfatou : ∫⁻ ω, ‖S ω‖ₑ ^ p ∂μ ≤
      liminf (fun N => ∫⁻ ω, ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p ∂μ) atTop := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' fun N => ?_)
    · filter_upwards [hS] with ω hω
      have h3 : Tendsto (fun N => ‖∑ n ∈ Finset.range N, ξ n ω‖ₑ ^ p) atTop (𝓝 (‖S ω‖ₑ ^ p)) :=
        (ENNReal.continuous_rpow_const.tendsto _).comp hω.enorm
      rw [h3.liminf_eq]
    · have : AEStronglyMeasurable (fun ω => ∑ n ∈ Finset.range N, ξ n ω) μ :=
        Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hξ.2 n).1.1
      exact this.enorm.pow_const p
  refine hfatou.trans (Filter.liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨N, hN⟩ := hb.exists
  calc b ≤ _ := hN
    _ ≤ _ := h1 N
    _ ≤ C * (2 ^ p * ∫⁻ ω, ‖T ω‖ₑ ^ p ∂ν) := by gcongr
    _ = _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hp0.le, mul_assoc]; rfl

end general

end partF

/-! ### Random variables: finite cotype is necessary -/

section partG

section finiteSpace
variable (W : Type) [Fintype W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- The uniform law on a finite set. -/
noncomputable def cu : Measure W := (PMF.uniformOfFintype W).toMeasure

instance : IsProbabilityMeasure (cu W) := by unfold cu; infer_instance

/-- An infinite sequence of independent uniform draws from a finite set. -/
noncomputable def draws : Measure (ℕ → W) := Measure.infinitePi fun _ => cu W

instance : IsProbabilityMeasure (draws W) := by unfold draws; infer_instance

theorem cu_singleton (w : W) : cu W {w} = (Fintype.card W : ℝ≥0∞)⁻¹ := by
  unfold cu
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w), PMF.uniformOfFintype_apply]

theorem lintegral_cu (f : W → ℝ≥0∞) :
    ∫⁻ w, f w ∂cu W = (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, f w := by
  rw [lintegral_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [cu_singleton, mul_comm]

variable {W}

theorem lintegral_draws {ι : Type} [Fintype ι] [DecidableEq ι] {e : ι → ℕ} (he : Function.Injective e)
    {f : (ι → W) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (fun i => ω (e i)) ∂draws W =
      ((Fintype.card W : ℝ≥0∞)⁻¹) ^ Fintype.card ι * ∑ u : ι → W, f u := by
  have h1 : iIndepFun (fun (n : ℕ) (ω : ℕ → W) => ω n) (draws W) :=
    iIndepFun_infinitePi (X := fun _ w => w) fun _ => measurable_id
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)).1 (h1.precomp he)
  have h3 : ∀ n, (draws W).map (fun ω => ω n) = cu W := fun n =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => cu W) n).map_eq
  simp only [h3] at h2
  have hm : Measurable fun (ω : ℕ → W) i => ω (e i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [← lintegral_map hf hm, h2, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Set.univ_pi_singleton u, Measure.pi_pi]
  simp only [cu_singleton, Finset.prod_const, Finset.card_univ]
  rw [mul_comm]

end finiteSpace

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite family extended by zero. -/
def ext0 {N : ℕ} (x : Fin N → X) (n : ℕ) : X := if h : n < N then x ⟨n, h⟩ else 0

theorem ext0_val {N : ℕ} (x : Fin N → X) (i : Fin N) : ext0 x i = x i := by simp [ext0]

/-- The thinned signs times the vectors, in consecutive blocks of length `k + 1`. -/
def xiS (k : ℕ) {N : ℕ} (x : Fin N → X) (n : ℕ) (ω : ℕ → Fin (k + 1) × Bool) : X :=
  hh (ω n) • ext0 x (n / (k + 1))

/-- The signs times the vectors. -/
def etaS {N : ℕ} (x : Fin N → X) (n : ℕ) (ω : ℕ → Bool) : X := sign (ω n) • ext0 x n

theorem centered_draws [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] {W : Type} [Fintype W]
    [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W] (g : W → ℝ)
    (hg : ∑ w, g w = 0) (v : ℕ → X) :
    IndepCentered (draws W) fun n (ω : ℕ → W) => g (ω n) • v n := by
  have hmg : Measurable g := measurable_of_finite g
  refine ⟨iIndepFun_infinitePi (X := fun n w => g w • v n) fun n => measurable_of_finite _,
    fun n => ?_⟩
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => cu W) n
  have hi : Integrable g (cu W) := Integrable.of_finite
  have hi2 : Integrable (fun ω : ℕ → W => g (ω n)) (draws W) :=
    hmp.integrable_comp_of_integrable hi
  refine ⟨hi2.smul_const _, ?_⟩
  rw [integral_smul_const]
  have h1 : ∫ ω : ℕ → W, g (ω n) ∂draws W = ∫ w, g w ∂cu W := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmg.aestronglyMeasurable]
    rfl
  have h2 : ∫ w, g w ∂cu W = 0 := by
    rw [integral_fintype hi]
    simp only [measureReal_def, cu_singleton, smul_eq_mul]
    rw [← Finset.mul_sum, hg, mul_zero]
  rw [h1, h2, zero_smul]

theorem sum_hh (k : ℕ) : ∑ w : Fin (k + 1) × Bool, hh w = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [Fintype.sum_bool, hh]
  split_ifs <;> simp [sign]

theorem sum_sign : ∑ b : Bool, sign b = 0 := by simp [sign]

theorem prob_draws [MeasurableSpace X] {W : Type} [Fintype W]
    [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W] (g : W → ℝ) (v : X) (n : ℕ)
    (A : Set X) : draws W ((fun ω => g (ω n) • v) ⁻¹' A) =
      (Fintype.card W : ℝ≥0∞)⁻¹ * ∑ w, A.indicator 1 (g w • v) := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => cu W) n
  have hms : MeasurableSet {w : W | g w • v ∈ A} := (Set.toFinite _).measurableSet
  have h1 := hmp.measure_preimage hms.nullMeasurableSet
  calc _ = cu W {w : W | g w • v ∈ A} := h1
    _ = ∫⁻ w, ({w : W | g w • v ∈ A}).indicator 1 w ∂cu W := (lintegral_indicator_one hms).symm
    _ = _ := by rw [lintegral_cu]; rfl

theorem dominated_draws [MeasurableSpace X] (k : ℕ) {N : ℕ} (x : Fin N → X) :
    AggregateDominated (draws (Fin (k + 1) × Bool)) (draws Bool) (xiS k x) (etaS x) := by
  intro A _ h0
  let q : X → ℝ≥0∞ := fun v => ∑ b : Bool, A.indicator 1 (sign b • v)
  have h1 : ∀ n, draws (Fin (k + 1) × Bool) (xiS k x n ⁻¹' A) =
      ((k + 1 : ℕ) * 2 : ℝ≥0∞)⁻¹ * q (ext0 x (n / (k + 1))) := by
    intro n
    have := prob_draws (W := Fin (k + 1) × Bool) hh (ext0 x (n / (k + 1))) n A
    refine this.trans ?_
    congr 1
    · simp
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single 0]
      · simp [q, hh]
      · intro a _ ha
        simp [hh, ha, h0]
      · simp
  have h2 : ∀ n, draws Bool (etaS x n ⁻¹' A) = (2 : ℝ≥0∞)⁻¹ * q (ext0 x n) := by
    intro n
    refine (prob_draws (W := Bool) sign (ext0 x n) n A).trans ?_
    simp [q]
  simp only [h1, h2]
  refine le_of_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    ← (Nat.divModEquiv (k + 1)).symm.tsum_eq, ENNReal.tsum_prod']
  have h3 : ∀ (a : ℕ) (b : Fin (k + 1)), ((Nat.divModEquiv (k + 1)).symm (a, b)) / (k + 1) = a := by
    intro a b
    have := (Nat.divModEquiv (k + 1)).apply_symm_apply (a, b)
    exact congrArg Prod.fst this
  simp only [h3, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ← mul_assoc]
  congr 1
  have hk0 : ((k + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hkt : ((k + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt), mul_right_comm, ENNReal.inv_mul_cancel hk0 hkt,
    one_mul]

theorem sum_xiS (k : ℕ) {N : ℕ} (x : Fin N → X) (ω : ℕ → Fin (k + 1) × Bool) :
    ∑ n ∈ Finset.range (N * (k + 1)), xiS k x n ω =
      ∑ i : Fin N, MM (fun j : Fin (k + 1) => ω (j + (k + 1) * i)) • x i := by
  rw [← Fin.sum_univ_eq_sum_range (fun n => xiS k x n ω), ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MM, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ((j : ℕ) + (k + 1) * i) / (k + 1) = i := by
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt j.2, zero_add]
  simp only [xiS, finProdFinEquiv_apply_val, h1, ext0_val]

theorem sum_etaS {N : ℕ} (x : Fin N → X) (M : ℕ) (ω : ℕ → Bool) :
    ∑ n ∈ Finset.range M, etaS x n ω =
      ∑ i : Fin N, sign (ω i) • (if (i : ℕ) < M then x i else 0) := by
  have h1 : ∀ i : Fin N, sign (ω i) • (if (i : ℕ) < M then x i else 0) =
      (fun n => if n < M then etaS x n ω else 0) i := by
    intro i
    simp only [etaS, ext0_val]
    split_ifs <;> simp
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < M then etaS x n ω else 0) N,
    ← Finset.sum_filter]
  symm
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · simp only [Finset.mem_filter] at hn; exact Finset.mem_range.2 hn.2
  · have : ¬ n < N := fun h => hn' (Finset.mem_filter.2
      ⟨Finset.mem_range.2 h, Finset.mem_range.1 hn⟩)
    simp [etaS, ext0, this]

theorem lintegral_etaS {p : ℝ} (hp : 1 ≤ p) {N : ℕ} (x : Fin N → X) (M : ℕ) :
    ∫⁻ ω, ‖∑ n ∈ Finset.range M, etaS x n ω‖ₑ ^ p ∂draws Bool ≤ ENNReal.ofReal (Phi p x) := by
  have hp0 : 0 ≤ p := by linarith
  simp only [sum_etaS, enorm_rpow_eq hp0]
  have h := lintegral_draws (W := Bool) (ι := Fin N) (e := fun i => (i : ℕ)) Fin.val_injective
    (f := fun u => ENNReal.ofReal (‖∑ i : Fin N, sign (u i) •
      (if (i : ℕ) < M then x i else 0)‖ ^ p)) (measurable_of_finite _)
  rw [h]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal
    (Phi_indicator hp x (fun i => (i : ℕ) < M)))
  rw [Phi, signMean, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp only [Fintype.card_bool, Fintype.card_fin, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow]

theorem lintegral_xiS {p : ℝ} (hp : 1 ≤ p) (k : ℕ) {N : ℕ} (x : Fin N → X) :
    ∫⁻ ω, ‖∑ n ∈ Finset.range (N * (k + 1)), xiS k x n ω‖ₑ ^ p ∂draws (Fin (k + 1) × Bool) =
      ENNReal.ofReal ((∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p) /
        Fintype.card (Fin N → V k)) := by
  have hp0 : 0 ≤ p := by linarith
  simp only [sum_xiS, enorm_rpow_eq hp0]
  have hinj : Function.Injective fun r : Fin N × Fin (k + 1) => (r.2 : ℕ) + (k + 1) * r.1 := by
    intro a b hab
    apply finProdFinEquiv.injective
    exact Fin.ext (by simpa using hab)
  have h := lintegral_draws (W := Fin (k + 1) × Bool) hinj
    (f := fun u => ENNReal.ofReal (‖∑ i : Fin N, MM (fun j => u (i, j)) • x i‖ ^ p))
    (measurable_of_finite _)
  rw [h, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_natCast]
  congr 1
  · rw [← ENNReal.inv_pow]
    congr 1
    simp only [V, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [← pow_mul, mul_comm N]
  · exact (Equiv.curry (Fin N) (Fin (k + 1)) (Fin (k + 1) × Bool)).sum_comp
      (fun u : Fin N → V k => ENNReal.ofReal (‖∑ i, MM (u i) • x i‖ ^ p))

theorem blocks_of_ineq {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} (k : ℕ) {N : ℕ} (x : Fin N → X)
    (h : ∫⁻ ω, ‖∑ n ∈ Finset.range (N * (k + 1)), xiS k x n ω‖ₑ ^ p
      ∂draws (Fin (k + 1) × Bool) ≤ C * ENNReal.ofReal (Phi p x)) :
    (∑ u : Fin N → V k, ‖∑ i, MM (u i) • x i‖ ^ p) / Fintype.card (Fin N → V k) ≤
      C * Phi p x := by
  have h0 := Phi_nonneg p x
  rw [lintegral_xiS hp, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg h0)).1 h

variable [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]

theorem cotype_of_partial {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} (h : PartialSumInequality X p C) :
    FiniteCotype X := by
  refine finiteCotype_of_blocks hp (C := C) fun k N x => blocks_of_ineq hp k x ?_
  refine (h _ _ (draws (Fin (k + 1) × Bool)) (draws Bool) (xiS k x) (etaS x)
    (centered_draws hh (sum_hh k) _) (centered_draws sign sum_sign _) (dominated_draws k x)
    (N * (k + 1))).trans ?_
  gcongr
  exact iSup_le fun M => lintegral_etaS hp x M

theorem cotype_of_series {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0} (h : SeriesInequality X p C) :
    FiniteCotype X := by
  refine finiteCotype_of_blocks hp (C := C) fun k N x => blocks_of_ineq hp k x ?_
  refine (h _ _ (draws (Fin (k + 1) × Bool)) (draws Bool) (xiS k x) (etaS x)
    (fun ω => ∑ n ∈ Finset.range (N * (k + 1)), xiS k x n ω)
    (fun ω => ∑ n ∈ Finset.range N, etaS x n ω)
    (centered_draws hh (sum_hh k) _) (centered_draws sign sum_sign _) (dominated_draws k x)
    (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)).trans ?_
  · refine tendsto_atTop_of_eventually_const (i₀ := N * (k + 1)) fun m hm => ?_
    symm
    refine Finset.sum_subset (Finset.range_mono hm) fun n _ hn => ?_
    have h1 : ¬ n / (k + 1) < N := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos k)]; simpa using hn
    simp [xiS, ext0, h1]
  · refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
    symm
    refine Finset.sum_subset (Finset.range_mono hm) fun n _ hn => ?_
    have h1 : ¬ n < N := by simpa using hn
    simp [etaS, ext0, h1]
  · gcongr
    exact lintegral_etaS hp x N

theorem final : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ), 1 ≤ p →
    ((∃ C : ℝ≥0, SeriesInequality X p C) ↔ FiniteCotype X) ∧
    ((∃ C : ℝ≥0, PartialSumInequality X p C) ↔ FiniteCotype X) := by
  intro X _ _ _ _ _ p hp
  refine ⟨⟨fun ⟨C, hC⟩ => cotype_of_series hp hC, fun h => ?_⟩,
    ⟨fun ⟨C, hC⟩ => cotype_of_partial hp hC, fun h => partial_of_cotype h hp⟩⟩
  obtain ⟨C, hC⟩ := partial_of_cotype h hp
  exact ⟨_, series_of_partial hp hC⟩

end partG

end OMA.P_mo_345774_c2

theorem OMA.solution : type_of% @OMA.S_mo_345774_c2.main :=
  @OMA.P_mo_345774_c2.final
