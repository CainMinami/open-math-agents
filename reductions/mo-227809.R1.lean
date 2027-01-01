import OMAStatements.S_mo_227809
import Mathlib

/-!
First reduction for mo-227809: for irrational `α`, `(1/N) * ∑_{n ≤ N} Λ(n) e(α n) → 0`.

H1 (Vinogradov's bound on a minor arc; Davenport, Multiplicative Number Theory, ch. 25):
  for coprime `a/q` and `|α - a/q| ≤ 1/q²`,
  `|∑_{n ≤ N} Λ(n) e(α n)| ≤ C (N/√q + N^{4/5} + √(N q)) (log N)^4` (`C` absolute, `N ≥ 2`).
H2 (Siegel-Walfisz on a major arc; Davenport ch. 22; Siegel 1935, Walfisz 1936), uniform in `u`:
  for every `B > 0` there are `C, c > 0` with `|∑_{n ≤ u} Λ(n) e(a n/q) - μ(q)/φ(q) * u| ≤
  C u exp(-c √log u)` for all `u ≥ 2`, `1 ≤ q ≤ (log u)^B` and `gcd(a,q) = 1`.
Why they give the target: Dirichlet gives, for each `N`, coprime `a/q` with `q ≤ Q := N/(log N)^10`
and `|α - a/q| ≤ 1/(q Q)`. If `q > (log N)^10`, H1 gives `O((log N)⁻¹ + N^{-1/5}(log N)^4) → 0`.
Otherwise summation by parts against `e(nβ)` (total variation `≤ 2π N |β| ≤ 2π (log N)^10`) turns
H2 into `|S(α,N) - μ(q)/φ(q) ∑_{n≤N} e(nβ)| = o(N)`; the main term has modulus `≤ N/φ(q)`, and
irrationality forces `q → ∞` (so `φ(q) → ∞`) along these approximations.
-/

namespace OMA.R_mo_227809_R1

open Filter

/-- Vinogradov's bound on a minor arc. -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N q : ℕ) (a : ℤ) (α : ℝ), 2 ≤ N → 1 ≤ q →
    Nat.Coprime (Int.natAbs a) q → |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
      ≤ C * ((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) +
          Real.sqrt ((N : ℝ) * (q : ℝ))) * (Real.log (N : ℝ)) ^ 4

/-- Siegel-Walfisz on a major arc, uniformly for all `u ≥ 2`. -/
def H2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (u q : ℕ) (a : ℤ), 2 ≤ u → 1 ≤ q → (q : ℝ) ≤ (Real.log (u : ℝ)) ^ B →
      Nat.Coprime (Int.natAbs a) q →
      ‖(∑ n ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * (n : ℂ)))
        - (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) * (u : ℂ)‖
      ≤ C * (u : ℝ) * Real.exp (-c * Real.sqrt (Real.log (u : ℝ)))

lemma aux_exp_phase_add (x y : ℝ) (n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x + y : ℝ) : ℂ) * (n : ℂ))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (n : ℂ))
        * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (n : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma aux_norm_exp_phase (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ))‖ = 1 := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ)
      = Complex.I * (((2 * Real.pi * θ * n : ℝ)) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

lemma aux_norm_exp_phase_sub_one (β : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1‖ ≤ 2 * Real.pi * |β| := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)
      = Complex.I * (((2 * Real.pi * β : ℝ)) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hsin : ‖2 * Real.sin ((2 * Real.pi * β) / 2)‖ = 2 * |Real.sin ((2 * Real.pi * β) / 2)| := by
    rw [Real.norm_eq_abs, abs_mul]; norm_num
  rw [hsin]
  calc 2 * |Real.sin ((2 * Real.pi * β) / 2)| ≤ 2 * |(2 * Real.pi * β) / 2| := by
        exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |β| := by
        have h1 : (2 * Real.pi * β) / 2 = Real.pi * β := by ring
        rw [h1, abs_mul, abs_of_pos Real.pi_pos]; ring

lemma aux_exp_phase_step (β : ℝ) (i : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (((i + 1 : ℕ)) : ℂ))
      - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (i : ℂ))
    = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (i : ℂ))
      * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1) := by
  have h : 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (((i + 1 : ℕ)) : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (i : ℂ)
        + 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) := by push_cast; ring
  rw [h, Complex.exp_add]; ring

/-- Trivial bound from `Λ n ≤ log n`. -/
lemma aux_norm_sum_le (u : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 u, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ))‖
      ≤ (u : ℝ) * Real.log (u : ℝ) := by
  by_cases hu : u = 0
  · subst hu; simp
  · have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr hu
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ n ∈ Finset.Icc 1 u,
        ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (n : ℂ))‖
          ≤ Real.log (u : ℝ) := by
      intro n hn
      rw [norm_mul, aux_norm_exp_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnu : n ≤ u := (Finset.mem_Icc.mp hn).2
      refine (ArithmeticFunction.vonMangoldt_le_log).trans ?_
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnu)
    refine (Finset.sum_le_sum h1).trans ?_
    have hcard : (Finset.Icc 1 u).card = u := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul]

/-- Summation by parts: the partial sums of `a` times the differences of `z`. -/
lemma aux_abel_formula (a z : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, z n * a n)
      = z N * (∑ n ∈ Finset.Icc 1 N, a n)
        - ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * (∑ n ∈ Finset.Icc 1 i, a n) := by
  induction N, hN using Nat.le_induction with
  | base =>
      have h0 : Finset.Icc 1 (1 - 1) = (∅ : Finset ℕ) := Finset.Icc_eq_empty_of_lt (by omega)
      have h1 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
      rw [h1, Finset.sum_singleton, Finset.sum_singleton, h0, Finset.sum_empty,
        sub_zero]
  | succ N hN ih =>
      have hstep : ∀ f : ℕ → ℂ, (∑ n ∈ Finset.Icc 1 (N + 1), f n)
          = (∑ n ∈ Finset.Icc 1 N, f n) + f (N + 1) := by
        intro f; exact Finset.sum_Icc_succ_top (by omega) f
      have hsplit : ∀ f : ℕ → ℂ, (∑ i ∈ Finset.Icc 1 N, f i)
          = (∑ i ∈ Finset.Icc 1 (N - 1), f i) + f N := by
        intro f
        have h := Finset.sum_Icc_succ_top (a := 1) (b := N - 1) (by omega : 1 ≤ N - 1 + 1) f
        rwa [Nat.sub_add_cancel hN] at h
      have hN1 : 1 ≤ N + 1 := by omega
      rw [hstep (fun n => z n * a n), ih, hstep a, Nat.add_sub_cancel, hsplit (fun i => (z (i + 1) - z i) * (∑ n ∈ Finset.Icc 1 i, a n))]
      ring

/-- Splitting the sum into the main term `M * ∑ z` plus the errors of the partial sums. -/
lemma aux_abel_decomp (g z : ℕ → ℂ) (M : ℂ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, z n * g n)
      = M * (∑ n ∈ Finset.Icc 1 N, z n)
        + z N * ((∑ n ∈ Finset.Icc 1 N, g n) - M * (N : ℂ))
        - ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * ((∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ)) := by
  have hone : ∀ i : ℕ, (∑ n ∈ Finset.Icc 1 i, (1 : ℂ)) = (i : ℂ) := by
    intro i
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have h1 := aux_abel_formula g z N hN
  have h2 : (∑ n ∈ Finset.Icc 1 N, z n)
      = z N * (N : ℂ) - ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * (i : ℂ) := by
    have h := aux_abel_formula (fun _ : ℕ => (1 : ℂ)) z N hN
    simpa only [mul_one, hone] using h
  have heq : ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * ((∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ))
      = ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * (∑ n ∈ Finset.Icc 1 i, g n)
        - M * ∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * (i : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2, heq]
  ring

/-- `φ(n) ≥ √n / 4`: the divisors of `n` number at most `2(√n + 1)`. -/
lemma aux_totient_ge_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) / 4 ≤ (Nat.totient n : ℝ) := by
  classical
  have hn0 : n ≠ 0 := by omega
  set s : ℕ := Nat.sqrt n with hs
  set A : Finset ℕ := n.divisors with hA
  set B : Finset ℕ := A.filter (fun d => d ≤ s) with hB
  set C : Finset ℕ := A.filter (fun d => ¬ d ≤ s) with hC
  have hsplit : A.card = B.card + C.card := by
    have h := Finset.card_filter_add_card_filter_not (s := A) (p := fun d => d ≤ s)
    rw [show A.filter (fun d => d ≤ s) = B from hB.symm,
      show A.filter (fun d => ¬ d ≤ s) = C from hC.symm] at h
    omega
  have hBcard : B.card ≤ s + 1 := by
    have hsub : B ⊆ Finset.range (s + 1) := by
      intro d hd
      rw [hB, Finset.mem_filter] at hd
      rw [Finset.mem_range]
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hCcard : C.card ≤ s + 1 := by
    have hinj : Set.InjOn (fun d => n / d) (C : Set ℕ) := by
      intro d1 hd1 d2 hd2 heq
      simp only at heq
      rw [hC, Finset.mem_coe, Finset.mem_filter] at hd1 hd2
      have h1 : d1 * (n / d1) = n := by
        rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd1.1)
      have h2 : d2 * (n / d2) = n := by
        rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd2.1)
      have hq : 0 < n / d1 := by
        rw [Nat.div_pos_iff]
        exact ⟨Nat.pos_of_mem_divisors hd1.1, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd1.1)⟩
      have h3 : d1 * (n / d1) = d2 * (n / d1) := by
        rw [h1, heq]
        exact h2.symm
      exact Nat.mul_right_cancel hq h3
    have hsub : C.image (fun d => n / d) ⊆ Finset.range (s + 1) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨d, hd, rfl⟩ := he
      rw [hC, Finset.mem_filter] at hd
      rw [Finset.mem_range]
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
      have hdgt : s < d := Nat.lt_of_not_le hd.2
      have hlt : n < (s + 1) ^ 2 := by
        rw [hs]; exact Nat.lt_succ_sqrt' n
      have hl : n / d < s + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
        calc n < (s + 1) ^ 2 := hlt
          _ = (s + 1) * (s + 1) := by ring
          _ ≤ (s + 1) * d := Nat.mul_le_mul_left (s + 1) (by omega)
      omega
    calc C.card = (C.image (fun d => n / d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (s + 1)).card := Finset.card_le_card hsub
      _ = s + 1 := by simp
  have hcard : A.card ≤ 2 * (s + 1) := by omega
  have hsum : n = ∑ d ∈ A, Nat.totient d := (Nat.sum_totient n).symm
  have hle : ∀ d ∈ A, Nat.totient d ≤ Nat.totient n := by
    intro d hd
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
  have hbound : n ≤ A.card * Nat.totient n := by
    calc n = ∑ d ∈ A, Nat.totient d := hsum
      _ ≤ ∑ d ∈ A, Nat.totient n := Finset.sum_le_sum hle
      _ = A.card * Nat.totient n := by rw [Finset.sum_const, smul_eq_mul]
  have hboundR : (n : ℝ) ≤ 2 * ((s : ℝ) + 1) * (Nat.totient n : ℝ) := by
    have hc : (n : ℝ) ≤ (A.card : ℝ) * (Nat.totient n : ℝ) := by exact_mod_cast hbound
    have hcardR : (A.card : ℝ) ≤ 2 * ((s : ℝ) + 1) := by
      have : (A.card : ℝ) ≤ ((2 * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
      push_cast at this
      linarith
    calc (n : ℝ) ≤ (A.card : ℝ) * (Nat.totient n : ℝ) := hc
      _ ≤ 2 * ((s : ℝ) + 1) * (Nat.totient n : ℝ) := by gcongr
  have hsR : (s : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.sqrt_le' n)
  have hsqn : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsn : 0 < Real.sqrt (n : ℝ) := by linarith
  have hs1 : (s : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hthird : Real.sqrt (n : ℝ) / 4 ≤ (n : ℝ) / (2 * ((s : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < 2 * ((s : ℝ) + 1))]
    nlinarith [hs1, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), hsn]
  have hle2 : (n : ℝ) / (2 * ((s : ℝ) + 1)) ≤ (Nat.totient n : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((s : ℝ) + 1))]
    linarith [hboundR]
  linarith

lemma aux_totient_growth (K : ℕ) : ∃ q0 : ℕ, ∀ q : ℕ, q0 ≤ q → K ≤ Nat.totient q := by
  refine ⟨(4 * K + 4) ^ 2, fun q hq => ?_⟩
  have hq1 : 1 ≤ q := by
    have hb : (1 : ℕ) ≤ 4 * K + 4 := by omega
    have h2 : (1 : ℕ) ≤ (4 * K + 4) ^ 2 := by simpa using Nat.pow_le_pow_left hb 2
    exact le_trans h2 hq
  have hge := aux_totient_ge_sqrt q hq1
  have hsq : ((4 * K + 4 : ℕ) : ℝ) ≤ Real.sqrt (q : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((4 * K + 4 : ℕ) : ℝ))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have h2 : (K : ℝ) ≤ (Nat.totient q : ℝ) := by
    have : ((4 * K + 4 : ℕ) : ℝ) = 4 * (K : ℝ) + 4 := by push_cast; ring
    linarith [hge, hsq, this]
  exact_mod_cast h2

/-- An irrational number keeps a positive distance from all rationals with denominator `≤ q0`. -/
lemma aux_irrational_lower_bound (α : ℝ) (hα : Irrational α) (q0 : ℕ) (hq0 : 1 ≤ q0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℤ) (q : ℕ), 1 ≤ q → q ≤ q0 → δ ≤ |α - (a : ℝ) / (q : ℝ)| := by
  classical
  set M : ℕ := Nat.ceil ((|α| + 1) * (q0 : ℝ)) + 1 with hMdef
  have hM : (|α| + 1) * (q0 : ℝ) ≤ (M : ℝ) := by
    have h := Nat.le_ceil ((|α| + 1) * (q0 : ℝ))
    have : ((M : ℕ) : ℝ) = ((Nat.ceil ((|α| + 1) * (q0 : ℝ)) : ℕ) : ℝ) + 1 := by
      rw [hMdef]; push_cast; ring
    rw [this]; push_cast at h ⊢; linarith
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (|α| + 1) * (q0 : ℝ) := by
      have : (1 : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq0
      nlinarith [abs_nonneg α]
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans h1 hM
    exact_mod_cast this
  let P : Finset (ℕ × ℤ) := (Finset.Icc 1 q0) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))
  have hP : P.Nonempty := by
    refine ⟨(1, 0), ?_⟩
    simp only [P, Finset.mem_product, Finset.mem_Icc]
    constructor
    · exact ⟨le_refl 1, hq0⟩
    · constructor <;> omega
  let f : ℕ × ℤ → ℝ := fun p => |α - (p.2 : ℝ) / (p.1 : ℝ)|
  have hfpos : ∀ p ∈ P, 0 < f p := by
    intro p hp
    have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1).1
    have hq0' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : p.1 ≠ 0)
    rw [abs_pos]
    intro h0
    have heq : α = (p.2 : ℝ) / (p.1 : ℝ) := by linarith
    have hrat : α = (((p.2 : ℚ) / (p.1 : ℚ) : ℚ) : ℝ) := by
      rw [heq]; push_cast; ring
    exact hα.ne_rat (((p.2 : ℚ) / (p.1 : ℚ))) hrat
  refine ⟨min 1 (P.inf' hP f), lt_min one_pos ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact hfpos p hp
  · intro a q ha1 ha2
    by_cases ha : -(M : ℤ) ≤ a ∧ a ≤ (M : ℤ)
    · have hm : (q, a) ∈ P := by
        simp only [P, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨ha1, ha2⟩, ha⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le f hm)
    · have hcases : a < -(M : ℤ) ∨ (M : ℤ) < a := by omega
      have hgt : (M : ℝ) < |(a : ℝ)| := by
        rcases hcases with ha | ha
        · have h' : (a : ℝ) < -(M : ℝ) := by
            have : (a : ℝ) < ((-(M : ℤ)) : ℝ) := by exact_mod_cast ha
            simpa using this
          rw [abs_of_neg (by linarith)]; linarith
        · have h' : (M : ℝ) < (a : ℝ) := by exact_mod_cast ha
          rw [abs_of_pos (by linarith)]; linarith
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast ha1
      have hq0pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0
      have hratio : (|α| + 1) < |(a : ℝ)| / (q : ℝ) := by
        have hle2 : |(a : ℝ)| / (q0 : ℝ) ≤ |(a : ℝ)| / (q : ℝ) := by
          exact div_le_div_of_nonneg_left (show (0 : ℝ) ≤ |(a : ℝ)| from abs_nonneg _)
            hqpos (by exact_mod_cast ha2)
        have hlt2 : (|α| + 1) < |(a : ℝ)| / (q0 : ℝ) := by
          rw [lt_div_iff₀ hq0pos]
          calc (|α| + 1) * (q0 : ℝ) ≤ (M : ℝ) := hM
            _ < |(a : ℝ)| := hgt
        linarith
      have h3 : 1 ≤ |α - (a : ℝ) / (q : ℝ)| := by
        have htri : |(a : ℝ)| / (q : ℝ) - |α| ≤ |(a : ℝ) / (q : ℝ) - α| := by
          have hb := abs_sub_abs_le_abs_sub ((a : ℝ) / (q : ℝ)) α
          have heq : |(a : ℝ) / (q : ℝ)| = |(a : ℝ)| / (q : ℝ) := by rw [abs_div, abs_of_pos hqpos]
          rwa [heq] at hb
        have h4 : |(a : ℝ) / (q : ℝ) - α| = |α - (a : ℝ) / (q : ℝ)| := abs_sub_comm _ _
        linarith
      exact le_trans (min_le_left _ _) h3

/-- Dirichlet's approximation theorem with a coprime fraction and the explicit bound. -/
lemma aux_dirichlet (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime (Int.natAbs a) q ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((Q : ℝ) * (q : ℝ)) := by
  obtain ⟨r, hbound, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hdenpos : 1 ≤ r.den := r.pos
  refine ⟨(r.num : ℤ), r.den, hdenpos, hden, ?_, ?_⟩
  · exact r.reduced
  · have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      rw [Rat.cast_def]
    have hcast : ((r.num : ℤ) : ℝ) = (r.num : ℝ) := by simp
    rw [hcast, ← hr]
    refine hbound.trans ?_
    have hpos : (0 : ℝ) < (Q : ℝ) * (r.den : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((Q : ℝ) + 1) * (r.den : ℝ) := by positivity
    have hle : (Q : ℝ) * (r.den : ℝ) ≤ ((Q : ℝ) + 1) * (r.den : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le hpos hle

/-- `(log N)^k / N → 0`. -/
lemma aux_tendsto_log_pow_div_id (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ)) atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (nhds 0) := by
    simpa using (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

/-- `(log N)^k / N^r → 0` for `r > 0`. -/
lemma aux_tendsto_log_pow_div_rpow (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ r) atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ k / x ^ r) atTop (nhds 0) := by
    refine (isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).tendsto_div_nhds_zero.congr (fun x => ?_)
    rw [Real.rpow_natCast]
  exact h.comp tendsto_natCast_atTop_atTop

/-- `(log N)^k * N^{-r} → 0` for `r > 0`. -/
lemma aux_tendsto_log_pow_mul_rpow_neg (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k * (N : ℝ) ^ (-r)) atTop (nhds 0) := by
  refine (aux_tendsto_log_pow_div_rpow k hr).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Real.rpow_neg hNpos.le, div_eq_mul_inv]

/-- `(log N)^k * exp(-c √(log N / 2)) → 0`. -/
lemma aux_tendsto_exp_neg_sqrt (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k *
      Real.exp (-c * Real.sqrt (Real.log (N : ℝ) / 2))) atTop (nhds 0) := by
  have hu : Tendsto (fun x : ℝ => Real.sqrt (Real.log x / 2)) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.log x) atTop atTop :=
      Real.tendsto_log_atTop.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Tendsto (fun x : ℝ => Real.log x / 2) atTop atTop := by
      refine h1.congr (fun x => ?_)
      ring
    exact Real.tendsto_sqrt_atTop.comp h2
  have hbase : Tendsto (fun u : ℝ => u ^ (((2 * k : ℕ)) : ℝ) * Real.exp (-c * u)) atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((2 * k : ℕ)) : ℝ) c hc
  have hcomp0 : Tendsto (fun x : ℝ => Real.sqrt (Real.log x / 2) ^ (((2 * k : ℕ)) : ℝ) *
      Real.exp (-c * Real.sqrt (Real.log x / 2))) atTop (nhds 0) := hbase.comp hu
  have hcomp : Tendsto (fun x : ℝ => (2 : ℝ) ^ k * (Real.sqrt (Real.log x / 2) ^ (((2 * k : ℕ)) : ℝ) *
      Real.exp (-c * Real.sqrt (Real.log x / 2)))) atTop (nhds 0) := by
    simpa using hcomp0.const_mul ((2 : ℝ) ^ k)
  have hev : ∀ᶠ x : ℝ in atTop,
      (2 : ℝ) ^ k * (Real.sqrt (Real.log x / 2) ^ (((2 * k : ℕ)) : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log x / 2)))
        = Real.log x ^ k * Real.exp (-c * Real.sqrt (Real.log x / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
    have h1 : Real.sqrt (Real.log x / 2) ^ (((2 * k : ℕ)) : ℝ) = (Real.log x / 2) ^ k := by
      rw [Real.rpow_natCast, pow_mul, Real.sq_sqrt (by positivity)]
    rw [h1, div_pow]
    field_simp
  have h3 : Tendsto (fun x : ℝ => Real.log x ^ k *
      Real.exp (-c * Real.sqrt (Real.log x / 2))) atTop (nhds 0) := hcomp.congr' hev
  exact h3.comp tendsto_natCast_atTop_atTop

/-- The modulus of the main-arc coefficient `μ(q)/φ(q)`. -/
lemma aux_norm_coeff (q : ℕ) (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤ 1 / (Nat.totient q : ℝ) := by
  rw [norm_div, Complex.norm_natCast]
  have hmu : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    have h := ArithmeticFunction.abs_moebius_le_one (n := q)
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast h
  have hphi : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  exact div_le_div_of_nonneg_right hmu hphi.le

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_227809.main := by
  intro h1 h2
  intro α hα
  obtain ⟨C1, hC1, hH1⟩ := h1
  obtain ⟨C2, c2, hC2, hc2, hH2⟩ := h2 11 (by norm_num : (0 : ℝ) < 11)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- the denominator q of the major arc tends to infinity, and φ(q) → ∞
  obtain ⟨q0, hq0⟩ := aux_totient_growth (Nat.ceil (2 / ε) + 1)
  have hq0pos : 1 ≤ q0 := by
    by_contra h
    have h0 : q0 = 0 := by omega
    have h' := hq0 0 (le_of_eq h0)
    have h'' : Nat.totient 0 = 0 := rfl
    omega
  have hphi : ∀ q : ℕ, q0 ≤ q → 2 / ε ≤ (Nat.totient q : ℝ) := by
    intro q hq
    have hK := hq0 q hq
    have h1' : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have h2' : ((Nat.ceil (2 / ε) : ℕ) : ℝ) + 1 ≤ (Nat.totient q : ℝ) := by
      have hc : (((Nat.ceil (2 / ε) + 1 : ℕ)) : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast hK
      push_cast at hc
      exact hc
    linarith
  obtain ⟨δ, hδpos, hδb⟩ := aux_irrational_lower_bound α hα q0 hq0pos
  set L0 : ℕ := 11 ^ 11 + 1 with hL0def
  have hL0big : 2048 ≤ L0 := by rw [hL0def]; norm_num
  set Nbase : ℕ := Nat.ceil (Real.exp ((L0 : ℕ) : ℝ)) + 64 with hNbasedef
  -- the four eventual bounds
  have ev1 : ∀ᶠ N : ℕ in atTop, Nbase ≤ N := Filter.eventually_ge_atTop Nbase
  have ev2 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ 10 / (N : ℝ) < δ :=
    (aux_tendsto_log_pow_div_id 10).eventually (Iio_mem_nhds hδpos)
  have ev3 : ∀ᶠ N : ℕ in atTop,
      C1 * (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) + (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)))
        < ε := by
    have hinv : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-1 : ℝ)) atTop (nhds 0) := by
      have hl : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have h := tendsto_inv_atTop_zero.comp hl
      refine h.congr (fun N => ?_)
      simp only [Function.comp_apply]
      rw [Real.rpow_neg_one]
    have h4 := aux_tendsto_log_pow_mul_rpow_neg 4 (r := (1 / 5 : ℝ)) (by norm_num)
    have hsum : Tendsto (fun N : ℕ => 3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) +
        (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) atTop (nhds 0) := by
      simpa using (hinv.const_mul 3).add h4
    have hfin : Tendsto (fun N : ℕ => C1 * (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) +
        (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)))) atTop (nhds 0) := by
      simpa using hsum.const_mul C1
    exact hfin.eventually (Iio_mem_nhds hε)
  have ev4 : ∀ᶠ N : ℕ in atTop,
      (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
        (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
          2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) < ε / 2 := by
    have hexp0 := aux_tendsto_exp_neg_sqrt 0 hc2
    have hexp10 := aux_tendsto_exp_neg_sqrt 10 hc2
    have hdiv1 : Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
      refine (aux_tendsto_log_pow_div_rpow 1 (r := (1 / 2 : ℝ)) (by norm_num)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      rw [Real.sqrt_eq_rpow, pow_one]
    have hdiv11 : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 11 / Real.sqrt (N : ℝ)) atTop (nhds 0) := by
      refine (aux_tendsto_log_pow_div_rpow 11 (r := (1 / 2 : ℝ)) (by norm_num)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
      rw [Real.sqrt_eq_rpow]
    have e1 : Tendsto (fun N : ℕ => C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)))
        atTop (nhds 0) := by
      have h := hexp0.const_mul C2
      simpa using h
    have e2 : Tendsto (fun N : ℕ => C2 * (2 * Real.pi) *
        ((Real.log (N : ℝ)) ^ 10 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2))))
        atTop (nhds 0) := by
      have h := hexp10.const_mul (C2 * (2 * Real.pi))
      simpa using h
    have e3 : Tendsto (fun N : ℕ => 2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ))) atTop (nhds 0) := by
      have h := hdiv1.const_mul 2
      simpa using h
    have e4 : Tendsto (fun N : ℕ => 2 * (2 * Real.pi) *
        ((Real.log (N : ℝ)) ^ 11 / Real.sqrt (N : ℝ))) atTop (nhds 0) := by
      have h := hdiv11.const_mul (2 * (2 * Real.pi))
      simpa using h
    have htot : Tendsto (fun N : ℕ => (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
        (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
          2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ))) atTop (nhds 0) := by
      have hsum : Tendsto (fun N : ℕ =>
          C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
          C2 * (2 * Real.pi) * ((Real.log (N : ℝ)) ^ 10 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2))) +
          2 * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) +
          2 * (2 * Real.pi) * ((Real.log (N : ℝ)) ^ 11 / Real.sqrt (N : ℝ))) atTop (nhds 0) := by
        simpa using ((e1.add e2).add e3).add e4
      refine hsum.congr (fun N => ?_)
      ring
    exact htot.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  have hev : ∀ᶠ N : ℕ in atTop,
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ / (N : ℝ) < ε := by
    filter_upwards [ev1, ev2, ev3, ev4] with N hNbase h2N h3N h4N
    have hN64 : 64 ≤ N := by
      have h64 : 64 ≤ Nbase := by rw [hNbasedef]; omega
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have hNexp : Real.exp ((L0 : ℕ) : ℝ) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (Real.exp ((L0 : ℕ) : ℝ)) ≤ N := by
        have h := hNbase; rw [hNbasedef] at h; omega
      have h2 := Nat.le_ceil (Real.exp ((L0 : ℕ) : ℝ))
      have h3 : ((Nat.ceil (Real.exp ((L0 : ℕ) : ℝ)) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have hLge : ((L0 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
      rw [Real.le_log_iff_exp_le hNpos]
      exact hNexp
    have hL2048 : (2048 : ℝ) ≤ Real.log (N : ℝ) := by
      have h : (2048 : ℝ) ≤ ((L0 : ℕ) : ℝ) := by exact_mod_cast hL0big
      linarith
    have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
    have hLpos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hL10pos : (0 : ℝ) < (Real.log (N : ℝ)) ^ 10 := by positivity
    have hL11ge : (11 : ℝ) ^ 11 ≤ Real.log (N : ℝ) := by
      have h1 : ((11 : ℕ) ^ 11 : ℕ) ≤ L0 := by rw [hL0def]; omega
      have h2 : (((11 : ℕ) ^ 11 : ℕ) : ℝ) ≤ ((L0 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : (((11 : ℕ) ^ 11 : ℕ) : ℝ) = (11 : ℝ) ^ 11 := by push_cast; ring
      linarith
    have hexpL : (Real.log (N : ℝ)) ^ 10 ≤ Real.exp (Real.log (N : ℝ)) := by
      have h1 : Real.log (N : ℝ) / 11 ≤ Real.exp (Real.log (N : ℝ) / 11) := by
        linarith [Real.add_one_le_exp (Real.log (N : ℝ) / 11)]
      have h2 : (Real.log (N : ℝ) / 11) ^ 11 ≤ Real.exp (Real.log (N : ℝ)) := by
        have h3 : (Real.log (N : ℝ) / 11) ^ 11 ≤ (Real.exp (Real.log (N : ℝ) / 11)) ^ 11 :=
          pow_le_pow_left₀ (by positivity) h1 11
        have h4 : Real.exp (Real.log (N : ℝ) / 11) ^ 11 = Real.exp (Real.log (N : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        linarith
      have h5 : (Real.log (N : ℝ)) ^ 10 ≤ (Real.log (N : ℝ) / 11) ^ 11 := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (11 : ℝ) ^ 11)]
        calc (Real.log (N : ℝ)) ^ 10 * (11 : ℝ) ^ 11
              ≤ (Real.log (N : ℝ)) ^ 10 * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_left hL11ge (by positivity)
          _ = (Real.log (N : ℝ)) ^ 11 := by ring
      linarith
    have hNgeL : (Real.log (N : ℝ)) ^ 10 ≤ (N : ℝ) := by
      have h : Real.exp (Real.log (N : ℝ)) = (N : ℝ) := Real.exp_log hNpos
      linarith
    -- Dirichlet
    set Q : ℕ := Nat.ceil ((N : ℝ) / (Real.log (N : ℝ)) ^ 10) with hQdef
    have hQpos : 0 < Q := by
      rw [hQdef, Nat.ceil_pos]
      positivity
    have hQge : (N : ℝ) / (Real.log (N : ℝ)) ^ 10 ≤ (Q : ℝ) := by
      rw [hQdef]; exact Nat.le_ceil _
    have hQlt : (Q : ℝ) < (N : ℝ) / (Real.log (N : ℝ)) ^ 10 + 1 := by
      rw [hQdef]; exact Nat.ceil_lt_add_one (by positivity)
    have hQle2 : (Q : ℝ) ≤ 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 10) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 10 := by
        rw [le_div_iff₀ hL10pos]; linarith
      linarith
    obtain ⟨a, q, hq1, hqQ, hcop, hβ0⟩ := aux_dirichlet α hQpos
    have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hqQr : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have hbeta : |α - (a : ℝ) / (q : ℝ)| ≤ (Real.log (N : ℝ)) ^ 10 / (N : ℝ) := by
      refine hβ0.trans ?_
      have hden : (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 * ((Q : ℝ) * (q : ℝ)) := by
        have h1 : (N : ℝ) ≤ (Q : ℝ) * (Real.log (N : ℝ)) ^ 10 := by
          have h2 := mul_le_mul_of_nonneg_right hQge hL10pos.le
          rwa [div_mul_cancel₀ _ hL10pos.ne'] at h2
        have h3 : (Q : ℝ) * (Real.log (N : ℝ)) ^ 10 ≤ (Q : ℝ) * (q : ℝ) * (Real.log (N : ℝ)) ^ 10 := by
          have h4 : (Q : ℝ) * 1 ≤ (Q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_left hq1r (Nat.cast_nonneg Q)
          nlinarith [hL10pos, h4, hq1r]
        linarith
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (Q : ℝ) * (q : ℝ)) hNpos]
      linarith
    by_cases hbig : (Real.log (N : ℝ)) ^ 10 < (q : ℝ)
    · -- minor arc
      have hβq2 : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ)) ^ 2 := by
        refine hβ0.trans ?_
        have hqq : (q : ℝ) ^ 2 ≤ (Q : ℝ) * (q : ℝ) := by nlinarith [hq1r, hqQr]
        exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (q : ℝ) ^ 2) hqq
      have hS := hH1 N q a α (by omega : 2 ≤ N) hq1 hcop hβq2
      have hsqr : (Real.log (N : ℝ)) ^ 5 < Real.sqrt (q : ℝ) := by
        have h1 : ((Real.log (N : ℝ)) ^ 5) ^ 2 < (q : ℝ) := by
          rw [show ((Real.log (N : ℝ)) ^ 5) ^ 2 = (Real.log (N : ℝ)) ^ 10 by ring]
          exact hbig
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ 5)]
        exact Real.sqrt_lt_sqrt (by positivity) h1
      have hT1 : (Real.log (N : ℝ)) ^ 4 / Real.sqrt (q : ℝ) ≤ (Real.log (N : ℝ)) ^ (-1 : ℝ) := by
        have h1 : (1 : ℝ) / Real.sqrt (q : ℝ) ≤ 1 / (Real.log (N : ℝ)) ^ 5 :=
          one_div_le_one_div_of_le (by positivity) hsqr.le
        have h2 : (Real.log (N : ℝ)) ^ 4 * (1 / (Real.log (N : ℝ)) ^ 5) = (Real.log (N : ℝ)) ^ (-1 : ℝ) := by
          rw [mul_one_div, ← Real.rpow_natCast (Real.log (N : ℝ)) 4,
            ← Real.rpow_natCast (Real.log (N : ℝ)) 5, ← Real.rpow_sub hLpos]
          norm_num
        calc (Real.log (N : ℝ)) ^ 4 / Real.sqrt (q : ℝ) = (Real.log (N : ℝ)) ^ 4 * (1 / Real.sqrt (q : ℝ)) := by
              rw [mul_one_div]
          _ ≤ (Real.log (N : ℝ)) ^ 4 * (1 / (Real.log (N : ℝ)) ^ 5) := by gcongr
          _ = (Real.log (N : ℝ)) ^ (-1 : ℝ) := h2
      have hT3 : Real.sqrt ((N : ℝ) * (q : ℝ)) / (N : ℝ) ≤ 2 / (Real.log (N : ℝ)) ^ 5 := by
        have h3a : Real.sqrt ((N : ℝ) * (q : ℝ)) / (N : ℝ) = Real.sqrt ((q : ℝ) / (N : ℝ)) := by
          have h1 : Real.sqrt ((N : ℝ) * (q : ℝ)) / (N : ℝ) =
              Real.sqrt (((N : ℝ) * (q : ℝ)) / ((N : ℝ) * (N : ℝ))) := by
            rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ (N : ℝ) * (q : ℝ)) ((N : ℝ) * (N : ℝ)),
              Real.sqrt_mul_self hNpos.le]
          rw [h1]
          congr 1
          field_simp
        have hqN : (q : ℝ) / (N : ℝ) ≤ (Q : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hqQr hNpos.le
        have hQN : (Q : ℝ) / (N : ℝ) ≤ 2 / (Real.log (N : ℝ)) ^ 10 := by
          rw [div_le_div_iff₀ hNpos hL10pos]
          have h := mul_le_mul_of_nonneg_right hQle2 hL10pos.le
          have h' : 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 10) * (Real.log (N : ℝ)) ^ 10 = 2 * (N : ℝ) := by
            field_simp
          linarith
        have hsqrt : Real.sqrt ((q : ℝ) / (N : ℝ)) ≤ Real.sqrt (2 / (Real.log (N : ℝ)) ^ 10) :=
          Real.sqrt_le_sqrt (le_trans hqN hQN)
        have hsqrt2 : Real.sqrt (2 / (Real.log (N : ℝ)) ^ 10) = Real.sqrt 2 / (Real.log (N : ℝ)) ^ 5 := by
          rw [show (2 : ℝ) / (Real.log (N : ℝ)) ^ 10 = 2 / ((Real.log (N : ℝ)) ^ 5) ^ 2 by ring,
            Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (by positivity)]
        rw [hsqrt2] at hsqrt
        have hsqrtle : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h2 : Real.sqrt 2 / (Real.log (N : ℝ)) ^ 5 ≤ 2 / (Real.log (N : ℝ)) ^ 5 :=
          div_le_div_of_nonneg_right hsqrtle (by positivity)
        rw [h3a]
        exact hsqrt.trans h2
      have hfin : ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
          ≤ C1 * (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) + (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
            (N : ℝ) := by
        refine hS.trans ?_
        have hinner : ((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((N : ℝ) * (q : ℝ))) *
            (Real.log (N : ℝ)) ^ 4
            ≤ (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) + (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
              (N : ℝ) := by
          have hA : (N : ℝ) / Real.sqrt (q : ℝ) * (Real.log (N : ℝ)) ^ 4 ≤ (N : ℝ) / Real.log (N : ℝ) := by
            calc (N : ℝ) / Real.sqrt (q : ℝ) * (Real.log (N : ℝ)) ^ 4
                = (N : ℝ) * ((Real.log (N : ℝ)) ^ 4 / Real.sqrt (q : ℝ)) := by ring
              _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ (-1 : ℝ) := by
                  exact mul_le_mul_of_nonneg_left hT1 (le_of_lt hNpos)
              _ = (N : ℝ) / Real.log (N : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
          have hD : Real.sqrt ((N : ℝ) * (q : ℝ)) * (Real.log (N : ℝ)) ^ 4 ≤
              2 * ((N : ℝ) / Real.log (N : ℝ)) := by
            calc Real.sqrt ((N : ℝ) * (q : ℝ)) * (Real.log (N : ℝ)) ^ 4
                = (Real.sqrt ((N : ℝ) * (q : ℝ)) / (N : ℝ)) * ((Real.log (N : ℝ)) ^ 4 * (N : ℝ)) := by
                  field_simp
              _ ≤ (2 / (Real.log (N : ℝ)) ^ 5) * ((Real.log (N : ℝ)) ^ 4 * (N : ℝ)) :=
                  mul_le_mul_of_nonneg_right hT3 (by positivity)
              _ = 2 * ((N : ℝ) / Real.log (N : ℝ)) := by
                  field_simp
          have hC : (N : ℝ) ^ (4 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 4 =
              (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) := by
            have h1 : (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) := by
              have ha : (4 / 5 : ℝ) = -(1 / 5 : ℝ) + 1 := by norm_num
              rw [ha, Real.rpow_add hNpos, Real.rpow_one]
            rw [h1]; ring
          have hexp : ((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((N : ℝ) * (q : ℝ))) *
              (Real.log (N : ℝ)) ^ 4
              = (N : ℝ) / Real.sqrt (q : ℝ) * (Real.log (N : ℝ)) ^ 4 +
                (N : ℝ) ^ (4 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 4 +
                Real.sqrt ((N : ℝ) * (q : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by ring
          have hR : (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) + (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) *
              (N : ℝ) = 3 * ((N : ℝ) / Real.log (N : ℝ)) +
                (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ)) * (N : ℝ) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
          rw [hexp, hR, hC]
          linarith [hA, hD]
        have hC1nn : (0 : ℝ) ≤ C1 := by linarith
        calc C1 * ((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt ((N : ℝ) * (q : ℝ))) *
              (Real.log (N : ℝ)) ^ 4
            = C1 * (((N : ℝ) / Real.sqrt (q : ℝ) + (N : ℝ) ^ (4 / 5 : ℝ) +
                Real.sqrt ((N : ℝ) * (q : ℝ))) * (Real.log (N : ℝ)) ^ 4) := by ring
          _ ≤ C1 * ((3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) +
                (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hinner hC1nn
          _ = C1 * (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) +
                (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (N : ℝ) := by ring
      rw [div_lt_iff₀ hNpos]
      calc ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖
          ≤ C1 * (3 * (Real.log (N : ℝ)) ^ (-1 : ℝ) +
              (Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-(1 / 5 : ℝ))) * (N : ℝ) := hfin
        _ < ε * (N : ℝ) := mul_lt_mul_of_pos_right h3N hNpos
    · -- major arc
      have hqle : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 := not_lt.mp hbig
      have hqgt : q0 ≤ q := by
        by_contra hlt
        have hqle0 : q ≤ q0 := by omega
        have h1 := hδb a q hq1 hqle0
        have h2 := hbeta
        linarith [h2N]
      have hcoeff : ‖(ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)‖ ≤ ε / 2 := by
        have h1 := hphi q hqgt
        have h1' : 2 ≤ (Nat.totient q : ℝ) * ε := (div_le_iff₀ hε).mp h1
        have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by nlinarith [hε, h1']
        have h2 : 1 / (Nat.totient q : ℝ) ≤ ε / 2 := by
          rw [div_le_div_iff₀ hphi_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        exact (aux_norm_coeff q hq1).trans h2
      set β : ℝ := α - (a : ℝ) / (q : ℝ) with hβdef
      have hβabs : |β| ≤ (Real.log (N : ℝ)) ^ 10 / (N : ℝ) := by rw [hβdef]; exact hbeta
      have hβN : |β| * (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 := by
        have h := mul_le_mul_of_nonneg_right hβabs (le_of_lt hNpos)
        rwa [div_mul_cancel₀ _ hNpos.ne'] at h
      set M : ℂ := (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ) with hMdef
      have hMcoeff : ‖M‖ ≤ ε / 2 := by rw [hMdef]; exact hcoeff
      let z : ℕ → ℂ := fun n => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ))
      let g : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * (n : ℂ))
      have hSsum : (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ)))
          = ∑ n ∈ Finset.Icc 1 N, z n * g n := by
        apply Finset.sum_congr rfl
        intro n hn
        have hab : β + (a : ℝ) / (q : ℝ) = α := by rw [hβdef]; ring
        have h := aux_exp_phase_add β ((a : ℝ) / (q : ℝ)) n
        rw [hab] at h
        calc (ArithmeticFunction.vonMangoldt n : ℂ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))
            = (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (n : ℂ)) *
                  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) * (n : ℂ))) := by
                rw [← h]
          _ = z n * g n := by simp only [z, g]; ring
      have hvariation : ∀ i : ℕ, ‖z (i + 1) - z i‖ ≤ 2 * Real.pi * |β| := by
        intro i
        have hstep : z (i + 1) - z i =
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (i : ℂ)) *
              (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ)) - 1) := by
          simp only [z]
          exact aux_exp_phase_step β i
        rw [hstep, norm_mul]
        have hz1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (i : ℂ))‖ = 1 :=
          aux_norm_exp_phase β i
        rw [hz1, one_mul]
        exact aux_norm_exp_phase_sub_one β
      have hE : ∀ i : ℕ, 1 ≤ i → i ≤ N →
          ‖(∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ)‖ ≤
            C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
              2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        intro i hi1 hiN
        by_cases hsmall : (i : ℝ) ^ 2 < (N : ℝ)
        · -- trivial bound
          have hA : ‖∑ n ∈ Finset.Icc 1 i, g n‖ ≤ (i : ℝ) * Real.log (i : ℝ) :=
            aux_norm_sum_le i (((a : ℝ) / (q : ℝ) : ℝ))
          have hMnorm : ‖M‖ ≤ 1 := by
            rw [hMdef]
            refine (aux_norm_coeff q hq1).trans ?_
            have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
              exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
            rw [div_le_one (by linarith)]
            exact hphi1
          have hMi : ‖M * (i : ℂ)‖ ≤ (i : ℝ) := by
            rw [norm_mul, Complex.norm_natCast]
            calc ‖M‖ * (i : ℝ) ≤ 1 * (i : ℝ) := by gcongr
              _ = (i : ℝ) := one_mul _
          have hlogi : Real.log (i : ℝ) ≤ Real.log (N : ℝ) := by
            refine Real.log_le_log (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast hiN)
          have hile : (i : ℝ) ≤ Real.sqrt (N : ℝ) := by
            rw [← Real.sqrt_sq (Nat.cast_nonneg i)]
            exact (Real.sqrt_lt_sqrt (by positivity) hsmall).le
          have hlogi0 : 0 ≤ Real.log (i : ℝ) := Real.log_nonneg (by exact_mod_cast hi1)
          have h1 : ‖(∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ)‖ ≤ (i : ℝ) * Real.log (i : ℝ) + (i : ℝ) := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hA, hMi]
          have h2 : (i : ℝ) * Real.log (i : ℝ) + (i : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
            have hmul : (i : ℝ) * Real.log (i : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) :=
              mul_le_mul hile hlogi hlogi0 (by positivity)
            nlinarith [hile, hL1, Real.sqrt_nonneg (N : ℝ)]
          have hBnn : (0 : ℝ) ≤ C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) := by
            have hC2nn : (0 : ℝ) ≤ C2 := le_of_lt hC2
            positivity
          linarith
        · -- H2 applies at u = i
          push_neg at hsmall
          have hi2 : 2 ≤ i := by
            by_contra h
            have hi_le : i ≤ 1 := by omega
            have hiR : (i : ℝ) ≤ 1 := by exact_mod_cast hi_le
            nlinarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i, hsmall, hN4]
          have hlogs : Real.log (N : ℝ) / 2 ≤ Real.log (i : ℝ) := by
            have h1 : Real.sqrt (N : ℝ) ≤ (i : ℝ) := by
              rw [← Real.sqrt_sq (Nat.cast_nonneg i)]
              exact Real.sqrt_le_sqrt hsmall
            have h2 := Real.log_le_log (Real.sqrt_pos.mpr hNpos) h1
            rwa [Real.log_sqrt hNpos.le] at h2
          have hqcond : (q : ℝ) ≤ (Real.log (i : ℝ)) ^ (11 : ℝ) := by
            have hlow : (Real.log (N : ℝ)) ^ 10 ≤ (Real.log (i : ℝ)) ^ 11 := by
              have a1 : (Real.log (N : ℝ) / 2) ^ 11 ≤ (Real.log (i : ℝ)) ^ 11 :=
                pow_le_pow_left₀ (by positivity) hlogs 11
              have a2 : (Real.log (N : ℝ)) ^ 10 ≤ (Real.log (N : ℝ) / 2) ^ 11 := by
                rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 11)]
                have h2p : (2 : ℝ) ^ 11 ≤ Real.log (N : ℝ) := by
                  rw [show (2 : ℝ) ^ 11 = 2048 by norm_num]
                  exact hL2048
                calc (Real.log (N : ℝ)) ^ 10 * (2 : ℝ) ^ 11
                    ≤ (Real.log (N : ℝ)) ^ 10 * Real.log (N : ℝ) :=
                      mul_le_mul_of_nonneg_left h2p (by positivity)
                  _ = (Real.log (N : ℝ)) ^ 11 := by ring
              linarith
            calc (q : ℝ) ≤ (Real.log (N : ℝ)) ^ 10 := hqle
              _ ≤ (Real.log (i : ℝ)) ^ 11 := hlow
              _ = (Real.log (i : ℝ)) ^ (11 : ℝ) := (Real.rpow_natCast _ _).symm
          have h2app := hH2 i q a hi2 hq1 hqcond hcop
          have h2app' : ‖(∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ)‖ ≤
              C2 * (i : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (i : ℝ))) := by
            rw [hMdef]
            exact h2app
          have hNle : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hiN
          have hexple : Real.exp (-c2 * Real.sqrt (Real.log (i : ℝ))) ≤
              Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsq : Real.sqrt (Real.log (N : ℝ) / 2) ≤ Real.sqrt (Real.log (i : ℝ)) :=
              Real.sqrt_le_sqrt hlogs
            nlinarith [hc2, hsq]
          have h1 : C2 * (i : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (i : ℝ)))
              ≤ C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) := by
            have hC2nn : (0 : ℝ) ≤ C2 := le_of_lt hC2
            exact mul_le_mul (mul_le_mul_of_nonneg_left hNle hC2nn) hexple
              (Real.exp_pos _).le (by positivity)
          have hBnn : (0 : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by positivity
          linarith [h2app', h1]
      have hdecomp := aux_abel_decomp g z M N (by omega : 1 ≤ N)
      have hZ : ‖∑ n ∈ Finset.Icc 1 N, z n‖ ≤ (N : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ n ∈ Finset.Icc 1 N, ‖z n‖ ≤ 1 := fun n _ => by
          simp only [z]; exact (aux_norm_exp_phase β n).le
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      have hSbound : ‖∑ n ∈ Finset.Icc 1 N, z n * g n‖ ≤
          ‖M‖ * (N : ℝ) + (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
            (C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
              2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
        rw [hdecomp]
        have hb1 : ‖M * (∑ n ∈ Finset.Icc 1 N, z n)‖ ≤ ‖M‖ * (N : ℝ) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hZ (norm_nonneg M)
        have hb2 : ‖z N * ((∑ n ∈ Finset.Icc 1 N, g n) - M * (N : ℂ))‖ ≤
            C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
              2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
          rw [norm_mul]
          have hzN : ‖z N‖ = 1 := by simp only [z]; exact aux_norm_exp_phase β N
          rw [hzN, one_mul]
          exact hE N (by omega) le_rfl
        have hb3 : ‖∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) *
            ((∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ))‖ ≤
            2 * Real.pi * (Real.log (N : ℝ)) ^ 10 *
              (C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ i ∈ Finset.Icc 1 (N - 1),
              ‖(z (i + 1) - z i) * ((∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ))‖ ≤
                2 * Real.pi * |β| *
                  (C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                    2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
            intro i hi
            rw [norm_mul]
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hiN : i ≤ N := by have := (Finset.mem_Icc.mp hi).2; omega
            refine mul_le_mul (hvariation i) (hE i hi1 hiN) (norm_nonneg _) ?_
            positivity
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcardN : (Finset.Icc 1 (N - 1)).card ≤ N := by rw [Nat.card_Icc]; omega
          have hcardR : ((Finset.Icc 1 (N - 1)).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcardN
          have hBnn : (0 : ℝ) ≤ 2 * Real.pi * |β| *
              (C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by positivity
          calc ((Finset.Icc 1 (N - 1)).card : ℝ) * (2 * Real.pi * |β| * (C2 * (N : ℝ) *
                Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)))
              ≤ (N : ℝ) * (2 * Real.pi * |β| * (C2 * (N : ℝ) *
                  Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))) :=
                mul_le_mul_of_nonneg_right hcardR hBnn
            _ = 2 * Real.pi * (|β| * (N : ℝ)) * (C2 * (N : ℝ) *
                  Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by ring
            _ ≤ 2 * Real.pi * (Real.log (N : ℝ)) ^ 10 * (C2 * (N : ℝ) *
                  Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) := by
                have hmul := mul_le_mul_of_nonneg_right hβN (by positivity : (0 : ℝ) ≤ C2 * (N : ℝ) *
                  Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) + 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ))
                nlinarith [Real.pi_pos]
        have htri := norm_sub_le (M * (∑ n ∈ Finset.Icc 1 N, z n) +
            z N * ((∑ n ∈ Finset.Icc 1 N, g n) - M * (N : ℂ)))
          (∑ i ∈ Finset.Icc 1 (N - 1), (z (i + 1) - z i) * ((∑ n ∈ Finset.Icc 1 i, g n) - M * (i : ℂ)))
        have hadd := norm_add_le (M * (∑ n ∈ Finset.Icc 1 N, z n))
          (z N * ((∑ n ∈ Finset.Icc 1 N, g n) - M * (N : ℂ)))
        linarith [htri, hadd, hb1, hb2, hb3]
      have hfinal : ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))‖ / (N : ℝ) < ε := by
        rw [hSsum]
        have h1 : ‖∑ n ∈ Finset.Icc 1 N, z n * g n‖ / (N : ℝ) ≤ ‖M‖ +
            (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
              (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) := by
          rw [div_le_iff₀ hNpos]
          have hs : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
          have hsq : Real.sqrt (N : ℝ) ≠ 0 := by positivity
          have hB : (2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * (N : ℝ) =
              2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
            field_simp
            nlinarith [hs]
          have hBeq : C2 * (N : ℝ) * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
              2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) =
              (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * (N : ℝ) := by
            rw [add_mul, hB]
            ring
          rw [hBeq] at hSbound
          have hgoal : (‖M‖ + (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
              (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ))) * (N : ℝ)
              = ‖M‖ * (N : ℝ) + (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
                ((C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
                  2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) * (N : ℝ)) := by ring
          rw [hgoal]
          exact hSbound
        have h2 : ‖M‖ + (1 + 2 * Real.pi * (Real.log (N : ℝ)) ^ 10) *
            (C2 * Real.exp (-c2 * Real.sqrt (Real.log (N : ℝ) / 2)) +
              2 * Real.log (N : ℝ) / Real.sqrt (N : ℝ)) < ε := by
          linarith [hMcoeff, h4N]
        linarith
      exact hfinal
  have hev2 : ∀ᶠ N : ℕ in atTop,
      dist ((∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (n : ℂ))) / (N : ℂ)) 0 < ε := by
    filter_upwards [hev] with N hN
    rwa [dist_zero_right, norm_div, Complex.norm_natCast]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev2
  exact ⟨N0, hN0⟩


end OMA.R_mo_227809_R1
