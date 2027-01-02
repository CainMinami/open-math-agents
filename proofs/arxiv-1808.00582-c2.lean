import OMAStatements.S_arxiv_1808_00582_c2
import Mathlib

/-!
Proof of arxiv-1808.00582-c2. Source of the argument: M. D'Adderio, A. Iraci, A. Vanden Wyngaerd,
The Delta square conjecture, https://arxiv.org/abs/1808.00582 (Theorem 4.8 and Section 8).

Symmetric side. In the basis H̃_μ the alternating sum of the eigenvalues is ∏ (b - t) over the cell
weights b of μ, up to the factor 1 / (1 - t^n); it vanishes unless μ = (n), since otherwise t is a cell
weight. The coefficient of H̃_(n) in ω(p_n) is found by pairing f[X(1-t)] with e_n, which kills the
other H̃_μ. So the sum is h_m[[n]_q] (q;q)_n h_n[X/(1-q)].
Path side. Summing over the decorations of a fixed path gives a product with a zero factor at a rise of
height one; such a rise exists unless the path is the staircase. What remains is a sum over words,
computed by peeling off the first letter.
-/

namespace OMAP
open MvPolynomial OMA.S_arxiv_1808_00582_c2

theorem natinj (K : Type) [Field K] [CharZero K] {A : Type} [CommRing A] [Algebra K A] (n : ℕ) (x y : A) (hxy : ((n + 1 : ℕ) : A) * x = ((n + 1 : ℕ) : A) * y) : x = y := by
  have h0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h1 : algebraMap K A (((n + 1 : ℕ) : K)⁻¹) * ((n + 1 : ℕ) : A) = 1 := by
    rw [← map_natCast (algebraMap K A), ← map_mul, inv_mul_cancel₀ h0, map_one]
  calc x = (algebraMap K A (((n + 1 : ℕ) : K)⁻¹) * ((n + 1 : ℕ) : A)) * x := by rw [h1, one_mul]
    _ = (algebraMap K A (((n + 1 : ℕ) : K)⁻¹) * ((n + 1 : ℕ) : A)) * y := by
        rw [mul_assoc, hxy, mul_assoc]
    _ = y := by rw [h1, one_mul]

section ser
variable {K : Type} [Field K] [CharZero K] {A : Type} [CommRing A] [Algebra K A]

/-- values of `h_n` at an alphabet -/
noncomputable def hv (p : ℕ → A) (n : ℕ) : A := aeval (R := K) p (h K n)

theorem hv_zero (p : ℕ → A) : hv (K := K) p 0 = 1 := by
  simp [hv, h]

theorem hv_succ (p : ℕ → A) (n : ℕ) :
    ((n + 1 : ℕ) : A) * hv (K := K) p (n + 1) =
      ∑ i ∈ Finset.range (n + 1), p i * hv (K := K) p (n - i) := by
  have h0 : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Finset.sum_range]
  simp only [hv]
  rw [h, map_mul, ← mul_assoc]
  have : ((n + 1 : ℕ) : A) * aeval (R := K) p (C ((n + 1 : ℕ) : K)⁻¹) = 1 := by
    rw [aeval_C, ← map_natCast (algebraMap K A), ← map_mul, mul_inv_cancel₀ h0, map_one]
  rw [this, one_mul, map_sum]
  simp

theorem uniq (p : ℕ → A) (F : ℕ → A) (F0 : F 0 = 1)
    (Fs : ∀ n, ((n + 1 : ℕ) : A) * F (n + 1) = ∑ i ∈ Finset.range (n + 1), p i * F (n - i)) :
    ∀ n, hv (K := K) p n = F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hv_zero, F0]
    | succ n =>
      apply natinj K n
      rw [hv_succ, Fs]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (n - i) (by omega)]

noncomputable def gs (p : ℕ → A) : PowerSeries A := PowerSeries.mk (hv (K := K) p)

theorem gs_deriv (p : ℕ → A) :
    PowerSeries.derivative A (gs (K := K) p) = PowerSeries.mk p * gs (K := K) p := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [gs, PowerSeries.coeff_mk]
  rw [← hv_succ]; push_cast; ring

theorem gs_uniq (p : ℕ → A) (F : PowerSeries A) (F0 : PowerSeries.coeff 0 F = 1)
    (Fs : PowerSeries.derivative A F = PowerSeries.mk p * F) : gs (K := K) p = F := by
  ext n
  rw [gs, PowerSeries.coeff_mk]
  refine uniq p (fun n => PowerSeries.coeff n F) F0 (fun n => ?_) n
  have := congrArg (PowerSeries.coeff n) Fs
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
  simp only [PowerSeries.coeff_mk] at this
  rw [← this]; push_cast; ring

theorem gs_add (p p' : ℕ → A) :
    gs (K := K) (fun i => p i + p' i) = gs (K := K) p * gs (K := K) p' := by
  apply gs_uniq
  · simp [PowerSeries.coeff_mul, gs, hv_zero]
  · rw [Derivation.leibniz, gs_deriv, gs_deriv]
    have : (PowerSeries.mk fun i => p i + p' i) = PowerSeries.mk p + PowerSeries.mk p' := by
      ext n; simp
    rw [this]; simp only [smul_eq_mul]; ring

theorem gs_zero : gs (K := K) (fun _ => (0 : A)) = 1 := by
  apply gs_uniq
  · simp
  · rw [← map_one (PowerSeries.C (R := A)), PowerSeries.derivative_C]
    have : (PowerSeries.mk fun _ => (0 : A)) = 0 := by ext n; simp
    rw [this, zero_mul]

theorem gs_sum {ι : Type} (s : Finset ι) (p : ι → ℕ → A) :
    gs (K := K) (fun i => ∑ b ∈ s, p b i) = ∏ b ∈ s, gs (K := K) (p b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gs_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih, ← gs_add]
    congr 1; ext i; rw [Finset.sum_insert ha]

theorem gs_list {ι : Type} (s : List ι) (p : ι → ℕ → A) :
    gs (K := K) (fun i => (s.map fun b => p b i).sum) = (s.map fun b => gs (K := K) (p b)).prod := by
  induction s with
  | nil => simp [gs_zero]
  | cons a s ih => simp only [List.map_cons, List.sum_cons, List.prod_cons, gs_add, ih]

theorem gs_scale (c : A) (p : ℕ → A) :
    gs (K := K) (fun i => c ^ (i + 1) * p i) = PowerSeries.rescale c (gs (K := K) p) := by
  ext n
  rw [gs, PowerSeries.coeff_mk, PowerSeries.coeff_rescale, gs, PowerSeries.coeff_mk]
  refine uniq _ (fun n => c ^ n * hv (K := K) p n) (by simp [hv_zero]) (fun n => ?_) n
  have : ((n + 1 : ℕ) : A) * (c ^ (n + 1) * hv (K := K) p (n + 1)) =
    c ^ (n + 1) * (((n + 1 : ℕ) : A) * hv (K := K) p (n + 1)) := by ring
  rw [this, hv_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  obtain ⟨j, rfl⟩ : ∃ j, n = i + j := ⟨n - i, by omega⟩
  rw [show i + j - i = j by omega]
  ring

theorem gs_letter (x : A) :
    gs (K := K) (fun i => x ^ (i + 1)) * (1 - PowerSeries.C x * PowerSeries.X) = 1 := by
  have h1 : gs (K := K) (fun i => x ^ (i + 1)) = PowerSeries.mk fun n => x ^ n := by
    ext n
    rw [gs, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine uniq _ (fun n => x ^ n) (by simp) (fun n => ?_) n
    rw [Finset.sum_congr rfl (g := fun _ => x ^ (n + 1))]
    · simp
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [← pow_add]; congr 1; omega
  rw [h1]
  ext n
  rw [mul_sub, mul_one, mul_comm (PowerSeries.C x), ← mul_assoc]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, pow_succ]

theorem gs_negletter (x : A) :
    gs (K := K) (fun i => -(x ^ (i + 1))) = 1 - PowerSeries.C x * PowerSeries.X := by
  have h1 : gs (K := K) (fun i => x ^ (i + 1)) * gs (K := K) (fun i => -(x ^ (i + 1))) = 1 := by
    rw [← gs_add, ← gs_zero (K := K)]; congr 1; ext i; ring
  calc gs (K := K) (fun i => -(x ^ (i + 1)))
      = gs (K := K) (fun i => -(x ^ (i + 1))) *
        (gs (K := K) (fun i => x ^ (i + 1)) * (1 - PowerSeries.C x * PowerSeries.X)) := by
          rw [gs_letter, mul_one]
    _ = (gs (K := K) (fun i => x ^ (i + 1)) * gs (K := K) (fun i => -(x ^ (i + 1)))) *
        (1 - PowerSeries.C x * PowerSeries.X) := by ring
    _ = _ := by rw [h1, one_mul]

/-- `(q;q)_n` -/
def Q (q : K) (n : ℕ) : K := ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

theorem Q_ne {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (n : ℕ) : Q q n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => hq i

theorem Q_succ (q : K) (n : ℕ) : Q q (n + 1) = Q q n * (1 - q ^ (n + 1)) := by
  rw [Q, Finset.prod_range_succ, Q]

/-- `h_n[y/(1-q)] = y^n/(q;q)_n` -/
theorem hv_geom {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (y : A) (n : ℕ) :
    hv (K := K) (fun i => algebraMap K A (1 - q ^ (i + 1))⁻¹ * y ^ (i + 1)) n =
      algebraMap K A (Q q n)⁻¹ * y ^ n := by
  set p : ℕ → A := fun i => algebraMap K A (1 - q ^ (i + 1))⁻¹ * y ^ (i + 1) with hp
  have h1 : gs (K := K) p * (1 - PowerSeries.C y * PowerSeries.X) =
      PowerSeries.rescale (algebraMap K A q) (gs (K := K) p) := by
    have : gs (K := K) p = gs (K := K) (fun i => y ^ (i + 1)) *
        PowerSeries.rescale (algebraMap K A q) (gs (K := K) p) := by
      rw [← gs_scale, ← gs_add]; congr 1; ext i
      have h2 : (1 - q ^ (i + 1))⁻¹ = 1 + q ^ (i + 1) * (1 - q ^ (i + 1))⁻¹ := by
        have := hq i; field_simp; ring
      simp only [hp]
      conv_lhs => rw [h2]
      rw [map_add, map_mul, map_one, map_pow]; ring
    conv_lhs => rw [this]
    rw [mul_right_comm, gs_letter, one_mul]
  induction n with
  | zero => simp [hv_zero, Q]
  | succ n ih =>
    have h2 := congrArg (PowerSeries.coeff (n + 1)) h1
    rw [mul_sub, mul_one, mul_comm (PowerSeries.C y), ← mul_assoc, map_sub, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_rescale] at h2
    simp only [gs, PowerSeries.coeff_mk] at h2
    have h3 : algebraMap K A (1 - q ^ (n + 1)) * hv (K := K) p (n + 1) = y * hv (K := K) p n := by
      rw [map_sub, map_one, map_pow]; linear_combination h2
    have h4 : hv (K := K) p (n + 1) =
        algebraMap K A (1 - q ^ (n + 1))⁻¹ * (algebraMap K A (1 - q ^ (n + 1)) * hv (K := K) p (n + 1)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hq n), map_one, one_mul]
    rw [h4, h3, ih, Q_succ, mul_inv, map_mul]; ring

/-- `e_n[(1-t)/(1-q)]` -/
theorem hv_T {q t : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (n : ℕ) :
    Q q n * hv (K := K) (fun i => (-1) ^ i * (1 - t ^ (i + 1)) * (1 - q ^ (i + 1))⁻¹) n =
      ∏ i ∈ Finset.range n, (q ^ i - t) := by
  set p : ℕ → K := fun i => (-1) ^ i * (1 - t ^ (i + 1)) * (1 - q ^ (i + 1))⁻¹ with hp
  have h1 : gs (K := K) p * (1 - PowerSeries.C (-t) * PowerSeries.X) =
      (1 - PowerSeries.C (-1 : K) * PowerSeries.X) * PowerSeries.rescale q (gs (K := K) p) := by
    rw [← gs_negletter (K := K), ← gs_negletter (K := K), ← gs_scale, ← gs_add, ← gs_add]
    congr 1; ext i
    have := hq i
    simp only [hp]
    field_simp
    rw [neg_pow t]; ring
  induction n with
  | zero => simp [hv_zero, Q]
  | succ n ih =>
    have h2 := congrArg (PowerSeries.coeff (n + 1)) h1
    rw [mul_sub, mul_one, mul_comm (PowerSeries.C (-t)), ← mul_assoc, map_sub, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_succ_mul_X, sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale] at h2
    simp only [gs, PowerSeries.coeff_mk] at h2
    have h3 : (1 - q ^ (n + 1)) * hv (K := K) p (n + 1) = (q ^ n - t) * hv (K := K) p n := by
      linear_combination h2
    rw [Q_succ, mul_assoc, h3, Finset.prod_range_succ, ← ih]; ring

/-- `h_m[[n+1]_q]` -/
theorem hv_qint {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (n m : ℕ) :
    hv (K := K) (fun i => ((List.range (n + 1)).map fun a => (q ^ a) ^ (i + 1)).sum) m =
      Q q (m + n) / (Q q m * Q q n) := by
  have hQ := Q_ne hq
  have h0 : ∀ n, gs (K := K) (fun i => ((List.range (n + 1)).map fun a => (q ^ a) ^ (i + 1)).sum) =
      PowerSeries.mk fun m => Q q (m + n) / (Q q m * Q q n) := by
    intro n
    induction n with
    | zero =>
      have h1 := gs_letter (K := K) (1 : K)
      have h2 : (PowerSeries.mk fun m => Q q (m + 0) / (Q q m * Q q 0)) *
          (1 - PowerSeries.C (1 : K) * PowerSeries.X) = 1 := by
        ext m
        cases m with
        | zero => simp [Q]
        | succ m =>
          simp [mul_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, hQ,
            show Q q 0 = 1 by simp [Q]]
      have h3 : gs (K := K) (fun i => ((List.range (0 + 1)).map fun a => (q ^ a) ^ (i + 1)).sum) =
          gs (K := K) (fun i => (1 : K) ^ (i + 1)) := by congr 1; ext i; simp
      rw [h3]
      calc _ = gs (K := K) (fun i => (1 : K) ^ (i + 1)) * ((PowerSeries.mk fun m => Q q (m + 0) / (Q q m * Q q 0)) *
          (1 - PowerSeries.C (1 : K) * PowerSeries.X)) := by rw [h2, mul_one]
        _ = (gs (K := K) (fun i => (1 : K) ^ (i + 1)) * (1 - PowerSeries.C (1 : K) * PowerSeries.X)) *
          (PowerSeries.mk fun m => Q q (m + 0) / (Q q m * Q q 0)) := by ring
        _ = _ := by rw [h1, one_mul]
    | succ n ih =>
      have h1 := gs_letter (K := K) (q ^ (n + 1))
      have h3 : gs (K := K) (fun i => ((List.range (n + 1 + 1)).map fun a => (q ^ a) ^ (i + 1)).sum) =
          gs (K := K) (fun i => ((List.range (n + 1)).map fun a => (q ^ a) ^ (i + 1)).sum) *
          gs (K := K) (fun i => (q ^ (n + 1)) ^ (i + 1)) := by
        rw [← gs_add]; congr 1; ext i; rw [List.range_succ (n := n + 1)]; simp
      have h2 : (PowerSeries.mk fun m => Q q (m + (n + 1)) / (Q q m * Q q (n + 1))) *
          (1 - PowerSeries.C (q ^ (n + 1)) * PowerSeries.X) =
          PowerSeries.mk fun m => Q q (m + n) / (Q q m * Q q n) := by
        ext m
        rw [mul_sub, mul_one, mul_comm (PowerSeries.C _), ← mul_assoc, map_sub, PowerSeries.coeff_mul_C]
        cases m with
        | zero => simp [show Q q 0 = 1 by simp [Q], hQ]
        | succ m =>
          rw [PowerSeries.coeff_succ_mul_X]
          simp only [PowerSeries.coeff_mk]
          rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by ring, show m + (n + 1) = m + n + 1 by ring,
            show m + 1 + n = m + n + 1 by ring, Q_succ q (m + n + 1), Q_succ q m, Q_succ q n]
          have a1 := hq m; have a2 := hq n; have a3 := hQ m; have a4 := hQ n
          field_simp
          ring
      rw [h3, ih, ← h2, mul_assoc, mul_comm (1 - _), h1, mul_one]
  have := congrArg (PowerSeries.coeff m) (h0 n)
  simpa [gs] using this

end ser

section words
variable {K : Type} [Field K] [CharZero K] {A : Type} [CommRing A] [Algebra K A] {N : ℕ}

/-- series of `h_n[y/(1-q)]` -/
noncomputable def g1 (q : K) (y : A) : PowerSeries A :=
  PowerSeries.mk fun n => algebraMap K A (Q q n)⁻¹ * y ^ n

noncomputable def G (q : K) (y : Fin N → A) : PowerSeries A := ∏ j, g1 q (y j)

theorem g1_scale {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (y : A) :
    g1 q (algebraMap K A q * y) = g1 q y * (1 - PowerSeries.C y * PowerSeries.X) := by
  ext n
  rw [mul_sub, mul_one, mul_comm (PowerSeries.C _), ← mul_assoc, map_sub, PowerSeries.coeff_mul_C]
  cases n with
  | zero => simp [g1]
  | succ n =>
    rw [PowerSeries.coeff_succ_mul_X]
    simp only [g1, PowerSeries.coeff_mk]
    have h1 : (Q q n)⁻¹ = (1 - q ^ (n + 1)) * (Q q (n + 1))⁻¹ := by
      rw [Q_succ]; have := hq n; have := Q_ne hq n; field_simp
    rw [h1, map_mul, map_sub, map_one, map_pow]; ring

theorem g1_rescale (q : K) (y : A) :
    g1 q (algebraMap K A q * y) = PowerSeries.rescale (algebraMap K A q) (g1 q y) := by
  ext n
  simp only [g1, PowerSeries.coeff_mk, PowerSeries.coeff_rescale]; ring

/-- the letters larger than `j` are multiplied by `q` -/
noncomputable def sc (q : K) (a : Fin (N + 1)) (y : Fin N → A) : Fin N → A :=
  fun b => if a < b.succ then algebraMap K A q * y b else y b

theorem G_all (q : K) (y : Fin N → A) :
    G q (sc q 0 y) = PowerSeries.rescale (algebraMap K A q) (G q y) := by
  rw [G, G, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← g1_rescale]; simp [sc]

theorem G_sc {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (a : Fin (N + 1)) (y : Fin N → A) :
    G q (sc q a y) = G q y * ∏ b with a < Fin.succ b, (1 - PowerSeries.C (y b) * PowerSeries.X) := by
  rw [G, G, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : a < j.succ
  · rw [if_pos hj, ← g1_scale hq]; simp [sc, hj]
  · rw [if_neg hj, mul_one]; simp [sc, hj]

theorem G_tel {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (y : Fin N → A) (n : ℕ) :
    ∑ j : Fin N, y j * PowerSeries.coeff n (G q (sc q j.succ y)) =
      algebraMap K A (1 - q ^ (n + 1)) * PowerSeries.coeff (n + 1) (G q y) := by
  have h1 := Finset.prod_add_ordered (Finset.univ : Finset (Fin N))
    (fun j => 1 - PowerSeries.C (y j) * PowerSeries.X) (fun j => PowerSeries.C (y j) * PowerSeries.X)
  simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at h1
  have h2 : G q y = PowerSeries.rescale (algebraMap K A q) (G q y) +
      ∑ j, PowerSeries.C (y j) * (G q (sc q j.succ y)) * PowerSeries.X := by
    have h3 : PowerSeries.rescale (algebraMap K A q) (G q y) =
        G q y * ∏ b, (1 - PowerSeries.C (y b) * PowerSeries.X) := by
      rw [← G_all, G_sc hq]; simp
    calc G q y = G q y * 1 := (mul_one _).symm
      _ = _ := by
        rw [h1, mul_add, ← h3, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [G_sc hq]
        simp only [Fin.succ_lt_succ_iff]
        ring
  have h4 := congrArg (PowerSeries.coeff (n + 1)) h2
  rw [map_add, map_sum, PowerSeries.coeff_rescale] at h4
  simp only [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul] at h4
  rw [map_sub, map_one, map_pow]
  linear_combination -h4

/-- number of inversions of a word -/
def inv {L : ℕ} (w : Fin L → Fin (N + 1)) : ℕ :=
  (Finset.univ.filter fun p : Fin L × Fin L => p.1 < p.2 ∧ w p.1 < w p.2).card

def zeros {L : ℕ} (w : Fin L → Fin (N + 1)) : ℕ := (Finset.univ.filter fun i => w i = 0).card

noncomputable def ext1 (y : Fin N → A) : Fin (N + 1) → A := fun a => Fin.cases 1 y a

noncomputable def W (q : K) (L m : ℕ) (y : Fin N → A) : A :=
  ∑ w : Fin L → Fin (N + 1), if zeros w = m then algebraMap K A (q ^ inv w) * ∏ i, ext1 y (w i) else 0

theorem zeros_cons {L : ℕ} (a : Fin (N + 1)) (w : Fin L → Fin (N + 1)) :
    zeros (Fin.cons a w : Fin (L + 1) → Fin (N + 1)) = (if a = 0 then 1 else 0) + zeros w := by
  simp only [zeros, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem inv_eq {L : ℕ} (w : Fin L → Fin (N + 1)) :
    inv w = ∑ i, ∑ j, if i < j ∧ w i < w j then 1 else 0 := by
  rw [inv, Finset.card_filter, Fintype.sum_prod_type]

theorem inv_cons {L : ℕ} (a : Fin (N + 1)) (w : Fin L → Fin (N + 1)) :
    inv (Fin.cons a w : Fin (L + 1) → Fin (N + 1)) =
      (∑ j, if a < w j then 1 else 0) + inv w := by
  simp only [inv_eq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp

theorem ext1_sc (q : K) (y : Fin N → A) (a b : Fin (N + 1)) :
    ext1 (sc q a y) b = algebraMap K A q ^ (if a < b then 1 else 0) * ext1 y b := by
  induction b using Fin.cases with
  | zero => simp [ext1]
  | succ b => by_cases h : a < b.succ <;> simp [ext1, sc, h]

theorem weight_cons {L : ℕ} (q : K) (y : Fin N → A) (a : Fin (N + 1)) (w : Fin L → Fin (N + 1)) :
    algebraMap K A (q ^ inv (Fin.cons a w : Fin (L + 1) → Fin (N + 1))) *
      ∏ i, ext1 y ((Fin.cons a w : Fin (L + 1) → Fin (N + 1)) i) =
    ext1 y a * (algebraMap K A (q ^ inv w) * ∏ i, ext1 (sc q a y) (w i)) := by
  simp only [ext1_sc, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, inv_cons,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_add, map_mul, map_pow]; ring

theorem sum_cons {L : ℕ} {B : Type} [AddCommMonoid B] (f : (Fin (L + 1) → Fin (N + 1)) → B) :
    ∑ w, f w = ∑ a, ∑ w : Fin L → Fin (N + 1), f (Fin.cons a w) := by
  rw [← (Fin.consEquiv fun _ : Fin (L + 1) => Fin (N + 1)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem G_coeff_zero (q : K) (y : Fin N → A) : PowerSeries.coeff 0 (G q y) = 1 := by
  simp only [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [G, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [g1, Q]

theorem zeros_le {L : ℕ} (w : Fin L → Fin (N + 1)) : zeros w ≤ L := by
  unfold zeros
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => w i = 0)

theorem W_eq {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (L : ℕ) : ∀ (m n : ℕ), m + n = L →
    ∀ y : Fin N → A, W q L m y = algebraMap K A (Q q L / Q q m) * PowerSeries.coeff n (G q y) := by
  have hQ := Q_ne hq
  induction L with
  | zero =>
    intro m n hmn y
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    rw [G_coeff_zero]
    simp [W, zeros, inv, Q]
  | succ L ih =>
    intro m n hmn y
    rw [W, sum_cons, Fin.sum_univ_succ]
    have h0 : (∑ w : Fin L → Fin (N + 1), if zeros (Fin.cons 0 w : Fin (L + 1) → Fin (N + 1)) = m then
        algebraMap K A (q ^ inv (Fin.cons 0 w : Fin (L + 1) → Fin (N + 1))) *
          ∏ i, ext1 y ((Fin.cons 0 w : Fin (L + 1) → Fin (N + 1)) i) else 0) =
        algebraMap K A (q ^ n * (Q q L * (1 - q ^ m)) / Q q m) * PowerSeries.coeff n (G q y) := by
      simp only [weight_cons, zeros_cons, if_true]
      cases m with
      | zero => simp
      | succ m =>
        have h1 := ih m n (by omega) (sc q 0 y)
        rw [W] at h1
        have h2 : ∀ w : Fin L → Fin (N + 1), (1 + zeros w = m + 1) = (zeros w = m) := fun w => by
          rw [eq_iff_iff]; omega
        simp only [h2]
        have h3 : ext1 y 0 = 1 := by simp [ext1]
        simp only [h3, one_mul]
        rw [h1, G_all, PowerSeries.coeff_rescale, ← map_pow, ← mul_assoc, ← map_mul]
        congr 2
        rw [Q_succ]
        have := hq m; have := hQ m
        field_simp
    have h1 : (∑ j : Fin N, ∑ w : Fin L → Fin (N + 1),
        if zeros (Fin.cons j.succ w : Fin (L + 1) → Fin (N + 1)) = m then
        algebraMap K A (q ^ inv (Fin.cons j.succ w : Fin (L + 1) → Fin (N + 1))) *
          ∏ i, ext1 y ((Fin.cons j.succ w : Fin (L + 1) → Fin (N + 1)) i) else 0) =
        algebraMap K A (Q q L * (1 - q ^ n) / Q q m) * PowerSeries.coeff n (G q y) := by
      simp only [weight_cons, zeros_cons, Fin.succ_ne_zero, if_false, zero_add]
      cases n with
      | zero =>
        rw [pow_zero, sub_self, mul_zero, zero_div, map_zero, zero_mul]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun w _ => if_neg ?_
        have := zeros_le w; omega
      | succ n =>
        have h2 : ∀ j : Fin N, (∑ w : Fin L → Fin (N + 1), if zeros w = m then
            ext1 y j.succ * (algebraMap K A (q ^ inv w) * ∏ i, ext1 (sc q j.succ y) (w i)) else 0) =
            algebraMap K A (Q q L / Q q m) * (y j * PowerSeries.coeff n (G q (sc q j.succ y))) := by
          intro j
          have h3 := ih m n (by omega) (sc q j.succ y)
          rw [W] at h3
          rw [mul_left_comm, ← h3, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          simp only [ext1, Fin.cases_succ, mul_ite, mul_zero]
        rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, G_tel hq, ← mul_assoc, ← map_mul]
        congr 2
        ring
    rw [h0, h1, ← add_mul, ← map_add]
    congr 2
    rw [Q_succ, ← hmn]
    have := hQ m
    field_simp
    ring

/-- words whose first letter is nonzero -/
theorem W_first {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (m n : ℕ) (y : Fin N → A) :
    (∑ w : Fin (m + n + 1) → Fin (N + 1), if zeros w = m ∧ w 0 ≠ 0 then
      algebraMap K A (q ^ inv w) * ∏ i, ext1 y (w i) else 0) =
    algebraMap K A (Q q (m + n) * (1 - q ^ (n + 1)) / Q q m) * PowerSeries.coeff (n + 1) (G q y) := by
  rw [sum_cons, Fin.sum_univ_succ]
  simp only [weight_cons, zeros_cons, Fin.cons_zero, Fin.succ_ne_zero, if_false, zero_add, ne_eq,
    not_true_eq_false, and_false, Finset.sum_const_zero, not_false_eq_true, and_true]
  have h2 : ∀ j : Fin N, (∑ w : Fin (m + n) → Fin (N + 1), if zeros w = m then
      ext1 y j.succ * (algebraMap K A (q ^ inv w) * ∏ i, ext1 (sc q j.succ y) (w i)) else 0) =
      algebraMap K A (Q q (m + n) / Q q m) * (y j * PowerSeries.coeff n (G q (sc q j.succ y))) := by
    intro j
    have h3 := W_eq hq (m + n) m n rfl (sc q j.succ y)
    rw [W] at h3
    rw [mul_left_comm, ← h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [ext1, Fin.cases_succ, mul_ite, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, G_tel hq, ← mul_assoc, ← map_mul]
  congr 2
  ring

end words

section mac
variable {K : Type} [Field K] [CharZero K]

theorem rows_sum {n : ℕ} (μ : n.Partition) : (rows μ).sum = n := by
  have h1 : ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  rw [← Multiset.sum_coe, h1, μ.parts_sum]

theorem rows_pos {n : ℕ} (μ : n.Partition) (a : ℕ) (ha : a ∈ rows μ) : 0 < a :=
  μ.parts_pos ((Multiset.mem_sort _).1 ha)

theorem rows_one {n : ℕ} (hn : 0 < n) : rows (Nat.Partition.indiscrete n) = [n] := by
  rw [rows, Nat.Partition.indiscrete_parts hn.ne']; exact Multiset.sort_singleton _ _

theorem eq_one {n : ℕ} (hn : 0 < n) (μ : n.Partition) (hμ : rows μ = [n]) :
    μ = Nat.Partition.indiscrete n := by
  apply Nat.Partition.ext
  have h1 : ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := Multiset.sort_eq _ _
  rw [Nat.Partition.indiscrete_parts hn.ne', ← h1, hμ]; rfl

theorem rows_cases {n : ℕ} (hn : 0 < n) (μ : n.Partition) (hμ : μ ≠ Nat.Partition.indiscrete n) :
    ∃ a b l, rows μ = a :: b :: l ∧ 0 < a ∧ 0 < b := by
  have hs := rows_sum μ
  have hp := rows_pos μ
  have he := eq_one hn μ
  match hr : rows μ with
  | [] => rw [hr] at hs; simp at hs; omega
  | [a] => rw [hr] at hs; simp at hs; exact absurd (he (by rw [hr, hs])) hμ
  | a :: b :: l =>
    exact ⟨a, b, l, rfl, hp a (by rw [hr]; simp), hp b (by rw [hr]; simp)⟩

theorem cw_length (q t : K) {n : ℕ} (μ : n.Partition) : (cellWeights q t μ).length = n := by
  have h1 : (((rows μ).zipIdx).map Prod.fst) = rows μ := by simp
  rw [cellWeights, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  conv_rhs => rw [← rows_sum μ, ← h1]

theorem cw_one (q t : K) {n : ℕ} (hn : 0 < n) :
    cellWeights q t (Nat.Partition.indiscrete n) = (List.range n).map fun a => q ^ a := by
  rw [cellWeights, rows_one hn]; simp

theorem cw_mem_t (q t : K) {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (hμ : μ ≠ Nat.Partition.indiscrete n) : t ∈ cellWeights q t μ := by
  obtain ⟨a, b, l, hr, ha, hb⟩ := rows_cases hn μ hμ
  rw [cellWeights, hr, List.mem_flatMap]
  refine ⟨(b, 1), by simp, ?_⟩
  rw [List.mem_map]
  exact ⟨0, by simpa using hb, by simp⟩

theorem cw_mem_one (q t : K) {n : ℕ} (hn : 0 < n) (μ : n.Partition) :
    (1 : K) ∈ cellWeights q t μ := by
  by_cases hμ : μ = Nat.Partition.indiscrete n
  · rw [hμ, cw_one q t hn, List.mem_map]; exact ⟨0, by simpa using hn, by simp⟩
  · obtain ⟨a, b, l, hr, ha, hb⟩ := rows_cases hn μ hμ
    rw [cellWeights, hr, List.mem_flatMap]
    refine ⟨(a, 0), by simp, ?_⟩
    rw [List.mem_map]
    exact ⟨0, by simpa using ha, by simp⟩

/-- the series of `e_j` of a finite alphabet -/
noncomputable def EE (A : List K) : PowerSeries K :=
  (A.map fun b => 1 - PowerSeries.C (-b) * PowerSeries.X).prod

theorem evalAt_e (A : List K) (j : ℕ) : evalAt A (e K j) = PowerSeries.coeff j (EE A) := by
  have h1 : evalAt A (e K j) = hv (K := K) (fun i => (A.map fun b => -((-b) ^ (i + 1))).sum) j := by
    rw [e, omega, hv, evalAt, ← AlgHom.comp_apply, comp_aeval]
    congr 2; ext i
    simp only [map_mul, map_pow, map_neg, map_one, aeval_X]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun b _ => ?_
    rw [neg_pow b]; ring
  rw [h1, EE]
  have h2 := gs_list (K := K) A (fun b i => -((-b) ^ (i + 1)))
  simp only [gs_negletter] at h2
  rw [← h2, gs, PowerSeries.coeff_mk]

theorem EE_cons (b : K) (A : List K) (j : ℕ) : PowerSeries.coeff (j + 1) (EE (b :: A)) =
    PowerSeries.coeff (j + 1) (EE A) + b * PowerSeries.coeff j (EE A) := by
  rw [EE, List.map_cons, List.prod_cons, ← EE, sub_mul, one_mul, map_sub, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; ring

theorem EE_zero (A : List K) : PowerSeries.coeff 0 (EE A) = 1 := by
  induction A with
  | nil => simp [EE]
  | cons b A ih =>
    rw [EE, List.map_cons, List.prod_cons, ← EE, sub_mul, one_mul, map_sub, ih]; simp

theorem EE_deg (A : List K) : ∀ j, A.length < j → PowerSeries.coeff j (EE A) = 0 := by
  induction A with
  | nil => intro j hj; rw [EE]; simp [PowerSeries.coeff_one]; simp at hj; omega
  | cons b A ih =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by simp at hj; omega⟩
    simp at hj
    rw [EE_cons, ih _ (by omega), ih _ (by omega)]; ring

theorem EE_sum (z : K) (A : List K) :
    ∑ k ∈ Finset.range (A.length + 1), z ^ k * PowerSeries.coeff (A.length - k) (EE A) =
      (A.map fun b => b + z).prod := by
  induction A with
  | nil => simp [EE]
  | cons b A ih =>
    have h1 : ∑ k ∈ Finset.range (A.length + 1 + 1), z ^ k * PowerSeries.coeff (A.length + 1 - k) (EE A) =
        z * (A.map fun b => b + z).prod := by
      rw [Finset.sum_range_succ', ← ih, Finset.mul_sum, EE_deg A _ (by omega), mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show A.length + 1 - (k + 1) = A.length - k by omega]; ring
    rw [List.length_cons, List.map_cons, List.prod_cons, add_mul, ← h1, ← ih,
      Finset.sum_range_succ _ (A.length + 1), Finset.sum_range_succ _ (A.length + 1), Finset.mul_sum,
      add_comm (∑ i ∈ Finset.range (A.length + 1), b * _), add_right_comm,
      ← Finset.sum_add_distrib, Nat.sub_self, EE_zero, EE_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show A.length + 1 - k = A.length - k + 1 by omega, EE_cons]; ring

theorem tInt_mul (t : K) (j : ℕ) : (1 - t) * tInt t j = 1 - t ^ j := mul_neg_geom_sum t j

theorem alt_sum {t : K} {n : ℕ} (hn : 0 < n) (ht1 : 1 - t ≠ 0) (htn : 1 - t ^ n ≠ 0) (A : List K)
    (hA : A.length = n) (h1 : (1 : K) ∈ A) :
    ∑ k ∈ Finset.range n, (-t) ^ k * (tInt t (n - k) / tInt t n * evalAt A (e K (n - k))) =
      (A.map fun b => b - t).prod / (1 - t ^ n) := by
  have hT : tInt t n ≠ 0 := by
    intro h; apply htn; rw [← tInt_mul, h, mul_zero]
  have e1 := EE_sum (-t) A
  have e2 := EE_sum (-1) A
  have e3 : (A.map fun b => b + -1).prod = 0 :=
    List.prod_eq_zero (List.mem_map.2 ⟨1, h1, by ring⟩)
  rw [e3, hA] at e2
  rw [hA] at e1
  simp only [← evalAt_e, ← sub_eq_add_neg] at e1 e2
  rw [← e1, eq_div_iff htn, ← tInt_mul t n, Finset.sum_mul]
  have e4 : ∀ k ∈ Finset.range (n + 1), (-t) ^ k * (tInt t (n - k) / tInt t n * evalAt A (e K (n - k))) *
      ((1 - t) * tInt t n) = (-t) ^ k * evalAt A (e K (n - k)) -
        t ^ n * ((-1) ^ k * evalAt A (e K (n - k))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h5 := tInt_mul t (n - k)
    have h6 : t ^ n = t ^ (n - k) * t ^ k := by rw [← pow_add]; congr 1; omega
    have h7 : (-t) ^ k * (tInt t (n - k) / tInt t n * evalAt A (e K (n - k))) * ((1 - t) * tInt t n) =
      (-t) ^ k * evalAt A (e K (n - k)) * ((1 - t) * tInt t (n - k)) := by field_simp
    rw [h7, h5, h6, neg_pow t]; ring
  have e5 := Finset.sum_congr rfl e4
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e2, mul_zero, sub_zero, Finset.sum_range_succ] at e5
  rw [← e5]
  simp [tInt]

/-- `f ↦ ⟨f, e_n⟩` -/
noncomputable def PP : Sym K →ₐ[K] K := aeval fun i => (-1) ^ i

theorem PP_h (n : ℕ) (hn : 2 ≤ n) : PP (h K n) = 0 := by
  have h1 : gs (K := K) (fun i => (-1 : K) ^ i) = 1 - PowerSeries.C (-1) * PowerSeries.X := by
    rw [← gs_negletter (K := K)]; congr 1; ext i; ring
  have h2 := congrArg (PowerSeries.coeff n) h1
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [gs, PowerSeries.coeff_mk, hv] at h2
  rw [PP, h2, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one, PowerSeries.coeff_X]
  simp

theorem PP_schur {n : ℕ} (lam : n.Partition) (hl : 2 ≤ cellsInRows lam 1) :
    PP (schur K lam) = 0 := by
  unfold cellsInRows at hl
  unfold schur
  generalize rows lam = l at hl ⊢
  cases l with
  | nil => simp at hl
  | cons a l =>
    simp at hl
    rw [AlgHom.map_det]
    refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, by simp⟩ fun j => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [if_pos (by simp)]
    apply PP_h
    simp; omega

theorem PP_zero {q t : K} {n : ℕ} (hn : 0 < n) (H : ModifiedMacdonald q t n) (μ : n.Partition)
    (hμ : μ ≠ Nat.Partition.indiscrete n) : PP (plethOneSub t (H.basis μ : Sym K)) = 0 := by
  have h1 := H.triangular_t μ
  have h2 : Submodule.span K {f | ∃ lam : n.Partition,
      (∀ i, cellsInCols μ i ≤ cellsInRows lam i) ∧ f = schur K lam} ≤
      LinearMap.ker (PP (K := K)).toLinearMap := by
    rw [Submodule.span_le]
    rintro f ⟨lam, hl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    apply PP_schur
    refine le_trans ?_ (hl 1)
    obtain ⟨a, b, l, hr, ha, hb⟩ := rows_cases hn μ hμ
    rw [cellsInCols, hr]
    simp only [List.map_cons, List.sum_cons]
    rw [min_eq_right (by omega : 1 ≤ a), min_eq_right (by omega : 1 ≤ b)]
    omega
  exact h2 h1

theorem rows_big {n : ℕ} (hn : 0 < n) (lam : n.Partition) (hl : n ≤ cellsInRows lam 1) :
    rows lam = [n] := by
  have hs := rows_sum lam
  have hp := rows_pos lam
  rw [cellsInRows] at hl
  match hr : rows lam with
  | [] => rw [hr] at hs; simp at hs; omega
  | [a] => rw [hr] at hs; simp at hs; rw [hs]
  | a :: b :: l =>
    have := hp b (by rw [hr]; simp)
    rw [hr] at hs hl
    simp at hs hl
    omega

theorem schur_one {n : ℕ} (lam : n.Partition) (hl : rows lam = [n]) : schur K lam = h K n := by
  unfold schur
  rw [hl]
  exact (Matrix.det_fin_one _).trans (by simp)

/-- `f[X/(1-q)]` -/
noncomputable def pInv (q : K) : Sym K →ₐ[K] Sym K := aeval fun i => C (1 - q ^ (i + 1))⁻¹ * X i

theorem pInv_pleth {q : K} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (f : Sym K) :
    pInv q (plethOneSub q f) = f := by
  rw [← AlgHom.comp_apply]
  have : (pInv q).comp (plethOneSub q) = AlgHom.id K (Sym K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, plethOneSub, pInv, aeval_X, map_mul, AlgHom.id_apply]
    rw [aeval_C, algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hq i), C_1, one_mul]
  rw [this]; rfl

theorem H_one {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (hn : 0 < n)
    (H : ModifiedMacdonald q t n) :
    (H.basis (Nat.Partition.indiscrete n) : Sym K) = Q q n • pInv q (h K n) := by
  have h1 := H.triangular_q (Nat.Partition.indiscrete n)
  have h2 : Submodule.span K {f | ∃ lam : n.Partition,
      (∀ i, cellsInRows (Nat.Partition.indiscrete n) i ≤ cellsInRows lam i) ∧ f = schur K lam} ≤
      Submodule.span K {h K n} := by
    rw [Submodule.span_le]
    rintro f ⟨lam, hl, rfl⟩
    rw [schur_one lam (rows_big hn lam ?_)]
    · exact Submodule.subset_span rfl
    · have := hl 1
      rw [cellsInRows, rows_one hn] at this
      simpa using this
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h2 h1)
  have h3 : (H.basis (Nat.Partition.indiscrete n) : Sym K) = c • pInv q (h K n) := by
    rw [← map_smul, hc, pInv_pleth hq]
  have h4 := H.normalized (Nat.Partition.indiscrete n)
  rw [h3, map_smul] at h4
  have h5 : evalAt [1] (pInv q (h K n)) = (Q q n)⁻¹ := by
    have := hv_geom (A := K) hq 1 n
    rw [one_pow, mul_one] at this
    rw [← AlgHom.comp_apply, pInv, comp_aeval]
    refine Eq.trans ?_ this
    rw [hv]; congr 2; ext i
    simp [evalAt]
  rw [h5, smul_eq_mul] at h4
  have h6 : c = Q q n := by
    have := Q_ne hq n
    field_simp at h4; exact h4
  rw [h3, h6]

theorem PP_one {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (hn : 0 < n)
    (H : ModifiedMacdonald q t n) :
    PP (plethOneSub t (H.basis (Nat.Partition.indiscrete n) : Sym K)) =
      ∏ i ∈ Finset.range n, (q ^ i - t) := by
  rw [H_one hq hn H, map_smul, map_smul, ← hv_T hq n, smul_eq_mul]
  congr 1
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hv, pInv, comp_aeval]
  congr 2; ext i
  simp only [AlgHom.comp_apply, plethOneSub, PP, map_mul, aeval_X, aeval_C, algebraMap_eq]
  simp; ring

theorem PP_omegaP (t : K) {n : ℕ} (hn : 0 < n) :
    PP (plethOneSub t (omegaP K n hn : Sym K)) = 1 - t ^ n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simp only [omegaP, omega, plethOneSub, PP, aeval_X, map_mul, map_pow, map_neg, map_one, aeval_C,
    Nat.add_sub_cancel, Algebra.algebraMap_self, RingHom.id_apply]
  have : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; simp
  linear_combination (1 - t ^ (j + 1)) * this

theorem list_prod_range (f : ℕ → K) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.prod_range_succ, ← ih]; simp

theorem Delta_basis {q t : K} {n : ℕ} (H : ModifiedMacdonald q t n) (f : Sym K) (μ : n.Partition) :
    Delta H f (H.basis μ) = evalAt (cellWeights q t μ) f • H.basis μ := by
  rw [Delta, Module.Basis.constr_basis]

theorem sym_total {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (ht1 : 1 - t ≠ 0)
    (htn : 1 - t ^ n ≠ 0) (hqt : ∀ i, q ^ i - t ≠ 0) (hn : 0 < n)
    (H : ModifiedMacdonald q t n) (m : ℕ) :
    ∑ k ∈ Finset.range n, (-t) ^ k • symSide H hn m k =
      evalAt (cellWeights q t (Nat.Partition.indiscrete n)) (h K m) •
        H.basis (Nat.Partition.indiscrete n) := by
  classical
  set c : n.Partition → K := fun μ => H.basis.repr (omegaP K n hn) μ with hc
  have hv : omegaP K n hn = ∑ μ, c μ • H.basis μ := (H.basis.sum_repr _).symm
  set μ0 := Nat.Partition.indiscrete n with hμ0
  have hPne : ∏ i ∈ Finset.range n, (q ^ i - t) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hqt i
  have hc0 : c μ0 * ∏ i ∈ Finset.range n, (q ^ i - t) = 1 - t ^ n := by
    have h1 := congrArg (fun v : SymDeg K n => PP (plethOneSub t (v : Sym K))) hv
    simp only [PP_omegaP] at h1
    rw [h1, Submodule.coe_sum, map_sum, map_sum, Finset.sum_eq_single μ0]
    · rw [Submodule.coe_smul, map_smul, map_smul, PP_one hq hn H, smul_eq_mul]
    · intro μ _ hμ
      rw [Submodule.coe_smul, map_smul, map_smul, PP_zero hn H μ hμ, smul_zero]
    · simp
  have h2 : ∀ k, symSide H hn m k = ∑ μ, (c μ * evalAt (cellWeights q t μ) (h K m) *
      (tInt t (n - k) / tInt t n * evalAt (cellWeights q t μ) (e K (n - k)))) • H.basis μ := by
    intro k
    rw [symSide, hv, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, map_smul, Delta_basis, map_smul, Delta_basis, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  simp only [h2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h3 : ∀ μ : n.Partition, ∑ k ∈ Finset.range n, (-t) ^ k * (c μ * evalAt (cellWeights q t μ) (h K m) *
      (tInt t (n - k) / tInt t n * evalAt (cellWeights q t μ) (e K (n - k)))) =
      c μ * evalAt (cellWeights q t μ) (h K m) *
        (((cellWeights q t μ).map fun b => b - t).prod / (1 - t ^ n)) := by
    intro μ
    rw [← alt_sum hn ht1 htn _ (cw_length q t μ) (cw_mem_one q t hn μ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp only [h3]
  rw [Finset.sum_eq_single μ0]
  · congr 1
    have h4 : ((cellWeights q t μ0).map fun b => b - t).prod = ∏ i ∈ Finset.range n, (q ^ i - t) := by
      rw [cw_one q t hn, List.map_map, ← list_prod_range]; rfl
    rw [h4, mul_right_comm, ← mul_div_assoc, hc0, div_self htn, one_mul]
  · intro μ _ hμ
    have h5 : ((cellWeights q t μ).map fun b => b - t).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨t, cw_mem_t q t hn μ hμ, by ring⟩)
    rw [h5, zero_div, mul_zero, zero_smul]
  · simp

theorem inVars_one {q t : K} {n N : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (hn : 0 < n)
    (H : ModifiedMacdonald q t n) :
    inVars N (H.basis (Nat.Partition.indiscrete n) : Sym K) =
      C (Q q n) * PowerSeries.coeff n (G q (X : Fin N → MvPolynomial (Fin N) K)) := by
  rw [H_one hq hn H, map_smul, smul_eq_C_mul]
  congr 1
  have h1 : inVars N (pInv q (h K n)) = hv (K := K) (A := MvPolynomial (Fin N) K)
      (fun i => ∑ j : Fin N, algebraMap K (MvPolynomial (Fin N) K) (1 - q ^ (i + 1))⁻¹ * X j ^ (i + 1)) n := by
    rw [← AlgHom.comp_apply, hv, pInv, comp_aeval]
    congr 2; ext i : 1
    rw [← Finset.mul_sum]
    simp [inVars]
  have h2 := congrArg (PowerSeries.coeff n) (gs_sum (K := K) (A := MvPolynomial (Fin N) K) Finset.univ
    (fun (j : Fin N) i => algebraMap K (MvPolynomial (Fin N) K) (1 - q ^ (i + 1))⁻¹ * X j ^ (i + 1)))
  rw [h1]
  rw [gs, PowerSeries.coeff_mk] at h2
  rw [h2, G]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ext1 r
  rw [gs, PowerSeries.coeff_mk, hv_geom hq, g1, PowerSeries.coeff_mk]

theorem hm_eval {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (m : ℕ) :
    evalAt (cellWeights q t (Nat.Partition.indiscrete (n + 1))) (h K m) =
      Q q (m + n) / (Q q m * Q q n) := by
  rw [cw_one q t (Nat.succ_pos n), ← hv_qint hq, hv, evalAt]
  congr 2; ext i
  rw [List.map_map]; rfl

end mac

section paths
variable {K : Type} [Field K]

/-- the base conditions, without decorations -/
def Base {L N : ℕ} (c : Fin L → Fin L) (l : Fin L → Fin (N + 1)) (m n : ℕ) : Prop :=
  (∀ i j, i ≤ j → c i ≤ c j) ∧
  (∀ i j, i < j → c i = c j → l i < l j) ∧
  (∃ i, (PrePath.mk c l ∅).a i = -((PrePath.mk c l ∅).shift : ℤ) ∧ l i ≠ 0) ∧
  (∀ i : Fin L, (i : ℕ) = 0 → (c i : ℕ) = 0 → l i ≠ 0) ∧
  (Finset.univ.filter fun i => l i = 0).card = m ∧
  (Finset.univ.filter fun i => l i ≠ 0).card = n

noncomputable instance {L N : ℕ} (c : Fin L → Fin L) (l : Fin L → Fin (N + 1)) (m n : ℕ) :
    Decidable (Base c l m n) := Classical.propDecidable _

theorem isSP_iff {L N : ℕ} (c : Fin L → Fin L) (l : Fin L → Fin (N + 1)) (D : Finset (Fin L))
    (m n k : ℕ) : (PrePath.mk c l D).IsSquarePath m n k ↔
      Base c l m n ∧ D ⊆ (PrePath.mk c l ∅).rises ∧ D.card = k := by
  unfold PrePath.IsSquarePath Base
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem shift_ge {L N : ℕ} (P : PrePath L N) (i : Fin L) : 0 ≤ P.a i + P.shift := by
  have h1 : (-(P.a i)).toNat ≤ P.shift := Finset.le_sup (f := fun i => (-(P.a i)).toNat) (Finset.mem_univ i)
  omega

theorem shift_att {L N : ℕ} (P : PrePath (L + 1) N) : ∃ i, P.a i = -(P.shift : ℤ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin (L + 1)))
    ⟨0, Finset.mem_univ _⟩ (fun i => (-(P.a i)).toNat)
  have hi' : P.shift = (-(P.a i)).toNat := hi
  by_cases h0 : P.shift = 0
  · refine ⟨0, ?_⟩
    have h1 := shift_ge P 0
    have h2 : P.a 0 ≤ 0 := by simp [PrePath.a]
    rw [h0] at h1 ⊢; push_cast at h1 ⊢; omega
  · exact ⟨i, by omega⟩

theorem card_lt {L N : ℕ} (c : Fin L → Fin L) (l : Fin L → Fin (N + 1)) (m n : ℕ)
    (hB : Base c l m (n + 1)) (D : Finset (Fin L)) (hD : D ⊆ (PrePath.mk c l ∅).rises) :
    D.card < n + 1 := by
  obtain ⟨h1, h2, ⟨i0, h3, h3'⟩, h4, h5, h6⟩ := hB
  have h7 : D ⊆ (Finset.univ.filter fun i => l i ≠ 0).erase i0 := by
    intro i hi
    have hr := hD hi
    simp only [PrePath.rises, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨j, hj, ha⟩ := hr
    have h8 := shift_ge (PrePath.mk c l ∅) j
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ _, ?_⟩
    · rintro rfl; omega
    · have hji : j < i := by rw [Fin.lt_def]; omega
      have h9 := h1 j i hji.le
      have h10 : c j = c i := by
        simp only [PrePath.a] at ha
        rw [Fin.le_def] at h9
        apply Fin.ext; omega
      have h11 := h2 j i hji h10
      intro h12; rw [h12] at h11; exact absurd h11 (Fin.not_lt_zero _)
  have h8 := Finset.card_le_card h7
  rw [Finset.card_erase_of_mem (by simp [h3']), h6] at h8
  omega

/-- the height-one rise -/
theorem collapse {L N : ℕ} (P : PrePath (L + 1) N) (hmono : ∀ i j, i ≤ j → P.col i ≤ P.col j)
    (hno : ¬ ∃ i, i ∈ P.rises ∧ P.a i + P.shift = 1) : P.col = id := by
  have hstep : ∀ i0 : Fin (L + 1), P.a i0 = -(P.shift : ℤ) → ∀ j : ℕ, ∀ hj : i0 + j < L + 1,
      P.a ⟨i0 + j, hj⟩ = -(P.shift : ℤ) := by
    intro i0 h0 j
    induction j with
    | zero => intro hj; exact h0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := shift_ge P ⟨i0 + (j + 1), hj⟩
      have h3 := hmono ⟨i0 + j, by omega⟩ ⟨i0 + (j + 1), hj⟩ (by rw [Fin.le_def]; simp)
      by_contra h4
      apply hno
      refine ⟨⟨i0 + (j + 1), hj⟩, ?_, ?_⟩
      · simp only [PrePath.rises, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨i0 + j, by omega⟩, by simp; omega, by omega⟩
      · simp only [PrePath.a] at h1 h2 h4 ⊢
        rw [Fin.le_def] at h3
        push_cast at *
        omega
  obtain ⟨i0, h0⟩ := shift_att P
  have h1 := hstep i0 h0 (L - i0) (by omega)
  have h2 : P.shift = 0 := by
    simp only [PrePath.a] at h1
    have := (P.col ⟨i0 + (L - i0), by omega⟩).isLt
    push_cast at h1
    omega
  have h3 : P.a 0 = -(P.shift : ℤ) := by
    have h4 := shift_ge P 0
    have h5 : P.a 0 ≤ 0 := by simp [PrePath.a]
    rw [h2] at h4 ⊢; push_cast at h4 ⊢; omega
  funext i
  have h4 := hstep 0 h3 i (by have := i.isLt; simp; omega)
  have h5 : P.a i = 0 := by
    rw [h2] at h4
    have : (⟨((0 : Fin (L + 1)) : ℕ) + (i : ℕ), by have := i.isLt; simp; omega⟩ : Fin (L + 1)) = i := by apply Fin.ext; simp
    rw [this] at h4; simpa using h4
  simp only [PrePath.a] at h5
  apply Fin.ext; simp only [id]; omega

theorem deco_sum {L N : ℕ} (t : K) (c : Fin L → Fin L) (l : Fin L → Fin (N + 1)) :
    ∑ D : Finset (Fin L), (if D ⊆ (PrePath.mk c l ∅).rises then
        (-t) ^ D.card * t ^ (PrePath.mk c l D).area else 0) =
      ∏ i, ((if i ∈ (PrePath.mk c l ∅).rises then -t else 0) +
        t ^ ((PrePath.mk c l ∅).a i + (PrePath.mk c l ∅).shift).toNat) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun D _ => ?_
  have h1 : t ^ (PrePath.mk c l D).area = ∏ i ∈ Finset.univ \ D,
      t ^ ((PrePath.mk c l ∅).a i + (PrePath.mk c l ∅).shift).toNat := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.compl_eq_univ_sdiff]; rfl
  rw [h1]
  split_ifs with hD
  · congr 1
    rw [Finset.prod_congr rfl fun i hi => if_pos (hD hi), Finset.prod_const]
  · obtain ⟨i, hi, hi'⟩ := Finset.not_subset.1 hD
    rw [Finset.prod_eq_zero hi (if_neg hi'), zero_mul]

theorem deco_zero {L N : ℕ} (t : K) (c : Fin (L + 1) → Fin (L + 1)) (l : Fin (L + 1) → Fin (N + 1))
    (hmono : ∀ i j, i ≤ j → c i ≤ c j) (hc : c ≠ id) :
    ∏ i, ((if i ∈ (PrePath.mk c l ∅).rises then -t else 0) +
        t ^ ((PrePath.mk c l ∅).a i + (PrePath.mk c l ∅).shift).toNat) = 0 := by
  by_cases h1 : ∃ i, i ∈ (PrePath.mk c l ∅).rises ∧
      (PrePath.mk c l ∅).a i + (PrePath.mk c l ∅).shift = 1
  · obtain ⟨i, hi, h2⟩ := h1
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_pos hi, h2]; simp
  · exact absurd (collapse (PrePath.mk c l ∅) hmono h1) hc

theorem id_a {L N : ℕ} (l : Fin L → Fin (N + 1)) (D : Finset (Fin L)) (i : Fin L) :
    (PrePath.mk id l D).a i = 0 := by simp [PrePath.a]

theorem id_shift {L N : ℕ} (l : Fin L → Fin (N + 1)) (D : Finset (Fin L)) :
    (PrePath.mk id l D).shift = 0 := by
  rw [PrePath.shift]; simp only [id_a]; simp

theorem id_rises {L N : ℕ} (l : Fin L → Fin (N + 1)) (D : Finset (Fin L)) :
    (PrePath.mk id l D).rises = ∅ := by
  rw [PrePath.rises]; simp only [id_a]; simp

theorem id_dinv {L N : ℕ} (l : Fin L → Fin (N + 1)) (D : Finset (Fin L)) :
    (PrePath.mk id l D).dinv = inv l := by
  rw [PrePath.dinv]; simp only [id_a]; simp [inv]

theorem id_prod {L N : ℕ} (t : K) (l : Fin L → Fin (N + 1)) :
    ∏ i, ((if i ∈ (PrePath.mk id l ∅).rises then -t else 0) +
        t ^ ((PrePath.mk id l ∅).a i + (PrePath.mk id l ∅).shift).toNat) = 1 := by
  simp only [id_a, id_shift, id_rises]; simp

theorem id_base {N m n : ℕ} (l : Fin (m + n + 1) → Fin (N + 1)) :
    Base id l m (n + 1) ↔ zeros l = m ∧ l 0 ≠ 0 := by
  unfold Base
  simp only [id_a, id_shift]
  constructor
  · rintro ⟨_, _, _, h4, h5, _⟩
    exact ⟨h5, h4 0 (by simp) (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j h => h, fun i j h h' => absurd h' h.ne, ⟨0, by simp, h2⟩, ?_, h1, ?_⟩
    · intro i hi _
      have : i = 0 := Fin.ext (by simpa using hi)
      rwa [this]
    · have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (m + n + 1))))
        (fun i => l i = 0)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      unfold zeros at h1
      simp only [ne_eq]
      omega

def ppEquiv (L N : ℕ) : ((Fin L → Fin L) × (Fin L → Fin (N + 1)) × Finset (Fin L)) ≃ PrePath L N where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun P := (P.col, P.label, P.deco)
  left_inv _ := rfl
  right_inv _ := rfl

theorem path_total (q t : K) (N m n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C ((-t) ^ k) * pathSide q t N m (n + 1) k =
      ∑ w : Fin (m + n + 1) → Fin (N + 1), if zeros w = m ∧ w 0 ≠ 0 then
        algebraMap K (MvPolynomial (Fin N) K) (q ^ inv w) *
          ∏ i, ext1 (X : Fin N → MvPolynomial (Fin N) K) (w i) else 0 := by
  have h1 : ∀ k, C ((-t) ^ k) * pathSide q t N m (n + 1) k =
      ∑ P : PrePath (m + (n + 1)) N, if P.IsSquarePath m (n + 1) k then
        C ((-t) ^ k) * (C (q ^ P.dinv * t ^ P.area) * P.monomial K) else 0 := by
    intro k
    rw [pathSide, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    split_ifs <;> simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ P : PrePath (m + (n + 1)) N, (∑ k ∈ Finset.range (n + 1),
      if P.IsSquarePath m (n + 1) k then
        C ((-t) ^ k) * (C (q ^ P.dinv * t ^ P.area) * P.monomial K) else 0) =
      if Base P.col P.label m (n + 1) then (C (q ^ P.dinv) * P.monomial K) *
        C (if P.deco ⊆ (PrePath.mk P.col P.label ∅).rises then (-t) ^ P.deco.card * t ^ P.area else 0)
      else 0 := by
    rintro ⟨c, l, D⟩
    simp only [isSP_iff]
    by_cases hB : Base c l m (n + 1)
    · by_cases hD : D ⊆ (PrePath.mk c l ∅).rises
      · rw [Finset.sum_eq_single D.card]
        · simp only [hB, hD, true_and, if_true, map_mul]; ring
        · intro k _ hk
          rw [if_neg]; rintro ⟨_, _, h⟩; exact hk h.symm
        · intro h
          exact absurd (Finset.mem_range.2 (card_lt c l m n hB D hD)) h
      · simp [hB, hD]
    · simp [hB]
  rw [Finset.sum_congr rfl fun P _ => h2 P, ← (ppEquiv _ _).sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single id]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [ppEquiv, Equiv.coe_fn_mk]
    by_cases hB : Base id l m (n + 1)
    · have hB' := (id_base l).1 hB
      simp only [hB, if_true, id_dinv]
      rw [if_pos hB']
      have h3 := deco_sum t id l
      rw [id_prod] at h3
      have h4 : ∀ D : Finset (Fin (m + (n + 1))), (PrePath.mk id l D).monomial K =
        ∏ i, ext1 (X : Fin N → MvPolynomial (Fin N) K) (l i) := fun D => rfl
      simp only [h4]
      rw [← Finset.mul_sum, ← map_sum]
      refine (congrArg (fun z => (C (q ^ inv l) *
        ∏ i, ext1 (X : Fin N → MvPolynomial (Fin N) K) (l i)) * C z) h3).trans ?_
      simp only [C_1, mul_one]; rfl
    · have hB' := fun h => hB ((id_base l).2 h)
      simp only [hB, if_false, Finset.sum_const_zero]
      rw [if_neg hB']
  · intro c _ hc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [ppEquiv, Equiv.coe_fn_mk]
    by_cases hB : Base c l m (n + 1)
    · simp only [hB, if_true]
      have h3 := deco_sum t c l
      replace h3 := h3.trans (deco_zero (L := m + n) t c l hB.1 hc)
      have h4 : ∀ D : Finset (Fin (m + (n + 1))), C (q ^ (PrePath.mk c l D).dinv) * (PrePath.mk c l D).monomial K =
        C (q ^ (PrePath.mk c l ∅).dinv) * (PrePath.mk c l ∅).monomial K := fun D => rfl
      simp only [h4]
      rw [← Finset.mul_sum, ← map_sum]
      refine (congrArg (fun z => (C (q ^ (PrePath.mk c l ∅).dinv) *
        (PrePath.mk c l ∅).monomial K) * C z) h3).trans ?_
      simp only [C_0, mul_zero]
    · simp [hB]
  · simp

end paths

section final
variable {K : Type} [Field K] [CharZero K]

theorem total {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (ht : ∀ i, 1 - t ^ (i + 1) ≠ 0)
    (hqt : ∀ i, q ^ i - t ≠ 0) (hn : 0 < n) (H : ModifiedMacdonald q t n) (m N : ℕ) :
    ∑ k ∈ Finset.range n, C ((-t) ^ k) * inVars N (symSide H hn m k : Sym K) =
      ∑ k ∈ Finset.range n, C ((-t) ^ k) * pathSide q t N m n k := by
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h1 := congrArg (fun v : SymDeg K (n + 1) => inVars N (v : Sym K))
    (sym_total hq (by simpa using ht 0) (ht n) hqt hn H m)
  simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_smul] at h1
  simp only [smul_eq_C_mul] at h1
  rw [h1, inVars_one hq hn H, path_total, W_first hq, hm_eval hq, ← mul_assoc, ← C_mul]
  congr 1
  rw [algebraMap_eq]
  congr 1
  rw [Q_succ]
  have := Q_ne hq m; have := Q_ne hq n
  field_simp

theorem missing {q t : K} {n : ℕ} (hq : ∀ i, 1 - q ^ (i + 1) ≠ 0) (ht : ∀ i, 1 - t ^ (i + 1) ≠ 0)
    (hqt : ∀ i, q ^ i - t ≠ 0) (ht0 : t ≠ 0) (hn : 0 < n) (H : ModifiedMacdonald q t n) (m : ℕ)
    (k₀ : ℕ) (hk₀ : k₀ < n) (hyp : ∀ k < n, k ≠ k₀ → SquareConjecture H hn m k) :
    SquareConjecture H hn m k₀ := by
  intro N
  have h1 := total hq ht hqt hn H m N
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk₀),
    ← Finset.add_sum_erase (Finset.range n) (fun k => C ((-t) ^ k) * pathSide q t N m n k)
      (Finset.mem_range.2 hk₀)] at h1
  have h2 : ∑ k ∈ (Finset.range n).erase k₀, C ((-t) ^ k) * inVars N (symSide H hn m k : Sym K) =
      ∑ k ∈ (Finset.range n).erase k₀, C ((-t) ^ k) * pathSide q t N m n k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_erase, Finset.mem_range] at hk
    rw [hyp k hk.2 hk.1 N]
  rw [h2] at h1
  have h3 := add_right_cancel h1
  refine mul_left_cancel₀ ?_ h3
  rw [Ne, C_eq_zero]
  exact pow_ne_zero _ (neg_ne_zero.2 ht0)

theorem nq (i : ℕ) : 1 - q ^ (i + 1) ≠ 0 := by
  intro h
  have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (1 - X 0 ^ (i + 1)) = algebraMap _ _ 0 := by
    rw [map_sub, map_one, map_pow, map_zero]; exact h
  have h2 := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) (IsFractionRing.injective _ _ h1)
  simp at h2

theorem nt (i : ℕ) : 1 - t ^ (i + 1) ≠ 0 := by
  intro h
  have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (1 - X 1 ^ (i + 1)) = algebraMap _ _ 0 := by
    rw [map_sub, map_one, map_pow, map_zero]; exact h
  have h2 := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) (IsFractionRing.injective _ _ h1)
  simp at h2

theorem nqt (i : ℕ) : q ^ i - t ≠ 0 := by
  intro h
  have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (X 0 ^ i - X 1) = algebraMap _ _ 0 := by
    rw [map_sub, map_pow, map_zero]; exact h
  have h2 := congrArg (MvPolynomial.eval fun j => if j = 0 then (1 : ℚ) else 0)
    (IsFractionRing.injective _ _ h1)
  simp at h2

theorem nt0 : t ≠ 0 := by
  intro h
  have h1 : algebraMap (MvPolynomial (Fin 2) ℚ) Qqt (X 1) =
      algebraMap (MvPolynomial (Fin 2) ℚ) Qqt 0 := by
    rw [map_zero]; exact h
  exact X_ne_zero _ (IsFractionRing.injective _ _ h1)

end final

end OMAP

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582_c2.main := by
  intro m n hn H
  exact ⟨fun N => OMAP.total OMAP.nq OMAP.nt OMAP.nqt hn H m N,
    fun k₀ hk₀ hyp => OMAP.missing OMAP.nq OMAP.nt OMAP.nqt OMAP.nt0 hn H m k₀ hk₀ hyp⟩
