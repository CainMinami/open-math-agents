import OMAStatements.S_mo_270683_c2
import Mathlib

namespace P270683
open OMA.S_mo_270683_c2 Real MeasureTheory

lemma dd (c A : ℝ) (y : ℝ) : deriv (deriv fun s => sin (c * s) * A) y = -(c ^ 2 * (sin (c * y) * A)) := by
  have h1 : (deriv fun s => sin (c * s) * A) = fun s => cos (c * s) * c * A := by
    ext s
    have := (((hasDerivAt_id s).const_mul c).sin).mul_const A
    simpa using this.deriv
  rw [h1]
  have := ((((hasDerivAt_id y).const_mul c).cos).mul_const c).mul_const A
  rw [show (fun s => cos (c * s) * c * A) = fun s => cos (c * id s) * c * A from rfl, this.deriv]
  simp; ring

lemma eigf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m n : ℕ) :
      (∀ y, eigenfun a b m n 0 y = 0 ∧ eigenfun a b m n a y = 0) ∧
      (∀ x, eigenfun a b m n x 0 = 0 ∧ eigenfun a b m n x b = 0) ∧
      ∀ x y, -(deriv (deriv fun s => eigenfun a b m n s y) x + deriv (deriv fun s => eigenfun a b m n x s) y) =
        eig a b m n * eigenfun a b m n x y := by
  have e1 : (m : ℝ) * π * a / a = m * π := by field_simp
  have e2 : (n : ℝ) * π * b / b = n * π := by field_simp
  refine ⟨fun y => ⟨by simp [eigenfun], by simp [eigenfun, e1, sin_nat_mul_pi]⟩,
    fun y => ⟨by simp [eigenfun], by simp [eigenfun, e2, sin_nat_mul_pi]⟩, fun x y => ?_⟩
  have h1 : (fun s => eigenfun a b m n s y) = fun s => sin ((m * π / a) * s) * sin (n * π * y / b) := by
    ext s; rw [eigenfun]; congr 2; ring
  have h2 : (fun s => eigenfun a b m n x s) = fun s => sin ((n * π / b) * s) * sin (m * π * x / a) := by
    ext s; rw [eigenfun, mul_comm]; congr 2; ring
  rw [h1, h2, dd, dd, eig, eigenfun, show (m * π / a) * x = m * π * x / a by ring,
    show (n * π / b) * y = n * π * y / b by ring]
  ring

/-- height of the quarter ellipse -/
noncomputable def f (a b μ s : ℝ) : ℝ := b * √(μ - (s / a) ^ 2)

lemma f_cont (a b μ : ℝ) : Continuous (f a b μ) := by unfold f; fun_prop

lemma f_anti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ : ℝ) : AntitoneOn (f a b μ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0:ℝ) ≤ x := hx
  unfold f
  gcongr

lemma f_nonneg {a b : ℝ} (hb : 0 < b) (μ s : ℝ) : 0 ≤ f a b μ s := by unfold f; positivity

lemma half : ∫ x in (0:ℝ)..1, √(1 - x ^ 2) = π / 4 := by
  have hc : Continuous fun x : ℝ => √(1 - x ^ 2) := by fun_prop
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 1)
  have h2 := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun x : ℝ => √(1 - x ^ 2)
  simp only [neg_sq, neg_zero] at h2
  rw [integral_sqrt_one_sub_sq, ← h2] at h
  linarith

lemma area {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (M : ℝ) (hM : a * √μ ≤ M) :
    ∫ s in (0:ℝ)..M, f a b μ s = π * a * b * μ / 4 := by
  have hc := f_cont a b μ
  have hs := sqrt_pos.2 hμ
  have hs2 := sq_sqrt hμ.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (a * √μ))
    (hc.intervalIntegrable (a * √μ) M)]
  have h0 : ∫ s in (a * √μ)..M, f a b μ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0)]
    · simp
    · intro s hs'
      rw [Set.uIcc_of_le hM] at hs'
      have : √μ ≤ s / a := by rw [le_div_iff₀ ha]; linarith [hs'.1]
      have : μ ≤ (s / a) ^ 2 := by rw [← hs2]; gcongr
      simp only [f]
      rw [sqrt_eq_zero_of_nonpos (by linarith), mul_zero]
  have h1 := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f a b μ) (a * √μ)
  rw [mul_zero, mul_one] at h1
  rw [h0, ← h1]
  have h2 : ∀ x, f a b μ (a * √μ * x) = b * √μ * √(1 - x ^ 2) := by
    intro x
    rw [f, mul_assoc b, ← sqrt_mul hμ.le]
    congr 2
    rw [show a * √μ * x / a = √μ * x by field_simp, mul_pow, hs2]; ring
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, half, smul_eq_mul]
  linear_combination (a * b * π / 4) * hs2

lemma eig_le {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    eig a b i (j + 1) ≤ π ^ 2 * μ ↔ j < ⌊f a b μ i⌋₊ := by
  have hp : 0 < π ^ 2 := by positivity
  rw [eig, mul_le_mul_iff_right₀ hp, ← Nat.succ_le_iff, Nat.le_floor_iff (f_nonneg hb _ _), f]
  rw [← div_le_iff₀' hb, le_sqrt' (by positivity)]
  push_cast
  constructor <;> intro h <;> linarith

lemma count_eq {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (M : ℕ) (hM : a * √μ ≤ M) :
    {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ π ^ 2 * μ}.Finite ∧
    count a b (π ^ 2 * μ) = ∑ i ∈ Finset.range M, ⌊f a b μ (i + 1 : ℕ)⌋₊ := by
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range M).sigma fun i => Finset.range ⌊f a b μ (i + 1 : ℕ)⌋₊
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun q => (q.1 + 1, q.2 + 1)
  have hset : {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ π ^ 2 * μ} = (T.image φ : Finset (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, T, φ, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj, h⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
      refine ⟨⟨i, j⟩, ⟨?_, (eig_le ha hb _ _).1 h⟩, rfl, rfl⟩
      have h3 : (((i + 1 : ℕ) : ℝ) / a) ^ 2 < μ := by
        have hp : 0 < π ^ 2 := by positivity
        rw [eig, mul_le_mul_iff_right₀ hp] at h
        have : 0 < (((j + 1 : ℕ) : ℝ) / b) ^ 2 := by positivity
        linarith
      have h4 : ((i + 1 : ℕ) : ℝ) / a < √μ := (lt_sqrt (by positivity)).2 h3
      rw [div_lt_iff₀ ha] at h4
      have : ((i + 1 : ℕ) : ℝ) < M := by linarith
      have : i + 1 < M := by exact_mod_cast this
      show i < M
      omega
    · rintro ⟨⟨i', j'⟩, ⟨-, h⟩, rfl, rfl⟩
      exact ⟨by omega, by omega, (eig_le ha hb _ _).2 h⟩
  have hinj : Function.Injective φ := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [φ, Prod.mk.injEq, add_left_inj] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  constructor
  · rw [hset]; exact Finset.finite_toSet _
  · rw [count, hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
    simp

lemma upper {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (count a b (π ^ 2 * μ) : ℝ) < π * a * b * μ / 4 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (a * √μ)
  have hM : a * √μ ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [(count_eq ha hb hμ (N + 1) hM).2, ← area ha hb hμ _ hM]
  have hc := f_cont a b μ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 _)]
  have h1 : f a b μ 1 < ∫ s in (0:ℝ)..1, f a b μ s := by
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => f a b μ 1)
      (g := f a b μ) one_pos continuousOn_const hc.continuousOn
      (fun x hx => f_anti ha hb μ (Set.mem_Ici.2 hx.1.le) (Set.mem_Ici.2 zero_le_one) hx.2)
      ⟨0, by simp, by
        unfold f
        have : √(μ - (1 / a) ^ 2) < √(μ - (0 / a) ^ 2) := by
          have h3 : 0 < (1 / a) ^ 2 := by positivity
          exact (sqrt_lt_sqrt_iff_of_pos (by simpa using hμ)).2 (by simpa using h3)
        gcongr⟩
    simpa using this
  have h2 := AntitoneOn.sum_le_integral (f := f a b μ) (x₀ := 1) (a := N)
    ((f_anti ha hb μ).mono fun x hx => Set.mem_Ici.2 (zero_le_one.trans hx.1))
  rw [show (1:ℝ) + N = ((N + 1 : ℕ) : ℝ) by push_cast; ring] at h2
  push_cast [Finset.sum_range_succ']
  have h3 : ∑ i ∈ Finset.range N, ((⌊f a b μ ((i:ℝ) + 1 + 1)⌋₊ : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range N, f a b μ (1 + ((i + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := Nat.floor_le (f_nonneg (a := a) hb μ ((i:ℝ) + 1 + 1))
    rwa [show (1:ℝ) + ((i + 1 : ℕ) : ℝ) = (i:ℝ) + 1 + 1 by push_cast; ring]
  have h4 := Nat.floor_le (f_nonneg (a := a) hb μ 1)
  push_cast at h2 h3
  simp only [zero_add]
  linarith

lemma lower {a b μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    π * a * b * μ / 4 - (a + b) * √μ ≤ count a b (π ^ 2 * μ) := by
  set N := ⌊a * √μ⌋₊ with hN
  have hs := sqrt_pos.2 hμ
  have hM : a * √μ ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  have hN' : (N : ℝ) ≤ a * √μ := Nat.floor_le (by positivity)
  rw [(count_eq ha hb hμ (N + 1) hM).2, ← area ha hb hμ _ hM]
  have h2 := AntitoneOn.integral_le_sum (f := f a b μ) (x₀ := 0) (a := N + 1)
    ((f_anti ha hb μ).mono fun x hx => hx.1)
  rw [zero_add, Finset.sum_range_succ'] at h2
  have h0 : f a b μ (0 + ((0:ℕ):ℝ)) = b * √μ := by simp [f]
  rw [h0] at h2
  have h3 : ∑ i ∈ Finset.range N, f a b μ (0 + ((i + 1 : ℕ) : ℝ)) ≤
      ∑ i ∈ Finset.range N, (((⌊f a b μ ((i + 1 : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) + 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [zero_add]
    exact (Nat.lt_floor_add_one _).le
  rw [Finset.sum_add_distrib] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
  push_cast [Finset.sum_range_succ] at h2 h3 ⊢
  have h4 : (0:ℝ) ≤ ((⌊f a b μ ((N:ℝ) + 1)⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

lemma scale (x : ℝ) : π ^ 2 * (x / π ^ 2) = x := by field_simp

lemma cfin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ x}.Finite := by
  have hp : 0 < π ^ 2 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (a * √(|x| / π ^ 2 + 1))
  have := (count_eq ha hb (by positivity : 0 < |x| / π ^ 2 + 1) M hM).1
  refine this.subset fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans ?_⟩
  rw [mul_add, scale]
  linarith [le_abs_self x]

lemma ex_least {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) (hk : 1 ≤ k) (hne : {x : ℝ | k ≤ count a b x}.Nonempty) :
    k ≤ count a b (lam a b k) ∧ ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ lam a b k = eig a b m n := by
  have key : ∀ x ∈ {x : ℝ | k ≤ count a b x}, ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ eig a b m n ≤ x ∧ k ≤ count a b (eig a b m n) := by
    intro x hx
    have hx' : k ≤ count a b x := hx
    have h1 : {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ x}.Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      unfold count at hx'
      omega
    obtain ⟨q, hq, hmax⟩ := (cfin ha hb x).exists_maximalFor (fun q => eig a b q.1 q.2) _ h1
    refine ⟨q.1, q.2, hq.1, hq.2.1, hq.2.2, hx'.trans ?_⟩
    refine Set.ncard_le_ncard (fun r hr => ⟨hr.1, hr.2.1, ?_⟩) (cfin ha hb _)
    exact (le_total _ _).elim id fun h => hmax hr h
  obtain ⟨x0, hx0⟩ := hne
  let S : Set ℝ := {y | k ≤ count a b y ∧ y ∈ (fun q : ℕ × ℕ => eig a b q.1 q.2) ''
    {q : ℕ × ℕ | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ eig a b q.1 q.2 ≤ x0}}
  have hSf : S.Finite := ((cfin ha hb x0).image _).subset fun y hy => hy.2
  have hS : ∀ x, k ≤ count a b x → ∃ y ∈ S, y ≤ x := by
    intro x hx
    rcases le_total x x0 with h | h
    · obtain ⟨m, n, h1, h2, h3, h4⟩ := key x hx
      exact ⟨_, ⟨h4, (m, n), ⟨h1, h2, h3.trans h⟩, rfl⟩, h3⟩
    · obtain ⟨m, n, h1, h2, h3, h4⟩ := key x0 hx0
      exact ⟨_, ⟨h4, (m, n), ⟨h1, h2, h3⟩, rfl⟩, h3.trans h⟩
  obtain ⟨y0, hy0, -⟩ := hS x0 hx0
  obtain ⟨y, hy, hmin⟩ := hSf.exists_minimalFor id _ ⟨y0, hy0⟩
  have hl : IsLeast {x : ℝ | k ≤ count a b x} y := by
    refine ⟨hy.1, fun x hx => ?_⟩
    obtain ⟨z, hz, hzx⟩ := hS x hx
    exact ((le_total y z).elim id fun h => hmin hz h).trans hzx
  have : lam a b k = y := hl.csInf_eq
  rw [this]
  obtain ⟨-, q, hq, rfl⟩ := hy
  exact ⟨hl.1, q.1, q.2, hq.1, hq.2.1, rfl⟩

lemma enough {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    k ≤ count a b (4 * π / (a * b) * k + c * √k) := by
  have hp := pi_pos
  set A := 4 * π / (a * b) with hA
  set B := 4 * (a + b) / (a * b) with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  refine ⟨B ^ 2 + A + 1, by positivity, fun k hk => ?_⟩
  set C := B ^ 2 + A + 1 with hC
  have hC0 : 0 < C := by positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs : 1 ≤ √(k:ℝ) := one_le_sqrt.2 hk'
  have hs2 : √(k:ℝ) ^ 2 = k := sq_sqrt (by linarith)
  set y := A * k + C * √k with hy
  have hy0 : 0 < y := by positivity
  have h := lower ha hb (μ := y / π ^ 2) (by positivity)
  rw [scale, sqrt_div' _ (by positivity), sqrt_sq hp.le] at h
  have h1 : √y * B ≤ C * √k := by
    have : √y ≤ √((A + C) * k) := by
      apply sqrt_le_sqrt
      have : √(k:ℝ) ≤ k := by nlinarith
      nlinarith
    have h2 : √y ≤ √(A + C) * √k := by rwa [sqrt_mul (by positivity)] at this
    have h3 : √(A + C) * B ≤ C := by
      apply le_of_sq_le_sq _ hC0.le
      rw [mul_pow, sq_sqrt (by positivity)]
      rw [hC]
      nlinarith [sq_nonneg B, mul_pos hA0 hA0, mul_nonneg (sq_nonneg B) hA0.le]
    calc √y * B ≤ √(A + C) * √k * B := by gcongr
      _ = √(A + C) * B * √k := by ring
      _ ≤ C * √k := by gcongr
  have h5 : (k:ℝ) ≤ π * a * b * (y / π ^ 2) / 4 - (a + b) * (√y / π) := by
    have e : π * a * b * (y / π ^ 2) / 4 - (a + b) * (√y / π) = (a * b) / (4 * π) * (y - √y * B) := by
      rw [hB]; field_simp
    have e2 : (k:ℝ) = (a * b) / (4 * π) * (A * k) := by rw [hA]; field_simp
    rw [e, e2]
    gcongr
    linarith
  exact_mod_cast h5.trans h

end P270683

theorem OMA.solution : type_of% @OMA.S_mo_270683_c2.main := by
  intro a b ha hb
  obtain ⟨c, hc, hen⟩ := P270683.enough ha hb
  have hL := fun k hk => P270683.ex_least ha hb k hk ⟨_, hen k hk⟩
  refine ⟨P270683.eigf ha hb, fun k hk => (hL k hk).2, c + 1, fun k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨h1, m, n, hm, hn, h2⟩ := hL k hk
    have hp := Real.pi_pos
    have hpos : 0 < OMA.S_mo_270683_c2.lam a b k := by
      rw [h2, OMA.S_mo_270683_c2.eig]
      have : (1:ℝ) ≤ m := by exact_mod_cast hm
      positivity
    have h3 := P270683.upper ha hb (μ := OMA.S_mo_270683_c2.lam a b k / Real.pi ^ 2) (by positivity)
    rw [P270683.scale] at h3
    have h4 : (k:ℝ) ≤ OMA.S_mo_270683_c2.count a b (OMA.S_mo_270683_c2.lam a b k) := by exact_mod_cast h1
    have h5 := h4.trans_lt h3
    have e : Real.pi * a * b * (OMA.S_mo_270683_c2.lam a b k / Real.pi ^ 2) / 4 =
      OMA.S_mo_270683_c2.lam a b k / (4 * Real.pi / (a * b)) := by field_simp
    rw [e, lt_div_iff₀ (by positivity)] at h5
    linarith
  · have h1 : OMA.S_mo_270683_c2.lam a b k ≤ 4 * Real.pi / (a * b) * k + c * √k := by
      refine csInf_le ⟨0, fun x hx => ?_⟩ (hen k hk)
      by_contra hneg
      have hx' : k ≤ OMA.S_mo_270683_c2.count a b x := hx
      have : OMA.S_mo_270683_c2.count a b x = 0 := by
        rw [OMA.S_mo_270683_c2.count]
        convert Set.ncard_empty (ℕ × ℕ)
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ h
        have : 0 ≤ OMA.S_mo_270683_c2.eig a b q.1 q.2 := by rw [OMA.S_mo_270683_c2.eig]; positivity
        linarith
      omega
    have : 0 < √(k:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk)
    linarith
