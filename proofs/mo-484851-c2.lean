import OMAStatements.S_mo_484851_c2
/-
# Proof sketch

Notation: `e(t) = exp(2πit)`, `q = d q₁`, `r = d r₁`, `L = q₁ r = q r₁`, `r₁ v + q₁ u = 1`,
`τ = τ(χ) = ∑_{a<q} χ(a) e(a/q)`, `F̂ = 𝓕 F`.

1. Reindexing. Since `F` vanishes on `(-∞, 0)`, the sum over `n ∈ ℕ` equals the sum over `n ∈ ℤ`.
   The integers `n ≡ b (mod r)` are exactly `n = b + r s`, `s ∈ ℤ`, and writing `s = t + q₁ m`
   with `0 ≤ t < q₁` splits them into the classes `n = b + r t + L m`. As `q ∣ L`,
   `χ(b + r t + L m) = χ(b + r t)`. So the sum is `∑_{t<q₁} χ(b + r t) ∑_{m ∈ ℤ} F((b + r t + L m)/X)`
   (all series converge absolutely because `F` is Schwartz).
2. Poisson summation (Mathlib's `SchwartzMap.tsum_eq_tsum_fourier`) for the Schwartz function
   `g(y) = F(L y / X)` at the point `x₀/L`, `x₀ = b + r t`, together with `ĝ(k) = (X/L) F̂(k X/L)`,
   gives `∑_m F((x₀ + L m)/X) = (X/L) ∑_{k ∈ ℤ} F̂(k X/L) e(k x₀/L)`. Exchanging the finite `t`-sum
   with the absolutely convergent `k`-sum, the sum is `(X/L) ∑_k F̂(k X/L) G(k)` with
   `G(k) = ∑_{t<q₁} χ(b + r t) e(k(b + r t)/L)`.
3. Evaluation of `G(k)` (finite algebra, `G_eval`):
   * `e(k(b + r t)/L) = e(k b/L) e(k v (r₁ t)/q₁)`, because `k t = k t (r₁ v + q₁ u)`.
     The map `t ↦ r₁ t` permutes the residues mod `q₁` (its inverse is `t ↦ v t`), so
     `G(k) = e(k b/L) ∑_{w<q₁} χ(b + d w) e(k v w/q₁)`.
   * For primitive `χ`, `∑_{n<q} χ(n) e(m n/q) = χ̄(m) τ` for every integer `m`
     (Mathlib's `gaussSum_mulShift_of_isPrimitive`). With `m_j = k v + j q₁`,
     `S := ∑_{j<d} e(-m_j b/q) ∑_{n<q} χ(n) e(m_j n/q) = τ ∑_{j<d} e(-m_j b/q) χ̄(m_j)`.
   * Also `S = ∑_{n<q} χ(n) ∑_{j<d} e(m_j (n - b)/q)`; shifting `n ↦ n + b` (periodicity mod `q`)
     and writing `n = x + d w` (`x < d`, `w < q₁`) the inner sum is
     `e(k v (x + d w)/q) ∑_{j<d} e(j x/d)`, which is `d e(k v w/q₁)` for `x = 0` and `0` otherwise.
     Hence `S = d ∑_{w<q₁} χ(b + d w) e(k v w/q₁)`.
   * Therefore `G(k) = (τ/d) ∑_{j<d} e(k b/L - m_j b/q) χ̄(m_j)`, and
     `k b/L - m_j b/q = b u k/r - b j/d` because `1 - r₁ v = q₁ u`.
4. Since `(X/L)(1/d) = X/(q r)`, this is the formula in `main`.
   The hypotheses `(q, r) ≠ 1` and `(b, r) = 1` of the question are not needed for the identity
   (it also holds without them); they are kept in `main` because the question has them.

Prior work: the twisted Poisson formula for primitive characters (e.g. N. Elkies, lecture notes
on L-functions, https://people.math.harvard.edu/~elkies/M229.15/lsx.pdf) covers the coprime
situation; in the MathOverflow comments tomos suggests expanding character and progression in
additive characters, and RGM gives the unsimplified Gauss-type sum. No published evaluation of
the non-coprime case was found; the computation above is elementary. Mathlib supplies
`gaussSum_mulShift_of_isPrimitive` and `SchwartzMap.tsum_eq_tsum_fourier`.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

open scoped FourierTransform SchwartzMap
open Finset OMA.S_mo_484851_c2

namespace OMA_mo_484851__c2_aux


lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by
  rw [e_add, e_int, mul_one]

lemma e_zero : e 0 = 1 := by simpa using e_int 0

lemma e_nat_mul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma sum_range_eq_sum_zmod {M : Type*} [AddCommMonoid M] (N : ℕ) [NeZero N] (g : ZMod N → M) :
    ∑ t ∈ range N, g (t : ZMod N) = ∑ y : ZMod N, g y := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [← Fin.sum_univ_eq_sum_range (fun t => g (t : ZMod (n+1)))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact ZMod.natCast_zmod_val (n := n+1) i

lemma periodic_zmod {M : Type*} (N : ℕ) [NeZero N] (f : ℤ → M) (hf : ∀ x, f (x + N) = f x)
    (x : ℤ) : f x = f ((x : ZMod N).val : ℤ) := by
  have hp : Function.Periodic f (N : ℤ) := hf
  rw [ZMod.val_intCast, Int.emod_def, mul_comm]
  have := hp.sub_int_mul_eq (x := x) (x / N)
  simpa using this.symm

/-- Sums of an `N`-periodic function over a full period are invariant under `t ↦ α t + β`
when `α` is invertible mod `N`. -/
lemma sum_range_affine {M : Type*} [AddCommMonoid M] (N : ℕ) (hN : 0 < N) (f : ℤ → M)
    (hf : ∀ x, f (x + N) = f x) (α α' β : ℤ) (hα : ((α * α' : ℤ) : ZMod N) = 1) :
    ∑ t ∈ range N, f (α * t + β) = ∑ t ∈ range N, f t := by
  have : NeZero N := ⟨hN.ne'⟩
  set g : ZMod N → M := fun y => f (y.val : ℤ) with hg
  have hfg : ∀ x : ℤ, f x = g (x : ZMod N) := fun x => periodic_zmod N f hf x
  have h1 : ∑ t ∈ range N, f (α * t + β) = ∑ t ∈ range N, g (α * (t : ZMod N) + β) := by
    apply Finset.sum_congr rfl; intro t _; rw [hfg]; push_cast; rfl
  have h2 : ∑ t ∈ range N, f (t : ℤ) = ∑ t ∈ range N, g (t : ZMod N) := by
    apply Finset.sum_congr rfl; intro t _; rw [hfg]; push_cast; rfl
  rw [h1, h2, sum_range_eq_sum_zmod N (fun y => g (α * y + β)), sum_range_eq_sum_zmod N g]
  have hα' : (α : ZMod N) * α' = 1 := by exact_mod_cast hα
  let E : ZMod N ≃ ZMod N :=
    { toFun := fun y => α * y + β
      invFun := fun y => α' * (y - β)
      left_inv := fun y => by
        simp only
        rw [add_sub_cancel_right, ← mul_assoc, mul_comm (α' : ZMod N), hα', one_mul]
      right_inv := fun y => by
        simp only
        rw [← mul_assoc, hα', one_mul, sub_add_cancel] }
  exact Fintype.sum_equiv E _ _ (fun y => rfl)


lemma geom_e (d : ℕ) (x : ℕ) (hx : x < d) :
    ∑ j ∈ range d, e ((j : ℝ) * x / d) = if x = 0 then (d : ℂ) else 0 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  split_ifs with h
  · subst h; simp [e_zero]
  · have hz : e ((x : ℝ) / d) ≠ 1 := by
      intro h1
      unfold e at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : (2 * Real.pi * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
      have h5 : ((((x:ℝ)/d : ℝ)) : ℂ) = ((n : ℝ) : ℂ) := by
        apply mul_left_cancel₀ h2; rw [hn]; push_cast; ring
      have h6 : ((x:ℝ)/d) = n := by exact_mod_cast h5
      have h3 : (0:ℝ) < x / d := by
        have : (0:ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero h
        positivity
      have h4 : (x:ℝ)/d < 1 := by
        rw [div_lt_one hd]; exact_mod_cast hx
      rw [h6] at h3 h4
      have : (0:ℤ) < n := by exact_mod_cast h3
      have : n < 1 := by exact_mod_cast h4
      omega
    have hpow : ∀ j : ℕ, e ((j:ℝ) * x / d) = e ((x:ℝ)/d) ^ j := fun j => by
      rw [← e_nat_mul]; ring_nf
    simp_rw [hpow]
    rw [geom_sum_eq hz, ← e_nat_mul]
    have : (d:ℝ) * (x / d) = ((x : ℤ) : ℝ) := by field_simp; simp
    rw [this, e_int]; simp

lemma gauss_eval {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (m : ℤ) :
    ∑ n ∈ range q, χ (n : ZMod q) * e ((m : ℝ) * n / q) = χ⁻¹ (m : ZMod q) * tau χ := by
  have : NeZero q := ⟨hq.ne'⟩
  have key := gaussSum_mulShift_of_isPrimitive (ZMod.stdAddChar (N := q)) hχ (m : ZMod q)
  have hstd : ∀ x : ℤ, ZMod.stdAddChar (x : ZMod q) = e ((x : ℝ) / q) := by
    intro x; rw [ZMod.stdAddChar_coe]; unfold e; congr 1; push_cast; ring
  unfold gaussSum at key
  rw [← sum_range_eq_sum_zmod q (fun a => χ a * (ZMod.stdAddChar.mulShift (m : ZMod q)) a),
    ← sum_range_eq_sum_zmod q (fun a => χ a * ZMod.stdAddChar a)] at key
  have h1 : ∑ n ∈ range q, χ (n : ZMod q) * e ((m : ℝ) * n / q) =
      ∑ t ∈ range q, χ (t : ZMod q) * (ZMod.stdAddChar.mulShift (m : ZMod q)) (t : ZMod q) := by
    apply Finset.sum_congr rfl; intro n _
    rw [AddChar.mulShift_apply]
    have := hstd (m * n); push_cast at this; rw [this]
  have h2 : tau χ = ∑ t ∈ range q, χ (t : ZMod q) * ZMod.stdAddChar (t : ZMod q) := by
    unfold tau; apply Finset.sum_congr rfl; intro n _
    have := hstd n; push_cast at this; rw [this]
  rw [h1, key, h2]

lemma sum_range_mul' {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ n ∈ range (a * b), f n = ∑ x ∈ range a, ∑ w ∈ range b, f (x + a * w) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro x _; rw [add_comm]


lemma G_eval (q r d q₁ r₁ : ℕ) (hq : 0 < q) (hr : 0 < r) (hqd : q = d * q₁) (hrd : r = d * r₁)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (b k v u : ℤ)
    (hvu : (r₁ : ℤ) * v + (q₁ : ℤ) * u = 1) :
    ∑ t ∈ range q₁, χ (((b + r * t : ℤ)) : ZMod q) *
        e ((k : ℝ) * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r))
      = tau χ / d * (e ((b : ℝ) * u * k / r) *
          ∑ j ∈ range d, χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) *
            e (-((b : ℝ) * j) / d)) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hqd; omega)
  have hq₁0 : 0 < q₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hqd; omega)
  have hr₁0 : 0 < r₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hrd; omega)
  have hdR : (0:ℝ) < d := by exact_mod_cast hd0
  have hq₁R : (0:ℝ) < q₁ := by exact_mod_cast hq₁0
  have hr₁R : (0:ℝ) < r₁ := by exact_mod_cast hr₁0
  have hvuR : (r₁:ℝ) * v + q₁ * u = 1 := by exact_mod_cast hvu
  have hqR : (q:ℝ) = d * q₁ := by exact_mod_cast hqd
  have hrR : (r:ℝ) = d * r₁ := by exact_mod_cast hrd
  have hχper : ∀ x : ℤ, χ (((x + q : ℤ)) : ZMod q) = χ ((x : ℤ) : ZMod q) := by
    intro x; push_cast; rw [ZMod.natCast_self, add_zero]
  set f : ℤ → ℂ := fun w => χ (((b + d * w : ℤ)) : ZMod q) * e ((k : ℝ) * v * w / q₁) with hf
  have hfper : ∀ w, f (w + q₁) = f w := by
    intro w; simp only [hf]
    congr 1
    · have : b + d * (w + q₁) = (b + d * w) + q := by rw [hqd]; push_cast; ring
      rw [this, hχper]
    · have : (k:ℝ) * v * ((w + q₁ : ℤ) : ℝ) / q₁ = k * v * w / q₁ + ((k * v : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [this, e_add_int]
  -- Step 1
  have step1 : ∑ t ∈ range q₁, χ (((b + r * t : ℤ)) : ZMod q) *
        e ((k : ℝ) * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r))
      = e ((k:ℝ) * b / ((q₁:ℝ) * r)) * ∑ t ∈ range q₁, f (r₁ * t + 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _
    simp only [hf]
    have h2 : (k : ℝ) * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r) =
        k * b / (q₁ * r) + k * v * ((r₁ * t + 0 : ℤ) : ℝ) / q₁ + ((k * t * u : ℤ) : ℝ) := by
      push_cast; rw [hrR]; field_simp; linear_combination (-(k * t * d * r₁)) * hvuR
    have h1 : b + (r:ℤ) * t = b + d * (r₁ * t + 0) := by rw [hrd]; push_cast; ring
    rw [h2, h1, e_add_int, e_add]; ring
  have hα : (((r₁:ℤ) * v : ℤ) : ZMod q₁) = 1 := by
    have : (r₁:ℤ) * v = 1 - q₁ * u := by linarith
    rw [this]; push_cast; simp
  rw [step1, sum_range_affine q₁ hq₁0 f hfper r₁ v 0 hα]
  -- Step 2
  have step2 : (d : ℂ) * ∑ w ∈ range q₁, f w = tau χ * ∑ j ∈ range d,
      e (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) *
        χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) := by
    have hS1 : ∑ j ∈ range d, e (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) *
        ∑ n ∈ range q, χ (n : ZMod q) * e (((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * n / q)
        = tau χ * ∑ j ∈ range d, e (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) *
          χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      rw [gauss_eval hq χ hχ]; ring
    rw [← hS1]
    let h : ℤ → ℂ := fun n => χ ((n : ℤ) : ZMod q) *
      ∑ j ∈ range d, e (((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * (n - b) / q)
    have hS2 : ∑ j ∈ range d, e (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) *
        ∑ n ∈ range q, χ (n : ZMod q) * e (((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * n / q)
        = ∑ n ∈ range q, h n := by
      simp only [h, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro j _
      have : ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * (((n : ℤ) : ℝ) - b) / q =
          -(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q + ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * n / q := by
        push_cast; ring
      rw [this, e_add]; push_cast; ring
    have hhper : ∀ x, h (x + q) = h x := by
      intro x; simp only [h]
      rw [hχper]; congr 1
      apply Finset.sum_congr rfl; intro j _
      have : ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * (((x + q : ℤ) : ℝ) - b) / q =
          ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * (x - b) / q + ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) := by
        have : (q:ℝ) ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [this, e_add_int]
    rw [hS2, ← sum_range_affine q hq h hhper 1 1 b (by simp)]
    have hrange : range q = range (d * q₁) := by rw [hqd]
    rw [hrange, sum_range_mul' d q₁ (fun n => h (1 * (n : ℤ) + b))]
    have hin : ∀ x ∈ range d, ∑ w ∈ range q₁, h (1 * ((x + d * w : ℕ) : ℤ) + b) =
        if x = 0 then (d : ℂ) * ∑ w ∈ range q₁, f w else 0 := by
      intro x hx
      have hx' : x < d := Finset.mem_range.mp hx
      have hterm : ∀ w : ℕ, h (1 * ((x + d * w : ℕ) : ℤ) + b) =
          χ (((b + d * w + x : ℤ)) : ZMod q) * e ((k : ℝ) * v * (x + d * w) / q) *
            (if x = 0 then (d : ℂ) else 0) := by
        intro w
        simp only [h]
        rw [← geom_e d x hx', Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hχarg : ((1 * ((x + d * w : ℕ) : ℤ) + b : ℤ) : ZMod q) =
            ((b + d * w + x : ℤ) : ZMod q) := by
          push_cast; ring
        have : ((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * (((1 * ((x + d * w : ℕ) : ℤ) + b : ℤ) : ℝ) - b) / q
            = (k : ℝ) * v * (x + d * w) / q + (j : ℝ) * x / d + (((j : ℤ) * w : ℤ) : ℝ) := by
          rw [hqR]; push_cast; field_simp; ring
        rw [hχarg, this, e_add_int, e_add]; ring
      simp_rw [hterm]
      split_ifs with hx0
      · subst hx0
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        simp only [hf]
        have : (k : ℝ) * v * (((0:ℕ):ℝ) + d * w) / q = k * v * ((w : ℤ) : ℝ) / q₁ := by
          rw [hqR]; push_cast; field_simp; ring
        rw [this]; push_cast; ring_nf
      · simp
    rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (range d) 0]
    simp [Finset.mem_range.mpr hd0]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hfin : ∑ w ∈ range q₁, f w = tau χ / d * ∑ j ∈ range d,
      e (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) *
        χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) := by
    rw [div_mul_eq_mul_div, ← step2]; field_simp
  rw [hfin]
  rw [show ∀ A B C : ℂ, A * (B * C) = B * (A * C) from fun A B C => by ring]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have : (k:ℝ) * b / ((q₁:ℝ) * r) + (-(((k * v + (j:ℤ) * q₁ : ℤ) : ℝ) * b) / q) =
      (b : ℝ) * u * k / r + (-((b : ℝ) * j) / d) := by
    rw [hqR, hrR]; push_cast; field_simp; linear_combination (-(k * b)) * hvuR
  rw [← mul_assoc, ← e_add, this, e_add]; ring



lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma schwartz_summable_norm (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => ‖f n‖) := by
  refine summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) ?_
  have h := ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite).norm_left
  simpa [Function.comp_def, Real.norm_eq_abs] using h

noncomputable def dil (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)) f

lemma dil_apply (f : 𝓢(ℝ, ℂ)) (c : ℝ) (hc : c ≠ 0) (y : ℝ) : dil f c hc y = f (y * c) := by
  simp [dil]

lemma fourier_dil (f : ℝ → ℂ) (c : ℝ) (hc : 0 < c) (w : ℝ) :
    𝓕 (fun y => f (y * c)) w = ((c⁻¹ : ℝ) : ℂ) * 𝓕 f (w / c) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  have := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ => (Real.fourierChar (-(y * (w / c)))) • f y) c
  rw [abs_of_pos (inv_pos.mpr hc)] at this
  rw [← Complex.real_smul, ← this]
  congr 1; ext x
  rw [mul_comm c x]
  congr 3
  field_simp


lemma poisson_shift (F : 𝓢(ℝ, ℂ)) (X Lr : ℝ) (hX : 0 < X) (hL : 0 < Lr) (x₀ : ℝ) :
    HasSum (fun m : ℤ => F ((x₀ + Lr * m) / X))
      (∑' k : ℤ, ((X / Lr : ℝ) : ℂ) * 𝓕 (⇑F) (k * X / Lr) * e (k * x₀ / Lr)) := by
  have hc : 0 < Lr / X := div_pos hL hX
  set g := dil F (Lr / X) hc.ne' with hgdef
  have hterm : ∀ m : ℤ, F ((x₀ + Lr * m) / X) = g (x₀ / Lr + m) := by
    intro m; rw [hgdef, dil_apply]; congr 1; field_simp
  have hsum : Summable (fun m : ℤ => F ((x₀ + Lr * m) / X)) := by
    simp_rw [hterm]
    have := schwartz_summable_norm (SchwartzMap.compSubConstCLM ℂ (-(x₀ / Lr)) g)
    refine Summable.of_norm ?_
    simpa [sub_neg_eq_add, add_comm] using this
  convert hsum.hasSum using 1
  rw [tsum_congr hterm, SchwartzMap.tsum_eq_tsum_fourier g (x₀ / Lr)]
  apply tsum_congr; intro k
  rw [fourier_coe_apply, SchwartzMap.fourier_coe]
  have hg' : (⇑g) = fun y => F (y * (Lr / X)) := by
    funext y; rw [hgdef, dil_apply]
  rw [hg', fourier_dil (⇑F) (Lr / X) hc]
  unfold e
  congr 1
  · congr 1
    · push_cast; field_simp
    · field_simp
  · congr 1; push_cast; ring_nf

lemma summable_fourier_e (F : 𝓢(ℝ, ℂ)) (X Lr : ℝ) (hX : 0 < X) (hL : 0 < Lr) (x₀ : ℝ) :
    Summable (fun k : ℤ => 𝓕 (⇑F) (k * X / Lr) * e (k * x₀ / Lr)) := by
  have hc : X / Lr ≠ 0 := (div_pos hX hL).ne'
  have := schwartz_summable_norm (dil (𝓕 F) (X / Lr) hc)
  refine Summable.of_norm_bounded this ?_
  intro k
  rw [norm_mul, norm_e, mul_one, dil_apply, SchwartzMap.fourier_coe]
  apply le_of_eq; congr 2; ring_nf


lemma hasSum_split (N : ℕ) (hN : 0 < N) {ψ : ℤ → ℂ} {a : ℕ → ℂ}
    (h : ∀ t ∈ range N, HasSum (fun m : ℤ => ψ (t + N * m)) (a t)) :
    HasSum ψ (∑ t ∈ range N, a t) := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpiece : ∀ t ∈ range N,
      HasSum (fun s : ℤ => if s % N = (t : ℤ) then ψ s else 0) (a t) := by
    intro t ht
    have htN : (t : ℤ) < N := by exact_mod_cast Finset.mem_range.mp ht
    have hinj : Function.Injective (fun m : ℤ => (t : ℤ) + N * m) := by
      intro m₁ m₂ hm
      have : (N:ℤ) * m₁ = N * m₂ := by simp only at hm; linarith
      exact mul_left_cancel₀ hN' this
    rw [← hinj.hasSum_iff]
    · convert h t ht using 1
      funext m
      simp only [Function.comp]
      rw [if_pos]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) htN]
    · intro x hx
      rw [if_neg]
      intro hxt
      apply hx
      exact ⟨x / N, by simp only; rw [← hxt, Int.emod_def]; ring⟩
  have := hasSum_sum hpiece
  convert this using 1
  funext s
  have h0 : 0 ≤ s % N := Int.emod_nonneg s hN'
  have h1 : s % N < N := Int.emod_lt_of_pos s (by exact_mod_cast hN)
  rw [Finset.sum_eq_single (s % N).toNat]
  · rw [if_pos]; rw [Int.toNat_of_nonneg h0]
  · intro t _ ht
    rw [if_neg]; intro hst; apply ht; rw [hst]; simp
  · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega

theorem main_aux (q r d q₁ r₁ : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hd : d = Nat.gcd q r) (hqd : q = d * q₁) (hrd : r = d * r₁)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (_hqr : Nat.gcd q r ≠ 1)
    (b : ℤ) (_hb : Int.gcd b r = 1)
    (F : 𝓢(ℝ, ℂ)) (hF : ∀ t : ℝ, t < 0 → F t = 0) (X : ℝ) (hX : 0 < X)
    (v u : ℤ) (hvu : (r₁ : ℤ) * v + (q₁ : ℤ) * u = 1) :
    ∑' n : ℕ, (if (n : ZMod r) = (b : ZMod r) then χ (n : ZMod q) * F ((n : ℝ) / X) else 0) =
      X * tau χ / (q * r) *
        ∑' k : ℤ, 𝓕 (⇑F) ((k : ℝ) * X / ((q₁ : ℝ) * r)) * e ((b : ℝ) * u * k / r) *
          ∑ j ∈ Finset.range d,
            χ⁻¹ (((k * v + (j : ℤ) * q₁ : ℤ)) : ZMod q) * e (-((b : ℝ) * j) / d) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hqd; omega)
  have hq₁0 : 0 < q₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hqd; omega)
  have hr₁0 : 0 < r₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hrd; omega)
  have hLr0 : (0:ℝ) < (q₁ : ℝ) * r := by positivity
  set φ : ℤ → ℂ := fun n => if (n : ZMod r) = (b : ZMod r) then
    χ (n : ZMod q) * F ((n : ℝ) / X) else 0 with hφ
  have M1 : ∑' n : ℕ, (if (n : ZMod r) = (b : ZMod r) then
      χ (n : ZMod q) * F ((n : ℝ) / X) else 0) = ∑' n : ℤ, φ n := by
    rw [← Function.Injective.tsum_eq Nat.cast_injective (f := φ)]
    · apply tsum_congr; intro n; simp [hφ]
    · intro n hn
      by_contra hneg
      apply hn
      have hn0 : n < 0 := by
        by_contra h; exact hneg ⟨n.toNat, by simp [Int.toNat_of_nonneg (not_lt.mp h)]⟩
      have hFn : F ((n:ℝ) / X) = 0 :=
        hF _ (div_neg_of_neg_of_pos (by exact_mod_cast hn0) hX)
      simp [hφ, hFn]
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have M2 : ∑' n : ℤ, φ n = ∑' s : ℤ, φ (b + r * s) := by
    symm
    apply Function.Injective.tsum_eq (g := fun s : ℤ => b + r * s)
    · intro s₁ s₂ hs
      have : (r:ℤ) * s₁ = r * s₂ := by simp only at hs; linarith
      exact mul_left_cancel₀ hrZ this
    · intro n hn
      simp only [Function.mem_support, hφ] at hn
      split_ifs at hn with hnb
      · rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hnb
        obtain ⟨c, hc⟩ := hnb
        exact ⟨-c, by simp only; linarith⟩
      · exact absurd rfl hn
  have M3 : HasSum (fun s : ℤ => φ (b + r * s))
      (∑ t ∈ range q₁, χ (((b + r * t : ℤ)) : ZMod q) *
        ∑' k : ℤ, ((X / ((q₁ : ℝ) * r) : ℝ) : ℂ) * 𝓕 (⇑F) (k * X / ((q₁ : ℝ) * r)) *
          e (k * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r))) := by
    apply hasSum_split q₁ hq₁0
    intro t ht
    have P := poisson_shift F X ((q₁ : ℝ) * r) hX hLr0 ((b + r * t : ℤ) : ℝ)
    have hfun : (fun m : ℤ => φ (b + r * ((t:ℤ) + q₁ * m))) = (fun m : ℤ =>
        χ (((b + r * t : ℤ)) : ZMod q) *
          F ((((b + r * t : ℤ) : ℝ) + (q₁ : ℝ) * r * m) / X)) := by
      funext m
      simp only [hφ]
      rw [if_pos]
      · congr 1
        · congr 1
          have : (b + r * ((t:ℤ) + q₁ * m)) = (b + r * t) + q * (r₁ * m) := by
            rw [hqd, hrd]; push_cast; ring
          rw [this]; push_cast; simp
        · congr 1; push_cast; ring
      · push_cast; simp
    have key := P.mul_left (χ (((b + r * t : ℤ)) : ZMod q))
    rw [← hfun] at key
    exact key
  rw [M1, M2, M3.tsum_eq]
  have M5 : ∀ t ∈ range q₁, χ (((b + r * t : ℤ)) : ZMod q) *
      ∑' k : ℤ, ((X / ((q₁ : ℝ) * r) : ℝ) : ℂ) * 𝓕 (⇑F) (k * X / ((q₁ : ℝ) * r)) *
        e (k * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r)) =
      ∑' k : ℤ, ((X / ((q₁ : ℝ) * r) : ℝ) : ℂ) * 𝓕 (⇑F) (k * X / ((q₁ : ℝ) * r)) *
        (χ (((b + r * t : ℤ)) : ZMod q) * e (k * ((b + r * t : ℤ) : ℝ) / ((q₁ : ℝ) * r))) := by
    intro t _
    rw [← tsum_mul_left]; apply tsum_congr; intro k; ring
  rw [Finset.sum_congr rfl M5, ← Summable.tsum_finsetSum]
  · rw [← tsum_mul_left]
    apply tsum_congr; intro k
    rw [← Finset.mul_sum]
    rw [G_eval q r d q₁ r₁ hq hr hqd hrd χ hχ b k v u hvu]
    have hqC : (q : ℂ) = (d : ℂ) * q₁ := by exact_mod_cast hqd
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hq₁C : (q₁ : ℂ) ≠ 0 := by exact_mod_cast hq₁0.ne'
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [hqC]
    push_cast
    field_simp
  · intro t _
    have := (summable_fourier_e F X ((q₁ : ℝ) * r) hX hLr0 ((b + r * t : ℤ) : ℝ)).mul_left
      (((X / ((q₁ : ℝ) * r) : ℝ) : ℂ) * χ (((b + r * t : ℤ)) : ZMod q))
    exact this.congr (fun k => by ring)

end OMA_mo_484851__c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_484851_c2.main := by
  intro q r d q₁ r₁ hq hr hd hqd hrd χ hχ hqr b hb F hF X hX v u hvu
  exact OMA_mo_484851__c2_aux.main_aux q r d q₁ r₁ hq hr hd hqd hrd χ hχ hqr b hb F hF X hX v u hvu
