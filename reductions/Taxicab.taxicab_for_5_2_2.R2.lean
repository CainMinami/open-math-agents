import FormalConjectures.Wikipedia.Taxicab

/-!
Well-Ordering Minimization, Euler Symmetric Fifth-Power Identity, Denominator Clearing,
and Positive-Chamber Reduction for the Fifth-Power Taxicab Conjecture (`k = 5, m = 2, n = 2`)

Proves unconditionally:
1. Well-Ordering Reduction (`exists_isTaxicabFor_of_exists_isTaxicabFor'`): by `Nat.find`,
   the existence of any candidate `IsTaxicabFor' 5 2 2 x` implies the existence of a least
   taxicab number `IsTaxicabFor 5 2 2 x₀`.
2. Multiset Sum Separation & Diophantine Lifting (`isTaxicabFor'_of_distinct_sum_fifth`):
   any positive integers `a, b, c, d` satisfying `a^5 + b^5 = c^5 + d^5` and `a + b ≠ c + d`
   determine two distinct two-element multisets `{a, b} ≠ {c, d}` (separated by `Multiset.sum`),
   yielding `IsTaxicabFor' 5 2 2 (a^5 + b^5)`.
3. Homogeneous Rational Lifting (`isTaxicabFor'_of_pos_rat_fifth`): clearing denominators
   by the common denominator `D = x₁.den * x₂.den * y₁.den * y₂.den > 0` lifts any positive
   rational solution `x₁^5 + x₂^5 = y₁^5 + y₂^5` with `x₁ + x₂ ≠ y₁ + y₂` to an integer
   taxicab candidate.
4. Euler Symmetric Fifth-Power Factorization (`euler_fifth_sum_identity`,
   `taxicab_of_positive_euler_point`): the identity
   `(1 - u)^5 + (1 + u)^5 = 2 * (1 + 10 u^2 + 5 u^4)` maps any rational point `(u, v, t)` in
   the positive chamber `0 < u < 1`, `0 ≤ v < 1`, `0 < t < 1` on the affine Euler surface
   `1 + 10 u^2 + 5 u^4 = t^5 * (1 + 10 v^2 + 5 v^4)` directly to a positive rational
   solution with `x₁ + x₂ = 2 ≠ 2 t = y₁ + y₂`, and hence to `∃ x, IsTaxicabFor 5 2 2 x`.

Reduces `Taxicab.taxicab_for_5_2_2` to two geometric-arithmetic hypotheses on the Euler
quartic-ratio surface `Φ(u) = t^5 Φ(v)` where `Φ(z) = 1 + 10 z^2 + 5 z^4`:
* `H1`: Existence of a non-trivial affine rational point `(u, v, t) ∈ ℚ³` (`t ≠ 0, ±1`) on
  the Euler surface `1 + 10 u^2 + 5 u^4 = t^5 * (1 + 10 v^2 + 5 v^4)`.
* `H2`: Positive-chamber lifting: whenever a non-trivial affine rational point exists on
  the Euler surface, there exists one in the positive chamber `0 < u < 1`, `0 ≤ v < 1`,
  `0 < t < 1`.
-/

namespace OMA.R_Taxicab_taxicab_for_5_2_2_R2

open Taxicab

private lemma exists_isTaxicabFor_of_exists_isTaxicabFor'
    (h : ∃ x : ℕ, IsTaxicabFor' 5 2 2 x) :
    ∃ x : ℕ, IsTaxicabFor 5 2 2 x := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro y hy
  exact Nat.find_min' h hy

private lemma multiset_pair_ne_of_sum_ne {a b c d : ℕ} (h : a + b ≠ c + d) :
    ({a, b} : Multiset ℕ) ≠ {c, d} := by
  intro heq
  have hsum : ({a, b} : Multiset ℕ).sum = ({c, d} : Multiset ℕ).sum :=
    congrArg Multiset.sum heq
  change a + b = c + d at hsum
  exact h hsum

private lemma isTaxicabFor'_of_distinct_sum_fifth {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hsum_ne : a + b ≠ c + d)
    (hfifth : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) :
    IsTaxicabFor' 5 2 2 (a ^ 5 + b ^ 5) := by
  let L₁ : Multiset ℕ := {a, b}
  let L₂ : Multiset ℕ := {c, d}
  have hne : L₁ ≠ L₂ := multiset_pair_ne_of_sum_ne hsum_ne
  refine ⟨{L₁, L₂}, ?_, ?_⟩
  · rw [Finset.card_pair hne]
  · intro L hL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · refine ⟨by simp [L₁], ?_, by simp [L₁]⟩
      simp [L₁]
      omega
    · refine ⟨by simp [L₂], ?_, ?_⟩
      · simp [L₂]
        omega
      · simp [L₂, hfifth]

private lemma clear_den_pos_rat {x : ℚ} (hx : 0 < x) {D : ℕ} (hD : 0 < D)
    (hdvd : x.den ∣ D) :
    ∃ a : ℕ, 0 < a ∧ (a : ℚ) = (D : ℚ) * x := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx
  let a : ℕ := k * x.num.toNat
  refine ⟨a, Nat.mul_pos hkpos (Int.pos_iff_toNat_pos.mp hnum_pos), ?_⟩
  have htoNat : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    have : (x.num.toNat : ℤ) = x.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
    exact_mod_cast this
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  calc
    (a : ℚ) = (k : ℚ) * (x.num.toNat : ℚ) := by simp [a]
    _ = (k : ℚ) * (x.num : ℚ) := by rw [htoNat]
    _ = ((x.den : ℚ) * (k : ℚ)) * ((x.num : ℚ) / (x.den : ℚ)) := by
      field_simp [hden_ne]
    _ = (D : ℚ) * x := by
      have hxd : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
      rw [hxd, hk, Nat.cast_mul]

private lemma isTaxicabFor'_of_pos_rat_fifth {x₁ x₂ y₁ y₂ : ℚ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hsum_ne : x₁ + x₂ ≠ y₁ + y₂)
    (hfifth : x₁ ^ 5 + x₂ ^ 5 = y₁ ^ 5 + y₂ ^ 5) :
    ∃ n : ℕ, IsTaxicabFor' 5 2 2 n := by
  let D : ℕ := x₁.den * x₂.den * y₁.den * y₂.den
  have hDpos : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos x₁.den_pos x₂.den_pos) y₁.den_pos) y₂.den_pos
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hDpos)
  obtain ⟨a, ha, ha_eq⟩ := clear_den_pos_rat hx₁ hDpos ⟨x₂.den * y₁.den * y₂.den, by ring⟩
  obtain ⟨b, hb, hb_eq⟩ := clear_den_pos_rat hx₂ hDpos ⟨x₁.den * y₁.den * y₂.den, by ring⟩
  obtain ⟨c, hc, hc_eq⟩ := clear_den_pos_rat hy₁ hDpos ⟨x₁.den * x₂.den * y₂.den, by ring⟩
  obtain ⟨d, hd, hd_eq⟩ := clear_den_pos_rat hy₂ hDpos ⟨x₁.den * x₂.den * y₁.den, by ring⟩
  have hsum_nat : a + b ≠ c + d := by
    intro h
    have hq : ((a + b : ℕ) : ℚ) = ((c + d : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    rw [ha_eq, hb_eq, hc_eq, hd_eq] at hq
    have hmul : (D : ℚ) * (x₁ + x₂) = (D : ℚ) * (y₁ + y₂) := by linarith
    exact hsum_ne (mul_left_cancel₀ hDne hmul)
  have hfifth_nat : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 := by
    have hq : ((a ^ 5 + b ^ 5 : ℕ) : ℚ) = ((c ^ 5 + d ^ 5 : ℕ) : ℚ) := by
      push_cast
      rw [ha_eq, hb_eq, hc_eq, hd_eq]
      calc
        ((D : ℚ) * x₁) ^ 5 + ((D : ℚ) * x₂) ^ 5
            = (D : ℚ) ^ 5 * (x₁ ^ 5 + x₂ ^ 5) := by ring
        _ = (D : ℚ) ^ 5 * (y₁ ^ 5 + y₂ ^ 5) := by rw [hfifth]
        _ = ((D : ℚ) * y₁) ^ 5 + ((D : ℚ) * y₂) ^ 5 := by ring
    exact_mod_cast hq
  exact ⟨a ^ 5 + b ^ 5, isTaxicabFor'_of_distinct_sum_fifth ha hb hc hd hsum_nat hfifth_nat⟩

private lemma euler_fifth_sum_identity (u : ℚ) :
    (1 - u) ^ 5 + (1 + u) ^ 5 = 2 * (1 + 10 * u ^ 2 + 5 * u ^ 4) := by
  ring

private lemma taxicab_of_positive_euler_point {u v t : ℚ}
    (hu0 : 0 < u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (heq : 1 + 10 * u ^ 2 + 5 * u ^ 4 = t ^ 5 * (1 + 10 * v ^ 2 + 5 * v ^ 4)) :
    ∃ x : ℕ, IsTaxicabFor 5 2 2 x := by
  have hx₁ : 0 < 1 - u := by linarith
  have hx₂ : 0 < 1 + u := by linarith
  have hy₁ : 0 < t * (1 - v) := mul_pos ht0 (by linarith)
  have hy₂ : 0 < t * (1 + v) := mul_pos ht0 (by linarith)
  have hsum_ne : (1 - u) + (1 + u) ≠ t * (1 - v) + t * (1 + v) := by
    intro h
    linarith
  have hfifth : (1 - u) ^ 5 + (1 + u) ^ 5 = (t * (1 - v)) ^ 5 + (t * (1 + v)) ^ 5 := by
    calc
      (1 - u) ^ 5 + (1 + u) ^ 5
          = 2 * (1 + 10 * u ^ 2 + 5 * u ^ 4) := euler_fifth_sum_identity u
      _ = 2 * (t ^ 5 * (1 + 10 * v ^ 2 + 5 * v ^ 4)) := by rw [heq]
      _ = t ^ 5 * (2 * (1 + 10 * v ^ 2 + 5 * v ^ 4)) := by ring
      _ = t ^ 5 * ((1 - v) ^ 5 + (1 + v) ^ 5) := by rw [euler_fifth_sum_identity v]
      _ = (t * (1 - v)) ^ 5 + (t * (1 + v)) ^ 5 := by ring
  exact exists_isTaxicabFor_of_exists_isTaxicabFor'
    (isTaxicabFor'_of_pos_rat_fifth hx₁ hx₂ hy₁ hy₂ hsum_ne hfifth)

/-- Existence of a non-trivial affine rational point `(u, v, t)` on the Euler fifth-power
quartic-ratio surface `1 + 10 u^2 + 5 u^4 = t^5 (1 + 10 v^2 + 5 v^4)` with `t ∉ {0, 1, -1}`. -/
def H1 : Prop :=
  ∃ u v t : ℚ, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧
    1 + 10 * u ^ 2 + 5 * u ^ 4 = t ^ 5 * (1 + 10 * v ^ 2 + 5 * v ^ 4)

/-- Positive-chamber lifting on the Euler surface: any non-trivial rational point can be
lifted (or replaced by one) in the positive chamber `0 < u < 1`, `0 ≤ v < 1`, `0 < t < 1`. -/
def H2 : Prop :=
  (∃ u v t : ℚ, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 ∧
      1 + 10 * u ^ 2 + 5 * u ^ 4 = t ^ 5 * (1 + 10 * v ^ 2 + 5 * v ^ 4)) →
    ∃ u v t : ℚ, 0 < u ∧ u < 1 ∧ 0 ≤ v ∧ v < 1 ∧ 0 < t ∧ t < 1 ∧
      1 + 10 * u ^ 2 + 5 * u ^ 4 = t ^ 5 * (1 + 10 * v ^ 2 + 5 * v ^ 4)

theorem main : H1 → H2 → type_of% @Taxicab.taxicab_for_5_2_2 := by
  intro h1 h2
  obtain ⟨u, v, t, hu0, hu1, hv0, hv1, ht0, ht1, heq⟩ := h2 h1
  exact taxicab_of_positive_euler_point hu0 hu1 hv0 hv1 ht0 ht1 heq

end OMA.R_Taxicab_taxicab_for_5_2_2_R2
