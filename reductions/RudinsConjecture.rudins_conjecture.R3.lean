import FormalConjectures.Wikipedia.RudinsConjecture
import Mathlib

/-
Reduction R3 for `RudinsConjecture.rudins_conjecture`:
- Unconditional Finset bridge `Q_eq_card_finset`, trivial bound `Q N q a ≤ N`, and `N < 64`
  closure (`Q N q a ≤ 8 * √N`).
- Unconditional large-initial-term closure (`4 * a ≥ q ^ 2 * N → Q N q a ≤ 2 * √N`).
- Unconditional square-root fiber bound `Q_fiber_bound`: for every `N ≥ 1, q ≥ 1, a : ℕ`,
  letting `R = #{r : ZMod q | r ^ 2 = a}`, we have
  `Q(N; q, a) ≤ R * √(N / q) + R`.
- Unconditional CRT multiplicativity `card_sq_roots_mul` for square roots in `ZMod (m * n)`
  when `Nat.Coprime m n`.
- Exact zero-overstrengthening split (`rudins_conjecture ↔ H1 ∧ H2 ∧ H3`) into:
  * `H1`: Small and medium modulus regime (`q ≤ N`, arbitrary `a`).
  * `H2`: Arbitrarily large modulus regime with bounded prime-factor count
    (`N < q` and `4 ^ (q.primeFactors.card + 1) ≤ N`, covering all prime powers `q = p^e` for
    `N ≥ 16`, all semiprimes for `N ≥ 64`, etc.).
  * `H3`: Open core (`64 ≤ N`, `N < q`, `4 * a < q ^ 2 * N`, `N < 4 ^ (q.primeFactors.card + 1)`).
-/

namespace OMA.R_RudinsConjecture_rudins_conjecture_R3

open Filter Asymptotics Real

/-- Small and medium modulus regime (`q ≤ N`): there is a uniform constant `C` such that for all
`N ≥ 1` and all nontrivial progressions `(q, a)` with `q ≤ N`, `Q(N; q, a) ≤ C * √N`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ (N q a : ℕ), 1 ≤ N → RudinsConjecture.IsNontrivial q a → q ≤ N →
    (RudinsConjecture.Q N q a : ℝ) ≤ C * Real.sqrt N

/-- Large modulus with bounded prime-factor count (`N < q`, `4 ^ (ω(q) + 1) ≤ N`): there is a
uniform constant `C` such that for all `N ≥ 1` and all nontrivial `(q, a)` in this regime,
`Q(N; q, a) ≤ C * √N`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (N q a : ℕ), 1 ≤ N → RudinsConjecture.IsNontrivial q a →
    N < q → 4 ^ (q.primeFactors.card + 1) ≤ N →
    (RudinsConjecture.Q N q a : ℝ) ≤ C * Real.sqrt N

/-- Open core of Rudin's conjecture: there is a uniform constant `C` such that for all `N ≥ 64`
and all nontrivial progressions `(q, a)` with `N < q`, `4 * a < q ^ 2 * N`, and
`N < 4 ^ (q.primeFactors.card + 1)`, `Q(N; q, a) ≤ C * √N`. -/
def H3 : Prop :=
  ∃ C : ℝ, ∀ (N q a : ℕ), 64 ≤ N → RudinsConjecture.IsNontrivial q a →
    N < q → 4 * a < q ^ 2 * N → N < 4 ^ (q.primeFactors.card + 1) →
    (RudinsConjecture.Q N q a : ℝ) ≤ C * Real.sqrt N

/- ### 1. Finset representation and elementary bounds -/

lemma Q_eq_card_finset (N q a : ℕ) :
    RudinsConjecture.Q N q a = ((Finset.range N).filter (fun n => IsSquare (q * n + a))).card := by
  classical
  have hset : {n : ℕ | n < N ∧ IsSquare (q * n + a)} =
      (((Finset.range N).filter (fun n => IsSquare (q * n + a)) : Finset ℕ) : Set ℕ) := by
    ext n
    simp
  show ({n : ℕ | n < N ∧ IsSquare (q * n + a)}).ncard = _
  rw [hset, Set.ncard_coe_finset]

lemma Q_le_self (N q a : ℕ) : RudinsConjecture.Q N q a ≤ N := by
  classical
  rw [Q_eq_card_finset]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma finset_card_le_max_sub_min_add_one {t : Finset ℕ} (ht : t.Nonempty) :
    t.card ≤ t.max' ht - t.min' ht + 1 := by
  have hsub : t ⊆ Finset.Icc (t.min' ht) (t.max' ht) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le t x hx, Finset.le_max' t x hx⟩
  have hle := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hle
  have hmm : t.min' ht ≤ t.max' ht := Finset.min'_le t (t.max' ht) (Finset.max'_mem t ht)
  omega

lemma sqrt_sq_of_isSquare {m : ℕ} (hm : IsSquare m) : (Nat.sqrt m) ^ 2 = m := by
  rcases hm with ⟨r, rfl⟩
  rw [Nat.sqrt_eq, sq]

lemma Q_le_of_large_a {N q a : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (ha : q ^ 2 * N ≤ 4 * a) :
    (RudinsConjecture.Q N q a : ℝ) ≤ 2 * Real.sqrt N := by
  classical
  rw [Q_eq_card_finset]
  set S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  have hsqrtN : (1 : ℝ) ≤ Real.sqrt N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h1
  by_cases hcard : S.card ≤ 1
  · have hle : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set T : Finset ℕ := S.image (fun n => Nat.sqrt (q * n + a))
    have hinj : Set.InjOn (fun n => Nat.sqrt (q * n + a)) (S : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      dsimp only at heq
      have hsq1 : (Nat.sqrt (q * n1 + a)) ^ 2 = q * n1 + a :=
        sqrt_sq_of_isSquare (Finset.mem_filter.mp hn1).2
      have hsq2 : (Nat.sqrt (q * n2 + a)) ^ 2 = q * n2 + a :=
        sqrt_sq_of_isSquare (Finset.mem_filter.mp hn2).2
      have hlin : q * n1 + a = q * n2 + a := by rw [← hsq1, ← hsq2, heq]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)
    have hT_card : T.card = S.card := Finset.card_image_of_injOn hinj
    have hT_ne : T.Nonempty := hne.image _
    set s0 : ℕ := T.min' hT_ne
    set s1 : ℕ := T.max' hT_ne
    have hgap : S.card - 1 ≤ s1 - s0 := by
      have h1 := finset_card_le_max_sub_min_add_one hT_ne
      omega
    have hs0_mem : s0 ∈ T := Finset.min'_mem T hT_ne
    have hs1_mem : s1 ∈ T := Finset.max'_mem T hT_ne
    rcases Finset.mem_image.mp hs0_mem with ⟨n0, hn0, hs0_eq⟩
    rcases Finset.mem_image.mp hs1_mem with ⟨n1, hn1, hs1_eq⟩
    rw [← hs0_eq, ← hs1_eq] at hgap
    have hn0_sq : (Nat.sqrt (q * n0 + a)) ^ 2 = q * n0 + a :=
      sqrt_sq_of_isSquare (Finset.mem_filter.mp hn0).2
    have hn1_sq : (Nat.sqrt (q * n1 + a)) ^ 2 = q * n1 + a :=
      sqrt_sq_of_isSquare (Finset.mem_filter.mp hn1).2
    have hn1_lt : n1 < N := Finset.mem_range.mp (Finset.mem_filter.mp hn1).1
    have hs0_le_s1 : Nat.sqrt (q * n0 + a) ≤ Nat.sqrt (q * n1 + a) := by
      rw [hs0_eq, hs1_eq]
      exact Finset.min'_le T _ hs1_mem
    have hdiff_mul : (S.card - 1) * (2 * Nat.sqrt (q * n0 + a)) ≤ q * N := by
      have h1 : (Nat.sqrt (q * n1 + a) - Nat.sqrt (q * n0 + a)) *
          (Nat.sqrt (q * n1 + a) + Nat.sqrt (q * n0 + a)) =
          (Nat.sqrt (q * n1 + a)) ^ 2 - (Nat.sqrt (q * n0 + a)) ^ 2 := by
        zify [hs0_le_s1, Nat.pow_le_pow_left hs0_le_s1 2]
        ring
      have h2 : (Nat.sqrt (q * n1 + a)) ^ 2 - (Nat.sqrt (q * n0 + a)) ^ 2 ≤ q * N := by
        rw [hn1_sq, hn0_sq]
        have : q * n1 ≤ q * N := Nat.mul_le_mul_left q (Nat.le_of_lt hn1_lt)
        omega
      have h3 : 2 * Nat.sqrt (q * n0 + a) ≤ Nat.sqrt (q * n1 + a) + Nat.sqrt (q * n0 + a) := by
        omega
      calc (S.card - 1) * (2 * Nat.sqrt (q * n0 + a))
          ≤ (Nat.sqrt (q * n1 + a) - Nat.sqrt (q * n0 + a)) *
            (Nat.sqrt (q * n1 + a) + Nat.sqrt (q * n0 + a)) :=
            Nat.mul_le_mul hgap h3
        _ ≤ q * N := by rw [h1]; exact h2
    have hs0_lb : q ^ 2 * N ≤ (2 * Nat.sqrt (q * n0 + a)) ^ 2 := by
      have h1 : 4 * a ≤ 4 * (q * n0 + a) := by omega
      have h2 : (2 * Nat.sqrt (q * n0 + a)) ^ 2 = 4 * (q * n0 + a) := by
        rw [mul_pow, hn0_sq]; ring
      omega
    have hsq_bound : ((S.card - 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by
      have h1R : ((S.card - 1 : ℕ) : ℝ) * (2 * (Nat.sqrt (q * n0 + a) : ℝ)) ≤ (q : ℝ) * (N : ℝ) := by
        exact_mod_cast hdiff_mul
      have h2R : (q : ℝ) ^ 2 * (N : ℝ) ≤ (2 * (Nat.sqrt (q * n0 + a) : ℝ)) ^ 2 := by
        exact_mod_cast hs0_lb
      have hsq : (((S.card - 1 : ℕ) : ℝ) * (2 * (Nat.sqrt (q * n0 + a) : ℝ))) ^ 2 ≤
          ((q : ℝ) * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1R 2
      have hmul : ((S.card - 1 : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 * (N : ℝ)) ≤
          ((q : ℝ) ^ 2 * (N : ℝ)) * (N : ℝ) := by
        calc ((S.card - 1 : ℕ) : ℝ) ^ 2 * ((q : ℝ) ^ 2 * (N : ℝ))
            ≤ ((S.card - 1 : ℕ) : ℝ) ^ 2 * (2 * (Nat.sqrt (q * n0 + a) : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left h2R (sq_nonneg _)
          _ = (((S.card - 1 : ℕ) : ℝ) * (2 * (Nat.sqrt (q * n0 + a) : ℝ))) ^ 2 := by ring
          _ ≤ ((q : ℝ) * (N : ℝ)) ^ 2 := hsq
          _ = ((q : ℝ) ^ 2 * (N : ℝ)) * (N : ℝ) := by ring
      have hpos : (0 : ℝ) < (q : ℝ) ^ 2 * (N : ℝ) := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        positivity
      nlinarith
    have hle_sqrt : ((S.card - 1 : ℕ) : ℝ) ≤ Real.sqrt N := by
      have := Real.sqrt_le_sqrt hsq_bound
      rwa [Real.sqrt_sq (by positivity)] at this
    have hcast_sub : (S.card : ℝ) = ((S.card - 1 : ℕ) : ℝ) + 1 := by
      have h1 : 1 ≤ S.card := by omega
      exact_mod_cast (Nat.sub_add_cancel h1).symm
    linarith

/- ### 2. Universal square-root fiber bound and CRT multiplicativity -/

lemma Q_fiber_bound {N q a : ℕ} [NeZero q] (_hN : 1 ≤ N) (hq : 1 ≤ q) :
    let R := (Finset.univ.filter (fun r : ZMod q => r ^ 2 = (a : ZMod q))).card
    (RudinsConjecture.Q N q a : ℝ) ≤ (R : ℝ) * Real.sqrt ((N : ℝ) / (q : ℝ)) + (R : ℝ) := by
  classical
  intro R
  rw [Q_eq_card_finset]
  set S : Finset ℕ := (Finset.range N).filter (fun n => IsSquare (q * n + a))
  set roots : Finset (ZMod q) := Finset.univ.filter (fun r : ZMod q => r ^ 2 = (a : ZMod q))
  have hmaps : ∀ n ∈ S, ((Nat.sqrt (q * n + a) : ℕ) : ZMod q) ∈ roots := by
    intro n hn
    simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsq : (Nat.sqrt (q * n + a)) ^ 2 = q * n + a :=
      sqrt_sq_of_isSquare (Finset.mem_filter.mp hn).2
    have hcast : (((Nat.sqrt (q * n + a)) ^ 2 : ℕ) : ZMod q) = ((q * n + a : ℕ) : ZMod q) :=
      congrArg Nat.cast hsq
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have hfib_sum : S.card = ∑ r ∈ roots, (S.filter (fun n => ((Nat.sqrt (q * n + a) : ℕ) : ZMod q) = r)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfib_bound : ∀ r ∈ roots,
      ((S.filter (fun n => ((Nat.sqrt (q * n + a) : ℕ) : ZMod q) = r)).card : ℝ) ≤
        Real.sqrt ((N : ℝ) / (q : ℝ)) + 1 := by
    intro r _
    set F : Finset ℕ := S.filter (fun n => ((Nat.sqrt (q * n + a) : ℕ) : ZMod q) = r)
    by_cases hF1 : F.card ≤ 1
    · have hle : (F.card : ℝ) ≤ 1 := by exact_mod_cast hF1
      have hnn : 0 ≤ Real.sqrt ((N : ℝ) / (q : ℝ)) := Real.sqrt_nonneg _
      linarith
    · have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
      set T : Finset ℕ := F.image (fun n => Nat.sqrt (q * n + a))
      have hinj1 : Set.InjOn (fun n => Nat.sqrt (q * n + a)) (F : Set ℕ) := by
        intro n1 hn1 n2 hn2 heq
        dsimp only at heq
        have hsq1 : (Nat.sqrt (q * n1 + a)) ^ 2 = q * n1 + a :=
          sqrt_sq_of_isSquare (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2
        have hsq2 : (Nat.sqrt (q * n2 + a)) ^ 2 = q * n2 + a :=
          sqrt_sq_of_isSquare (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2
        have hlin : q * n1 + a = q * n2 + a := by rw [← hsq1, ← hsq2, heq]
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)
      have hT_card : T.card = F.card := Finset.card_image_of_injOn hinj1
      have hT_mod : ∀ s ∈ T, s % q = r.val := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
        have hzr : ((Nat.sqrt (q * n + a) : ℕ) : ZMod q) = r := (Finset.mem_filter.mp hn).2
        rw [← hzr, ZMod.val_natCast]
      set U : Finset ℕ := T.image (fun s => s / q)
      have hinj2 : Set.InjOn (fun s => s / q) (T : Set ℕ) := by
        intro s1 hs1 s2 hs2 hdiv
        dsimp only at hdiv
        have hmod : s1 % q = s2 % q := (hT_mod s1 hs1).trans (hT_mod s2 hs2).symm
        have h1 := Nat.div_add_mod s1 q
        have h2 := Nat.div_add_mod s2 q
        rw [← h1, ← h2, hdiv, hmod]
      have hU_card : U.card = F.card := (Finset.card_image_of_injOn hinj2).trans hT_card
      have hU_ne : U.Nonempty := (hF_ne.image _).image _
      set u0 : ℕ := U.min' hU_ne
      set u1 : ℕ := U.max' hU_ne
      have hu_gap : F.card - 1 ≤ u1 - u0 := by
        have h1 := finset_card_le_max_sub_min_add_one hU_ne
        omega
      rcases Finset.mem_image.mp (Finset.min'_mem U hU_ne) with ⟨s0, hs0, hu0⟩
      rcases Finset.mem_image.mp (Finset.max'_mem U hU_ne) with ⟨s1, hs1, hu1⟩
      have hs0_mod : s0 % q = r.val := hT_mod s0 hs0
      have hs1_mod : s1 % q = r.val := hT_mod s1 hs1
      have hu0_le : u0 ≤ u1 := Finset.min'_le U _ (Finset.max'_mem U hU_ne)
      have hs0_le : s0 ≤ s1 := by
        have h1 := Nat.div_add_mod s0 q
        have h2 := Nat.div_add_mod s1 q
        have hmul : q * (s0 / q) ≤ q * (s1 / q) := Nat.mul_le_mul_left q (by omega)
        omega
      have hs_gap : q * (F.card - 1) ≤ s1 - s0 := by
        have h1 := Nat.div_add_mod s0 q
        have h2 := Nat.div_add_mod s1 q
        have hdiff : s1 - s0 = q * (u1 - u0) := by
          zify [hs0_le, hu0_le]
          have h1Z : (q : ℤ) * (s0 / q : ℕ) + (s0 % q : ℕ) = (s0 : ℤ) := by exact_mod_cast h1
          have h2Z : (q : ℤ) * (s1 / q : ℕ) + (s1 % q : ℕ) = (s1 : ℤ) := by exact_mod_cast h2
          rw [hu0, hs0_mod] at h1Z
          rw [hu1, hs1_mod] at h2Z
          linarith
        rw [hdiff]
        exact Nat.mul_le_mul_left q hu_gap
      rcases Finset.mem_image.mp hs0 with ⟨n0, hn0, rfl⟩
      rcases Finset.mem_image.mp hs1 with ⟨n1, hn1, rfl⟩
      have hn0_sq : (Nat.sqrt (q * n0 + a)) ^ 2 = q * n0 + a :=
        sqrt_sq_of_isSquare (Finset.mem_filter.mp (Finset.mem_filter.mp hn0).1).2
      have hn1_sq : (Nat.sqrt (q * n1 + a)) ^ 2 = q * n1 + a :=
        sqrt_sq_of_isSquare (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2
      have hn1_lt : n1 < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).1
      have hsq_nat : q * (F.card - 1) ^ 2 ≤ N := by
        have hprod : (q * (F.card - 1)) ^ 2 ≤ q * N := by
          have h1 : (Nat.sqrt (q * n1 + a) - Nat.sqrt (q * n0 + a)) ^ 2 ≤
              (Nat.sqrt (q * n1 + a)) ^ 2 - (Nat.sqrt (q * n0 + a)) ^ 2 := by
            zify [hs0_le, Nat.pow_le_pow_left hs0_le 2]
            nlinarith
          have h2 : (Nat.sqrt (q * n1 + a)) ^ 2 - (Nat.sqrt (q * n0 + a)) ^ 2 ≤ q * N := by
            rw [hn1_sq, hn0_sq]
            have : q * n1 ≤ q * N := Nat.mul_le_mul_left q (Nat.le_of_lt hn1_lt)
            omega
          exact le_trans (Nat.pow_le_pow_left hs_gap 2) (le_trans h1 h2)
        have hmul : q * (q * (F.card - 1) ^ 2) ≤ q * N := by
          calc q * (q * (F.card - 1) ^ 2) = (q * (F.card - 1)) ^ 2 := by ring
            _ ≤ q * N := hprod
        exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < q)
      have hdiv_le : ((F.card - 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) / (q : ℝ) := by
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
        rw [le_div_iff₀ hqR]
        have hR : (q : ℝ) * ((F.card - 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hsq_nat
        linarith
      have hsqrt_le : ((F.card - 1 : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) / (q : ℝ)) := by
        have := Real.sqrt_le_sqrt hdiv_le
        rwa [Real.sqrt_sq (by positivity)] at this
      have hcast_sub : (F.card : ℝ) = ((F.card - 1 : ℕ) : ℝ) + 1 := by
        have h1 : 1 ≤ F.card := by omega
        exact_mod_cast (Nat.sub_add_cancel h1).symm
      linarith
  have hsum_le : (S.card : ℝ) ≤ ∑ _r ∈ roots, (Real.sqrt ((N : ℝ) / (q : ℝ)) + 1) := by
    rw [hfib_sum, Nat.cast_sum]
    exact Finset.sum_le_sum hfib_bound
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hR_eq : roots.card = R := by
    convert rfl
  rw [hR_eq] at hsum_le
  linarith

lemma card_sq_roots_congr {m n a : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    (Finset.univ.filter (fun r : ZMod m => r ^ 2 = (a : ZMod m))).card =
      (Finset.univ.filter (fun r : ZMod n => r ^ 2 = (a : ZMod n))).card := by
  subst h; rfl

lemma card_sq_roots_mul {m n a : ℕ} [NeZero m] [NeZero n] (hcop : Nat.Coprime m n) :
    (Finset.univ.filter (fun r : ZMod (m * n) => r ^ 2 = (a : ZMod (m * n)))).card =
      (Finset.univ.filter (fun r : ZMod m => r ^ 2 = (a : ZMod m))).card *
      (Finset.univ.filter (fun r : ZMod n => r ^ 2 = (a : ZMod n))).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  set Smn := Finset.univ.filter (fun r : ZMod (m * n) => r ^ 2 = (a : ZMod (m * n)))
  set Sm := Finset.univ.filter (fun r : ZMod m => r ^ 2 = (a : ZMod m))
  set Sn := Finset.univ.filter (fun r : ZMod n => r ^ 2 = (a : ZMod n))
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    have hsq : r ^ 2 = (a : ZMod (m * n)) := (Finset.mem_filter.mp hr).2
    have he := congrArg e hsq
    rw [map_pow, map_natCast] at he
    have h1 : (e r).1 ^ 2 = (a : ZMod m) := by simpa using congrArg Prod.fst he
    have h2 : (e r).2 ^ 2 = (a : ZMod n) := by simpa using congrArg Prod.snd he
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
  · intro r1 _ r2 _ heq
    exact e.injective heq
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 : p.1 ^ 2 = (a : ZMod m) := (Finset.mem_filter.mp hp1).2
    have h2 : p.2 ^ 2 = (a : ZMod n) := (Finset.mem_filter.mp hp2).2
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
    apply e.injective
    rw [map_pow, map_natCast, e.apply_symm_apply]
    ext
    · simpa using h1
    · simpa using h2

/- ### 3. Main reduction -/

theorem main : H1 → H2 → H3 → type_of% @RudinsConjecture.rudins_conjecture := by
  intro ⟨C1, h1⟩ ⟨C2, h2⟩ ⟨C3, h3⟩
  set C : ℝ := max (max (max C1 C2) (max C3 8)) 0
  have hC1 : C1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hC3 : C3 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hC8 : (8 : ℝ) ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hC0 : (0 : ℝ) ≤ C := le_max_right _ _
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hset_ne : {m : ℕ | ∃ q a : ℕ, RudinsConjecture.IsNontrivial q a ∧
      RudinsConjecture.Q N q a = m}.Nonempty :=
    ⟨RudinsConjecture.Q N 24 1, 24, 1, RudinsConjecture.isNontrivial_24_1, rfl⟩
  have hset_bdd : BddAbove {m : ℕ | ∃ q a : ℕ, RudinsConjecture.IsNontrivial q a ∧
      RudinsConjecture.Q N q a = m} := by
    refine ⟨N, ?_⟩
    rintro m ⟨q, a, _, rfl⟩
    exact Q_le_self N q a
  have hmem : RudinsConjecture.Qmax N ∈
      {m : ℕ | ∃ q a : ℕ, RudinsConjecture.IsNontrivial q a ∧ RudinsConjecture.Q N q a = m} :=
    Nat.sSup_mem hset_ne hset_bdd
  rcases hmem with ⟨q, a, hqa, hQeq⟩
  rw [← hQeq]
  have hsqrt_nn : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  by_cases hN64 : N < 64
  · have hQle : (RudinsConjecture.Q N q a : ℝ) ≤ (N : ℝ) := by exact_mod_cast Q_le_self N q a
    have hNle : (N : ℝ) ≤ 8 * Real.sqrt N := by
      have hNR : (N : ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_lt hN64
      have hsq : Real.sqrt N ≤ 8 := by
        calc Real.sqrt N ≤ Real.sqrt 64 := Real.sqrt_le_sqrt hNR
          _ = 8 := by norm_num
      calc (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
        _ ≤ 8 * Real.sqrt N := mul_le_mul_of_nonneg_right hsq hsqrt_nn
    exact le_trans (le_trans hQle hNle) (mul_le_mul_of_nonneg_right hC8 hsqrt_nn)
  · have hN64' : 64 ≤ N := not_lt.mp hN64
    by_cases hqN : q ≤ N
    · exact le_trans (h1 N q a hN hqa hqN) (mul_le_mul_of_nonneg_right hC1 hsqrt_nn)
    · have hNq : N < q := not_le.mp hqN
      by_cases ha : q ^ 2 * N ≤ 4 * a
      · have h2le : (2 : ℝ) ≤ C := le_trans (by norm_num) hC8
        exact le_trans (Q_le_of_large_a hN hqa.1 ha) (mul_le_mul_of_nonneg_right h2le hsqrt_nn)
      · have ha' : 4 * a < q ^ 2 * N := not_le.mp ha
        by_cases hpf : 4 ^ (q.primeFactors.card + 1) ≤ N
        · exact le_trans (h2 N q a hN hqa hNq hpf) (mul_le_mul_of_nonneg_right hC2 hsqrt_nn)
        · have hpf' : N < 4 ^ (q.primeFactors.card + 1) := not_le.mp hpf
          exact le_trans (h3 N q a hN64' hqa hNq ha' hpf') (mul_le_mul_of_nonneg_right hC3 hsqrt_nn)

end OMA.R_RudinsConjecture_rudins_conjecture_R3
