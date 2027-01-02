import OMAReductions.R_arxiv_2011_13217_R2

/-!
# Friedgut Bounded Sparse-Booster Reduction for Sharp Threshold of Random Hypergraph Maker-Breaker

-- Source: Ehud Friedgut, "Sharp thresholds of graph properties, and the k-sat problem", J. Amer. Math. Soc. 12 (1999), 1017–1054; Ehud Friedgut, "Hunting for sharp thresholds", Random Structures & Algorithms 26 (2005), 37–51; Maxime Larcher, "Maker-Breaker Games on Random Hypergraphs", arXiv:2011.13217 (2020), Conjecture 5.1.

Reduces `OMA.R_arxiv_2011_13217_R2.H3` (sharp threshold window for biased `(m, b)` Maker-Breaker
games on `H_{n,s,p}` in the residual global regime `m + 2 < s ∨ 2 * m ≤ b`) to two
sharp-threshold hypotheses:
- `H1`: Friedgut's bounded sparse-booster criterion — if the Maker win probability stays bounded
  away from `0` and `1` across a nontrivial density interval `[x, y']` along a strictly increasing
  subsequence of board sizes, then for every `ε > 0` there is a bounded size `K` such that
  infinitely many boards along the subsequence admit a sparse `s`-uniform hypergraph `B`
  (`|B| ≤ K` and `(s - 1) * |B'| ≤ |⋃ B'|` for all nonempty `B' ⊆ B`) whose planting boosts the
  winning probability at density `y' / n^(s - 1)` to at least `1 - ε`.
- `H2`: Elimination of bounded sparse almost-sure boosters — for any `0 < y' < y` and `η > 0`,
  there is `ε > 0` such that on sufficiently large boards where `F y n ≤ 1 - η`, planting any
  bounded sparse `s`-uniform hypergraph `B` at density `y' / n^(s - 1)` leaves the winning
  probability strictly below `1 - ε`.

Inside this reduction we prove finite game monotonicity, product-measure bounds and density
monotonicity for `winProbability`, midpoint density splitting `x < (x + y)/2 < y`, and
strictly increasing coarse-threshold subsequence extraction.
-/

namespace OMA.R_arxiv_2011_13217_R2_H3_R1

open Filter Finset OMA.S_arxiv_2011_13217
open scoped Topology Classical

private lemma makerWins_mono {n : ℕ} {E F : Finset (Finset (Fin n))} (hEF : E ⊆ F)
    (m b : ℕ) : ∀ (t : ℕ) (U V : Finset (Fin n)),
    makerWins E m b t U V → makerWins F m b t U V
  | 0, _, _, ⟨e, he, hsub⟩ => ⟨e, hEF he, hsub⟩
  | t + 1, U, V, ⟨M, hM, hc, hB⟩ =>
    ⟨M, hM, hc, fun B hBsub hBcard =>
      makerWins_mono hEF m b t ((U \ M) \ B) (V ∪ M) (hB B hBsub hBcard)⟩

private lemma product_measure_sum_one {α : Type} (S : Finset α) (p : ℝ) :
    (∑ U ∈ S.powerset, p ^ U.card * (1 - p) ^ (S.card - U.card)) = 1 := by
  have h := Finset.prod_add (fun _ : α => p) (fun _ => 1 - p) S
  simp only [show p + (1 - p) = 1 by ring, Finset.prod_const_one, Finset.prod_const] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]

private lemma product_measure_insert {α : Type} {S : Finset α} {a : α} (ha : a ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    (∑ U ∈ (insert a S : Finset α).powerset,
      p ^ U.card * (1 - p) ^ ((insert a S : Finset α).card - U.card) * f U) =
    ∑ U ∈ S.powerset,
      p ^ U.card * (1 - p) ^ (S.card - U.card) * (p * f (insert a U) + (1 - p) * f U) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUS : U ⊆ S := Finset.mem_powerset.mp hU
      have haU : a ∉ U := fun h => ha (hUS h)
      have hcard : U.card ≤ S.card := Finset.card_le_card hUS
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haU]
      have hsub1 : S.card + 1 - (U.card + 1) = S.card - U.card := by omega
      have hsub2 : S.card + 1 - U.card = (S.card - U.card) + 1 := by omega
      rw [hsub1, hsub2, pow_succ, pow_succ]
      ring
    · intro U hU V hV hEq
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      have := congrArg (fun T => T.erase a) hEq
      simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
  · rw [Finset.disjoint_left]
    intro U hUS hUim
    rcases Finset.mem_image.mp hUim with ⟨V, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hUS (Finset.mem_insert_self a V))

private lemma product_measure_mono {α : Type} (S : Finset α) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (f : Finset α → ℝ) (hf : ∀ U V, U ⊆ V → f U ≤ f V) :
    (∑ U ∈ S.powerset, p ^ U.card * (1 - p) ^ (S.card - U.card) * f U) ≤
    (∑ U ∈ S.powerset, q ^ U.card * (1 - q) ^ (S.card - U.card) * f U) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    rw [product_measure_insert ha p f, product_measure_insert ha q f]
    have hstep :
        (∑ U ∈ S.powerset,
          p ^ U.card * (1 - p) ^ (S.card - U.card) * (p * f (insert a U) + (1 - p) * f U)) ≤
        (∑ U ∈ S.powerset,
          p ^ U.card * (1 - p) ^ (S.card - U.card) * (q * f (insert a U) + (1 - q) * f U)) := by
      refine Finset.sum_le_sum fun U _ => ?_
      have hwt : 0 ≤ p ^ U.card * (1 - p) ^ (S.card - U.card) := by
        have hp1 : 0 ≤ 1 - p := by linarith
        positivity
      have hdiff : (q * f (insert a U) + (1 - q) * f U) - (p * f (insert a U) + (1 - p) * f U) =
          (q - p) * (f (insert a U) - f U) := by ring
      have hfg : f U ≤ f (insert a U) := hf U (insert a U) (Finset.subset_insert a U)
      have hnonneg : 0 ≤ (q - p) * (f (insert a U) - f U) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    refine hstep.trans (ih (fun U => q * f (insert a U) + (1 - q) * f U) ?_)
    intro U V hUV
    have h1 : f (insert a U) ≤ f (insert a V) := hf _ _ (Finset.insert_subset_insert a hUV)
    have h2 : f U ≤ f V := hf U V hUV
    have hq0 : 0 ≤ q := hp.trans hpq
    have hq1 : 0 ≤ 1 - q := by linarith
    nlinarith

private lemma winProbability_bounds_and_mono (n s m b : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    0 ≤ winProbability n s m b p ∧
    winProbability n s m b p ≤ winProbability n s m b q ∧
    winProbability n s m b q ≤ 1 := by
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  let f : Finset (Finset (Fin n)) → ℝ := fun E => if makerWins E m b n Finset.univ ∅ then 1 else 0
  have hf : ∀ U V, U ⊆ V → f U ≤ f V := by
    intro U V hUV
    dsimp only [f]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (makerWins_mono hUV m b n Finset.univ ∅ h1) h2
    · norm_num
    · exact le_rfl
  have heq : ∀ r : ℝ, winProbability n s m b r =
      ∑ U ∈ S.powerset, r ^ U.card * (1 - r) ^ (S.card - U.card) * f U := by
    intro r
    unfold winProbability
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ => ?_
    dsimp only [f]
    split_ifs <;> simp only [mul_one, mul_zero, S]
  rw [heq p, heq q]
  have hp1 : 0 ≤ 1 - p := by linarith
  have hq0 : 0 ≤ q := hp.trans hpq
  have hq1 : 0 ≤ 1 - q := by linarith
  refine ⟨?_, product_measure_mono S hp hq hpq f hf, ?_⟩
  · refine Finset.sum_nonneg fun U _ => mul_nonneg (by positivity) ?_
    dsimp only [f]; split_ifs <;> norm_num
  · refine le_trans ?_ (product_measure_sum_one S q).le
    refine Finset.sum_le_sum fun U _ => ?_
    have hwt : 0 ≤ q ^ U.card * (1 - q) ^ (S.card - U.card) := by positivity
    have hf1 : f U ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
    nlinarith

private lemma density_tendsto_zero {s : ℕ} (hs : 2 ≤ s) (r : ℝ) :
    Tendsto (fun n : ℕ => r / (n : ℝ) ^ (s - 1)) atTop (𝓝 0) :=
  ((tendsto_pow_atTop (by omega : s - 1 ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop r

private lemma exists_coarse_subseq {m b s : ℕ} (hs : 2 ≤ s) {x y : ℝ}
    (hx : 0 < x) (hxy : x < y)
    (hnot : ¬ Tendsto
      (fun n : ℕ =>
        min (winProbability n s m b (x / (n : ℝ) ^ (s - 1)))
          (1 - winProbability n s m b (y / (n : ℝ) ^ (s - 1))))
      atTop (𝓝 0)) :
    ∃ η : ℝ, 0 < η ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧
        ∀ k : ℕ,
          η ≤ winProbability (u k) s m b (x / (u k : ℝ) ^ (s - 1)) ∧
          winProbability (u k) s m b (((x + y) / 2) / (u k : ℝ) ^ (s - 1)) ≤ 1 - η ∧
          winProbability (u k) s m b (y / (u k : ℝ) ^ (s - 1)) ≤ 1 - η := by
  let g : ℕ → ℝ := fun n =>
    min (winProbability n s m b (x / (n : ℝ) ^ (s - 1)))
      (1 - winProbability n s m b (y / (n : ℝ) ^ (s - 1)))
  have hylen : ∀ᶠ n : ℕ in atTop, y / (n : ℝ) ^ (s - 1) ≤ 1 :=
    (density_tendsto_zero hs y).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hylen
  have hg_nonneg : ∀ n ≥ N0, 0 ≤ g n := by
    intro n hn
    have hxn : 0 ≤ x / (n : ℝ) ^ (s - 1) := by positivity
    have hyn : y / (n : ℝ) ^ (s - 1) ≤ 1 := hN0 n hn
    have hxy_n : x / (n : ℝ) ^ (s - 1) ≤ y / (n : ℝ) ^ (s - 1) :=
      div_le_div_of_nonneg_right hxy.le (by positivity)
    have hbd := winProbability_bounds_and_mono n s m b hxn hyn hxy_n
    exact le_min hbd.1 (by linarith [hbd.2.2])
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨η, hη, hfreq⟩ := hnot
  refine ⟨η, hη, ?_⟩
  have hstep : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      η ≤ winProbability n s m b (x / (n : ℝ) ^ (s - 1)) ∧
      winProbability n s m b (((x + y) / 2) / (n : ℝ) ^ (s - 1)) ≤ 1 - η ∧
      winProbability n s m b (y / (n : ℝ) ^ (s - 1)) ≤ 1 - η := by
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq (max N N0)
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn0 : N0 ≤ n := le_trans (le_max_right _ _) hn
    have hgn : 0 ≤ g n := hg_nonneg n hn0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn] at hdist
    have hmin_x : η ≤ winProbability n s m b (x / (n : ℝ) ^ (s - 1)) :=
      le_trans hdist (min_le_left _ _)
    have hmin_y : η ≤ 1 - winProbability n s m b (y / (n : ℝ) ^ (s - 1)) :=
      le_trans hdist (min_le_right _ _)
    have hmid_le : ((x + y) / 2) / (n : ℝ) ^ (s - 1) ≤ y / (n : ℝ) ^ (s - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hmid_nn : 0 ≤ ((x + y) / 2) / (n : ℝ) ^ (s - 1) :=
      div_nonneg (by linarith) (by positivity)
    have hmid_mono :=
      (winProbability_bounds_and_mono n s m b hmid_nn (hN0 n hn0) hmid_le).2.1
    exact ⟨n, hnN, hmin_x, by linarith, by linarith⟩
  let nextN : ℕ → ℕ := fun N => Classical.choose (hstep N)
  have hnextN : ∀ N, N ≤ nextN N ∧
      η ≤ winProbability (nextN N) s m b (x / (nextN N : ℝ) ^ (s - 1)) ∧
      winProbability (nextN N) s m b (((x + y) / 2) / (nextN N : ℝ) ^ (s - 1)) ≤ 1 - η ∧
      winProbability (nextN N) s m b (y / (nextN N : ℝ) ^ (s - 1)) ≤ 1 - η :=
    fun N => Classical.choose_spec (hstep N)
  let u : ℕ → ℕ := Nat.rec (nextN 0) (fun _ prev => nextN (prev + 1))
  have hu_strict : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change u k < nextN (u k + 1)
    have hge := (hnextN (u k + 1)).1
    omega
  refine ⟨u, hu_strict, fun k => ?_⟩
  cases k with
  | zero => exact (hnextN 0).2
  | succ k => exact (hnextN (u k + 1)).2

/-- Friedgut's bounded sparse-booster criterion for monotone `S_n`-symmetric Maker-Breaker
properties on `H_{n,s,p}` (Friedgut 1999/2005; Larcher arXiv:2011.13217, §5):
if the winning probability stays bounded away from `0` and `1` across `[x, y']` along a
strictly increasing subsequence `u`, then for every `ε > 0` there is a bound `K` such that
infinitely many boards along `u` admit a sparse `s`-uniform hypergraph `B` of size `≤ K`
boosting the winning probability at density `y' / n^(s - 1)` to at least `1 - ε`. -/
def H1 : Prop :=
  ∀ m b s : ℕ, 0 < m → m ≤ b → m + 2 ≤ s → (m + 2 < s ∨ 2 * m ≤ b) →
    ∀ x y' η : ℝ, 0 < x → x < y' → 0 < η →
      ∀ u : ℕ → ℕ, StrictMono u →
        (∀ k : ℕ,
          η ≤ winProbability (u k) s m b (x / (u k : ℝ) ^ (s - 1)) ∧
          winProbability (u k) s m b (y' / (u k : ℝ) ^ (s - 1)) ≤ 1 - η) →
        ∀ ε : ℝ, 0 < ε →
          ∃ K : ℕ, ∃ᶠ k : ℕ in atTop,
            ∃ B : Finset (Finset (Fin (u k))),
              B ⊆ (Finset.univ : Finset (Fin (u k))).powersetCard s ∧
              B.card ≤ K ∧
              (∀ B' : Finset (Finset (Fin (u k))), B' ⊆ B → B'.Nonempty →
                (s - 1) * B'.card ≤ (B'.biUnion id).card) ∧
              1 - ε ≤
                ∑ E ∈ ((Finset.univ : Finset (Fin (u k))).powersetCard s).powerset.filter
                    (fun E => makerWins (E ∪ B) m b (u k) Finset.univ ∅),
                  (y' / (u k : ℝ) ^ (s - 1)) ^ E.card *
                    (1 - y' / (u k : ℝ) ^ (s - 1)) ^
                      (((Finset.univ : Finset (Fin (u k))).powersetCard s).card - E.card)

/-- Elimination of bounded sparse almost-sure boosters for biased `(m, b)` Maker-Breaker on
`H_{n,s,p}` in the residual global regime `m + 2 < s ∨ 2 * m ≤ b`:
for any `0 < y' < y` and `η > 0`, there is `ε > 0` such that on all sufficiently large boards
with `winProbability n s m b (y / n^(s - 1)) ≤ 1 - η`, planting any bounded sparse
`s`-uniform hypergraph `B` at density `y' / n^(s - 1)` leaves the winning probability
strictly below `1 - ε`. -/
def H2 : Prop :=
  ∀ m b s : ℕ, 0 < m → m ≤ b → m + 2 ≤ s → (m + 2 < s ∨ 2 * m ≤ b) →
    ∀ y' y η : ℝ, 0 < y' → y' < y → 0 < η →
      ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
        winProbability n s m b (y / (n : ℝ) ^ (s - 1)) ≤ 1 - η →
        ∀ B : Finset (Finset (Fin n)),
          B ⊆ (Finset.univ : Finset (Fin n)).powersetCard s →
          B.card ≤ K →
          (∀ B' : Finset (Finset (Fin n)), B' ⊆ B → B'.Nonempty →
            (s - 1) * B'.card ≤ (B'.biUnion id).card) →
          ∑ E ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).powerset.filter
              (fun E => makerWins (E ∪ B) m b n Finset.univ ∅),
            (y' / (n : ℝ) ^ (s - 1)) ^ E.card *
              (1 - y' / (n : ℝ) ^ (s - 1)) ^
                (((Finset.univ : Finset (Fin n)).powersetCard s).card - E.card) < 1 - ε

theorem main : H1 → H2 → OMA.R_arxiv_2011_13217_R2.H3 := by
  intro h1 h2 m b s hm hb hs hcase
  dsimp only
  intro x y hx hxy
  by_contra hnot
  obtain ⟨η, hη, u, hu_strict, hu_prop⟩ := exists_coarse_subseq (by omega : 2 ≤ s) hx hxy hnot
  let y' : ℝ := (x + y) / 2
  have hy'x : x < y' := by dsimp [y']; linarith
  have hy'y : y' < y := by dsimp [y']; linarith
  have hy'pos : 0 < y' := hx.trans hy'x
  obtain ⟨ε, hε, hno_boost⟩ := h2 m b s hm hb hs hcase y' y η hy'pos hy'y hη
  obtain ⟨K, hboost⟩ :=
    h1 m b s hm hb hs hcase x y' η hx hy'x hη u hu_strict
      (fun k => ⟨(hu_prop k).1, (hu_prop k).2.1⟩) ε hε
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hno_boost K)
  have hfreq_gt : ∃ k : ℕ, N0 ≤ k ∧
      ∃ B : Finset (Finset (Fin (u k))),
        B ⊆ (Finset.univ : Finset (Fin (u k))).powersetCard s ∧
        B.card ≤ K ∧
        (∀ B' : Finset (Finset (Fin (u k))), B' ⊆ B → B'.Nonempty →
          (s - 1) * B'.card ≤ (B'.biUnion id).card) ∧
        1 - ε ≤
          ∑ E ∈ ((Finset.univ : Finset (Fin (u k))).powersetCard s).powerset.filter
              (fun E => makerWins (E ∪ B) m b (u k) Finset.univ ∅),
            (y' / (u k : ℝ) ^ (s - 1)) ^ E.card *
              (1 - y' / (u k : ℝ) ^ (s - 1)) ^
                (((Finset.univ : Finset (Fin (u k))).powersetCard s).card - E.card) :=
    Filter.frequently_atTop.mp hboost N0
  obtain ⟨k, hkN0, B, hBsub, hBcard, hBsparse, hBge⟩ := hfreq_gt
  have huk_ge : N0 ≤ u k := le_trans hkN0 (hu_strict.id_le k)
  have hBlt := hN0 (u k) huk_ge (hu_prop k).2.2 B hBsub hBcard hBsparse
  linarith

end OMA.R_arxiv_2011_13217_R2_H3_R1
