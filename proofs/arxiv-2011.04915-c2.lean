import OMAStatements.S_arxiv_2011_04915_c2
import Mathlib

namespace CD20
open OMA.S_arxiv_2011_04915_c2 Classical Polynomial Filter Topology

section combi
variable {V : Type} [Fintype V] (G : SimpleGraph V) {K : Type} [CommRing K]

lemma Z_eq (S : Finset V) (x : K) :
    Z G S x = ∑ I ∈ S.powerset, if Indep G I then x ^ I.card else 0 := by
  unfold Z; rw [Finset.sum_filter]

noncomputable def N (u : V) : Finset V := Finset.univ.filter fun y => G.Adj u y

lemma indep_insert (u : V) (I : Finset V) :
    Indep G (insert u I) ↔ Indep G I ∧ ∀ y ∈ I, ¬ G.Adj u y := by
  unfold Indep
  constructor
  · intro h
    exact ⟨fun a ha b hb => h a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
      fun y hy => h u (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨h1, h2⟩ a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact G.loopless.irrefl _
    · exact h2 b hb'
    · exact fun h => h2 a ha' h.symm
    · exact h1 a ha' b hb'

lemma Z_rec (S : Finset V) (u : V) (hu : u ∈ S) (x : K) :
    Z G S x = Z G (S.erase u) x + x * Z G (S.erase u \ N G u) x := by
  have hs : (S.erase u \ (N G u)).powerset
      = (S.erase u).powerset.filter (fun I => ∀ y ∈ I, ¬ G.Adj u y) := by
    ext I
    simp only [N, Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    exact ⟨fun h => ⟨fun y hy => (h hy).1, fun y hy => (h hy).2⟩, fun h y hy => ⟨h.1 hy, h.2 y hy⟩⟩
  rw [Z_eq, Z_eq, Z_eq, hs]
  conv_lhs => rw [← Finset.insert_erase hu]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase u S), Finset.sum_filter, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun I hI => ?_
  have hnot : u ∉ I := fun h => Finset.notMem_erase u S (Finset.mem_powerset.1 hI h)
  rw [Finset.card_insert_of_notMem hnot]
  by_cases h1 : Indep G I <;> by_cases h2 : ∀ y ∈ I, ¬ G.Adj u y
  · rw [if_pos ((indep_insert G u I).2 ⟨h1, h2⟩), if_pos h2, if_pos h1]; ring
  · rw [if_neg (fun h => h2 ((indep_insert G u I).1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 ((indep_insert G u I).1 h).1), if_pos h2, if_neg h1, mul_zero]
  · rw [if_neg (fun h => h1 ((indep_insert G u I).1 h).1), if_neg h2, mul_zero]

noncomputable def P (S : Finset V) : ℂ[X] := Z G S (X : ℂ[X])

lemma P_eval (S : Finset V) (z : ℂ) : (P G S).eval z = Z G S z := by
  simp [P, Z, eval_finsetSum]

lemma Z_zero (S : Finset V) : Z G S (0 : ℂ) = 1 := by
  rw [Z_eq, Finset.sum_eq_single ∅]
  · simp [Indep]
  · intro I _ hI
    have : I.card ≠ 0 := by simpa using hI
    simp [this]
  · simp

lemma P_deg (S : Finset V) : (P G S).natDegree ≤ Fintype.card V := by
  refine natDegree_sum_le_of_forall_le _ _ fun I _ => ?_
  rw [natDegree_X_pow]; exact Finset.card_le_univ I

lemma X_not_dvd (S : Finset V) : ¬ (X : ℂ[X]) ∣ P G S := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero, P_eval, Z_zero]; exact one_ne_zero

/-- the correlation of `D` and `v` -/
noncomputable def E (S D : Finset V) (v : V) : ℂ[X] :=
  P G (S \ D) * P G (S.erase v) - P G S * P G ((S \ D).erase v)

lemma dvd_E : ∀ (n : ℕ) (S D : Finset V) (v : V), (∀ u ∈ D, (n : ℕ∞) ≤ G.edist v u) →
    (X : ℂ[X]) ^ (n + 1) ∣ E G S D v
  | 0, S, D, v, _ => by
    rw [zero_add, pow_one, X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [E, P_eval, Z_zero]
  | n + 1, S, D, v, hD => by
    have single : ∀ (S : Finset V) (u : V), ((n + 1 : ℕ) : ℕ∞) ≤ G.edist v u →
        (X : ℂ[X]) ^ (n + 1 + 1) ∣ E G S {u} v := by
      intro S u hu
      by_cases huS : u ∈ S
      · have huv : u ≠ v := by
          rintro rfl
          simp at hu
        have ih := dvd_E n (S.erase u) (N G u) v (fun w hw => by
          have hadj : G.Adj u w := by simpa [N] using hw
          have h1 : G.edist v u ≤ G.edist v w + G.edist w u := G.edist_triangle
          rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj.symm] at h1
          have h2 := hu.trans h1
          push_cast at h2
          exact (ENat.add_le_add_iff_right (by simp)).1 h2)
        have e1 : P G S = P G (S.erase u) + X * P G (S.erase u \ N G u) := Z_rec G S u huS X
        have e2 : P G (S.erase v) = P G ((S.erase u).erase v)
            + X * P G ((S.erase u \ N G u).erase v) := by
          have := Z_rec G (S.erase v) u (Finset.mem_erase.2 ⟨huv, huS⟩) (X : ℂ[X])
          rw [Finset.erase_right_comm, Finset.erase_sdiff_comm] at this
          exact this
        have e3 : E G S {u} v = -(X * E G (S.erase u) (N G u) v) := by
          unfold E
          rw [Finset.sdiff_singleton_eq_erase, e1, e2]; ring
        rw [e3, pow_succ']
        exact (mul_dvd_mul_left _ ih).neg_right
      · have : E G S {u} v = 0 := by
          unfold E
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem huS]; ring
        rw [this]; exact dvd_zero _
    induction D using Finset.induction_on with
    | empty => simp [E]
    | insert u D hu ih =>
      have h1 := ih fun w hw => hD w (Finset.mem_insert_of_mem hw)
      have h2 := single (S \ D) u (hD u (Finset.mem_insert_self _ _))
      refine prime_X.pow_dvd_of_dvd_mul_left _ (X_not_dvd G (S \ D)) ?_
      have e : S \ insert u D = (S \ D) \ {u} := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
      have : P G (S \ D) * E G S (insert u D) v
          = P G ((S \ D) \ {u}) * E G S D v + P G S * E G (S \ D) {u} v := by
        unfold E; rw [e]; ring
      rw [this]
      exact dvd_add (h1.mul_left _) (h2.mul_left _)

end combi

section analysis

lemma tail {e : ℕ → ℂ} {M R : ℝ} (hR : 0 < R) (he : ∀ k, ‖e k‖ ≤ M / R ^ k) {z : ℂ}
    (hz : ‖z‖ < R) (m : ℕ) :
    Summable (fun i => e (i + m) * z ^ (i + m)) ∧
      ‖∑' i, e (i + m) * z ^ (i + m)‖ ≤ M * (‖z‖ / R) ^ m / (1 - ‖z‖ / R) := by
  have h0 : 0 ≤ ‖z‖ / R := by positivity
  have h1 : ‖z‖ / R < 1 := (div_lt_one hR).2 hz
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (M * (‖z‖ / R) ^ m)
  have hb : ∀ i, ‖e (i + m) * z ^ (i + m)‖ ≤ M * (‖z‖ / R) ^ m * (‖z‖ / R) ^ i := by
    intro i
    rw [norm_mul, norm_pow]
    calc _ ≤ M / R ^ (i + m) * ‖z‖ ^ (i + m) := mul_le_mul_of_nonneg_right (he _) (by positivity)
      _ = _ := by rw [div_pow, div_pow, pow_add, pow_add]; field_simp
  exact ⟨Summable.of_norm_bounded hg.summable hb, by
    simpa [div_eq_mul_inv] using tsum_of_norm_bounded hg hb⟩

/-- logarithm of a product of factors `1 - z w` -/
lemma log_prod {R : ℝ} (hR : 0 < R) (s : Multiset ℂ) (hs : ∀ w ∈ s, ‖w‖ ≤ 1 / R) :
    ∃ c : ℕ → ℂ, c 0 = 0 ∧ (∀ k, ‖c k‖ ≤ s.card / R ^ k) ∧ ∀ z : ℂ, ‖z‖ < R →
      ∃ L, HasSum (fun k => c k * z ^ k) L ∧ Complex.exp L = (s.map fun w => 1 - z * w).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, rfl, by simp, fun z _ => ⟨0, by simpa using hasSum_zero, by simp⟩⟩
  | cons w s ih =>
    obtain ⟨c, c0, hc, hL⟩ := ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)
    have hw := hs w (Multiset.mem_cons_self w s)
    refine ⟨fun k => c k - w ^ k / k, by simp [c0], fun k => ?_, fun z hz => ?_⟩
    · have h1 : ‖w ^ k / (k : ℂ)‖ ≤ 1 / R ^ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · rw [norm_div, norm_pow, Complex.norm_natCast]
          have h2 : ‖w‖ ^ k ≤ 1 / R ^ k := by
            rw [← one_div_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw k
          exact (div_le_self (by positivity) (by exact_mod_cast hk)).trans h2
      calc _ ≤ ‖c k‖ + ‖w ^ k / (k : ℂ)‖ := norm_sub_le _ _
        _ ≤ s.card / R ^ k + 1 / R ^ k := add_le_add (hc k) h1
        _ = _ := by rw [Multiset.card_cons]; push_cast; ring
    · obtain ⟨L, h1, h2⟩ := hL z hz
      have hzw : ‖z * w‖ < 1 := by
        rw [norm_mul]
        calc _ ≤ ‖z‖ * (1 / R) := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          _ < 1 := by rw [mul_one_div]; exact (div_lt_one hR).2 hz
      have hne : 1 - z * w ≠ 0 := by
        intro h
        have : z * w = 1 := (sub_eq_zero.1 h).symm
        rw [this] at hzw; simp at hzw
      refine ⟨L + Complex.log (1 - z * w), ?_, ?_⟩
      · have h3 := h1.sub (Complex.hasSum_taylorSeries_neg_log hzw)
        rw [sub_neg_eq_add] at h3
        refine h3.congr_fun fun k => ?_
        rw [mul_pow]; ring
      · rw [Complex.exp_add, h2, Complex.exp_log hne, Multiset.map_cons, Multiset.prod_cons, mul_comm]

lemma log_poly {R : ℝ} (hR : 0 < R) {n : ℕ} (p : ℂ[X]) (hp : p.natDegree ≤ n) (h0 : p.eval 0 = 1)
    (hz : ∀ z : ℂ, ‖z‖ < R → p.eval z ≠ 0) :
    ∃ c : ℕ → ℂ, c 0 = 0 ∧ (∀ k, ‖c k‖ ≤ n / R ^ k) ∧ ∀ z : ℂ, ‖z‖ < R →
      ∃ L, HasSum (fun k => c k * z ^ k) L ∧ Complex.exp L = p.eval z := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at h0
  have hroot : ∀ r ∈ p.roots, R ≤ ‖r‖ := fun r hr => by
    by_contra h
    exact hz r (not_le.1 h) ((mem_roots hp0).1 hr)
  obtain ⟨c, c0, h1, h2⟩ := log_prod hR (p.roots.map fun r => r⁻¹) (fun w hw => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hw
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hR (hroot r hr))
  refine ⟨c, c0, fun k => (h1 k).trans ?_, fun z hz' => ?_⟩
  · rw [Multiset.card_map]
    have : ((Multiset.card p.roots : ℕ) : ℝ) ≤ n := by exact_mod_cast (card_roots' p).trans hp
    gcongr
  · obtain ⟨L, h3, h4⟩ := h2 z hz'
    refine ⟨L, h3, h4.trans ?_⟩
    have hsplit : ∀ y, p.eval y = p.leadingCoeff * (p.roots.map fun r => y - r).prod := fun y =>
      (IsAlgClosed.splits p).eval_eq_prod_roots y
    have h5 := hsplit 0
    rw [h0] at h5
    rw [hsplit z, Multiset.map_map]
    have h6 : (p.roots.map fun r => z - r).prod
        = (p.roots.map fun r => 0 - r).prod * (p.roots.map fun r => 1 - z * r⁻¹).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun r hr => ?_
      have : r ≠ 0 := by
        rintro rfl
        have := hroot 0 hr
        simp at this; linarith
      field_simp; ring
    rw [h6, ← mul_assoc, ← h5, one_mul]; rfl

/-- a power series which is `O(z ^ d)` at the origin has no coefficients below `d` -/
lemma coeff_zero {e : ℕ → ℂ} {M R : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (he : ∀ k, ‖e k‖ ≤ M / R ^ k) {d : ℕ} {C : ℝ}
    (hO : ∀ᶠ z : ℂ in 𝓝 0, ‖∑' i, e i * z ^ i‖ ≤ C * ‖z‖ ^ d) : ∀ k < d, e k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_contra hne
    have hpos : 0 < ‖e k‖ := norm_pos_iff.2 hne
    set C' := |C| + 2 * M / R ^ (k + 1) with hC'
    have hC0 : 0 ≤ C' := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hO
    set t := min (min (δ / 2) (R / 2)) (min 1 (‖e k‖ / (2 * (C' + 1)))) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have t2 : t ≤ R / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have t3 : t ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have t4 : t ≤ ‖e k‖ / (2 * (C' + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have nt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg t0.le]
    have hzR : ‖(t : ℂ)‖ < R := by rw [nt]; linarith
    have h1 := hball (y := (t : ℂ)) (by rw [dist_zero_right, nt]; linarith)
    have hs0 := (tail hR he hzR 0).1
    simp only [add_zero] at hs0
    obtain ⟨_, h2⟩ := tail hR he hzR (k + 1)
    have h3 := hs0.sum_add_tsum_nat_add (k + 1)
    have h4 : ∑ i ∈ Finset.range (k + 1), e i * (t : ℂ) ^ i = e k * (t : ℂ) ^ k := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [ih i hi (hi.trans hk), zero_mul]
    rw [h4] at h3
    have h5 : ‖e k‖ * t ^ k ≤ C * t ^ d + M * (t / R) ^ (k + 1) / (1 - t / R) := by
      have : e k * (t : ℂ) ^ k = (∑' i, e i * (t : ℂ) ^ i) - ∑' i, e (i + (k + 1)) * (t : ℂ) ^ (i + (k + 1)) := by
        rw [← h3]; ring
      calc ‖e k‖ * t ^ k = ‖e k * (t : ℂ) ^ k‖ := by rw [norm_mul, norm_pow, nt]
        _ ≤ _ := by
          rw [nt] at h1 h2
          rw [this]
          exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have h6 : C * t ^ d ≤ |C| * t ^ (k + 1) :=
      mul_le_mul (le_abs_self C) (pow_le_pow_of_le_one t0.le t1 hk) (by positivity) (abs_nonneg _)
    have h7 : M * (t / R) ^ (k + 1) / (1 - t / R) ≤ 2 * M / R ^ (k + 1) * t ^ (k + 1) := by
      have : t / R ≤ 1 / 2 := by rw [div_le_iff₀ hR]; linarith
      rw [div_le_iff₀ (by linarith), div_pow]
      have h8 : 0 ≤ M * (t ^ (k + 1) / R ^ (k + 1)) := by positivity
      have h9 : 2 * M / R ^ (k + 1) * t ^ (k + 1) * (1 - t / R)
          = M * (t ^ (k + 1) / R ^ (k + 1)) * (2 * (1 - t / R)) := by ring
      rw [h9]
      nlinarith
    have h8 : ‖e k‖ * t ^ k ≤ (C' * t) * t ^ k := by
      have : (C' * t) * t ^ k = |C| * t ^ (k + 1) + 2 * M / R ^ (k + 1) * t ^ (k + 1) := by
        rw [hC']; ring
      linarith
    have h9 : ‖e k‖ ≤ C' * t := le_of_mul_le_mul_right h8 (by positivity)
    have h10 : (C' + 1) * t ≤ ‖e k‖ / 2 := by
      calc _ ≤ (C' + 1) * (‖e k‖ / (2 * (C' + 1))) := mul_le_mul_of_nonneg_left t4 (by positivity)
        _ = _ := by field_simp
    nlinarith

lemma ratio {R : ℝ} (hR : 0 < R) {n d : ℕ} (p1 p2 p3 p4 : ℂ[X])
    (h1 : p1.natDegree ≤ n ∧ p1.eval 0 = 1 ∧ ∀ z : ℂ, ‖z‖ < R → p1.eval z ≠ 0)
    (h2 : p2.natDegree ≤ n ∧ p2.eval 0 = 1 ∧ ∀ z : ℂ, ‖z‖ < R → p2.eval z ≠ 0)
    (h3 : p3.natDegree ≤ n ∧ p3.eval 0 = 1 ∧ ∀ z : ℂ, ‖z‖ < R → p3.eval z ≠ 0)
    (h4 : p4.natDegree ≤ n ∧ p4.eval 0 = 1 ∧ ∀ z : ℂ, ‖z‖ < R → p4.eval z ≠ 0)
    (hd : X ^ d ∣ p1 * p2 - p3 * p4) (x : ℝ) (hx : 0 < x) (hxR : x < R) :
    ∃ y : ℝ, |y| ≤ 4 * n * (x / R) ^ d / (1 - x / R) ∧
      ‖p1.eval (x : ℂ) * p2.eval (x : ℂ)‖ = Real.exp y * ‖p3.eval (x : ℂ) * p4.eval (x : ℂ)‖ := by
  obtain ⟨c1, a1, b1, L1⟩ := log_poly hR p1 h1.1 h1.2.1 h1.2.2
  obtain ⟨c2, a2, b2, L2⟩ := log_poly hR p2 h2.1 h2.2.1 h2.2.2
  obtain ⟨c3, a3, b3, L3⟩ := log_poly hR p3 h3.1 h3.2.1 h3.2.2
  obtain ⟨c4, a4, b4, L4⟩ := log_poly hR p4 h4.1 h4.2.1 h4.2.2
  set e : ℕ → ℂ := fun k => c1 k + c2 k - c3 k - c4 k with he
  have e0 : e 0 = 0 := by simp [he, a1, a2, a3, a4]
  have hM : (0 : ℝ) ≤ 4 * n := by positivity
  have hb : ∀ k, ‖e k‖ ≤ (4 * n : ℝ) / R ^ k := fun k => by
    have t1 := norm_sub_le (c1 k + c2 k - c3 k) (c4 k)
    have t2 := norm_sub_le (c1 k + c2 k) (c3 k)
    have t3 := norm_add_le (c1 k) (c2 k)
    have : (4 * n : ℝ) / R ^ k = n / R ^ k + n / R ^ k + n / R ^ k + n / R ^ k := by ring
    rw [this]
    linarith [b1 k, b2 k, b3 k, b4 k]
  have hexp : ∀ z : ℂ, ‖z‖ < R → p1.eval z * p2.eval z
      = Complex.exp (∑' i, e i * z ^ i) * (p3.eval z * p4.eval z) := by
    intro z hz
    obtain ⟨l1, s1, x1⟩ := L1 z hz
    obtain ⟨l2, s2, x2⟩ := L2 z hz
    obtain ⟨l3, s3, x3⟩ := L3 z hz
    obtain ⟨l4, s4, x4⟩ := L4 z hz
    have hs : HasSum (fun k => e k * z ^ k) (l1 + l2 - l3 - l4) := by
      refine (((s1.add s2).sub s3).sub s4).congr_fun fun k => ?_
      simp only [he]; ring
    rw [hs.tsum_eq, ← x1, ← x2, ← x3, ← x4, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  obtain ⟨q, hq⟩ := hd
  -- the logarithm is O(z^d)
  have small : ∀ᶠ z : ℂ in 𝓝 0, ‖∑' i, e i * z ^ i‖ ≤ 1 / 2 := by
    have hlim : Tendsto (fun z : ℂ => (4 * n : ℝ) * (‖z‖ / R) ^ 1 / (1 - ‖z‖ / R)) (𝓝 0) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => (4 * n : ℝ) * (‖z‖ / R) ^ 1 / (1 - ‖z‖ / R)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa [ContinuousAt] using this
    filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      Metric.ball_mem_nhds (0 : ℂ) hR] with z h5 h6
    have hz : ‖z‖ < R := by simpa using h6
    have hs0 := (tail hR hb hz 0).1
    simp only [add_zero] at hs0
    have h7 := hs0.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one, e0, zero_mul, zero_add] at h7
    rw [← h7]
    exact (tail hR hb hz 1).2.trans h5
  have cont : ContinuousAt (fun z : ℂ => q.eval z / (p3.eval z * p4.eval z)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [h3.2.1, h4.2.1]; norm_num
  have bdd : ∀ᶠ z : ℂ in 𝓝 0, ‖q.eval z / (p3.eval z * p4.eval z)‖
      < ‖q.eval 0 / (p3.eval 0 * p4.eval 0)‖ + 1 :=
    cont.norm.eventually (eventually_lt_nhds (lt_add_one _))
  set B := ‖q.eval 0 / (p3.eval 0 * p4.eval 0)‖ + 1 with hB
  have hO : ∀ᶠ z : ℂ in 𝓝 0, ‖∑' i, e i * z ^ i‖ ≤ (2 * B) * ‖z‖ ^ d := by
    filter_upwards [small, bdd, Metric.ball_mem_nhds (0 : ℂ) hR] with z s1 s2 s3
    have hz : ‖z‖ < R := by simpa using s3
    set g := ∑' i, e i * z ^ i with hg
    have h5 := hexp z hz
    have hne : p3.eval z * p4.eval z ≠ 0 := mul_ne_zero (h3.2.2 z hz) (h4.2.2 z hz)
    have h6 : Complex.exp g - 1 = z ^ d * (q.eval z / (p3.eval z * p4.eval z)) := by
      have h7 := congrArg (eval z) hq
      simp only [eval_sub, eval_mul, eval_pow, eval_X] at h7
      rw [← mul_div_assoc, eq_div_iff hne]
      linear_combination h7 - h5
    have h7 := Complex.norm_exp_sub_one_sub_id_le (x := g) (by linarith)
    have h8 : ‖g‖ ≤ ‖Complex.exp g - 1‖ + ‖Complex.exp g - 1 - g‖ := by
      have := norm_sub_le (Complex.exp g - 1) (Complex.exp g - 1 - g)
      rwa [sub_sub_cancel] at this
    have h9 : ‖Complex.exp g - 1‖ ≤ ‖z‖ ^ d * B := by
      rw [h6, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left s2.le (by positivity)
    nlinarith [norm_nonneg g]
  have hz0 := coeff_zero hR hM hb hO
  have nx : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hxR' : ‖(x : ℂ)‖ < R := by rw [nx]; exact hxR
  have hs0 := (tail hR hb hxR' 0).1
  simp only [add_zero] at hs0
  have h7 := hs0.sum_add_tsum_nat_add d
  rw [Finset.sum_eq_zero (fun i hi => by rw [hz0 i (Finset.mem_range.1 hi), zero_mul]), zero_add] at h7
  have h8 := (tail hR hb hxR' d).2
  rw [h7, nx] at h8
  refine ⟨(∑' i, e i * (x : ℂ) ^ i).re, (Complex.abs_re_le_norm _).trans h8, ?_⟩
  rw [hexp _ hxR', norm_mul, Complex.norm_exp]

end analysis

section marg
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- the vertices still free after the boundary condition `A` on `T` -/
noncomputable def free (U T A : Finset V) : Finset V := {y ∈ U \ T | ∀ a ∈ A, ¬ G.Adj a y}

lemma sum_cond (U T A : Finset V) (hTU : T ⊆ U) (hA : A ⊆ T) (hi : Indep G A) (x : ℝ) :
    ∑ I ∈ U.powerset with Indep G I ∧ I ∩ T = A, x ^ I.card
      = x ^ A.card * Z G (free G U T A) x := by
  unfold Z
  rw [Finset.mul_sum]
  refine Finset.sum_bij' (fun I _ => I \ T) (fun J _ => A ∪ J) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    obtain ⟨h1, h2, h3⟩ := hI
    refine ⟨fun y hy => ?_, fun a ha b hb => h2 a (Finset.mem_sdiff.1 ha).1 b (Finset.mem_sdiff.1 hb).1⟩
    have hy := Finset.mem_sdiff.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨h1 hy.1, hy.2⟩, fun a ha hadj => ?_⟩
    have haI : a ∈ I := (Finset.mem_inter.1 (h3 ▸ ha)).1
    exact h2 a haI y hy.1 hadj
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
    obtain ⟨h1, h2⟩ := hJ
    have hJ' : ∀ y ∈ J, y ∈ U ∧ y ∉ T ∧ ∀ a ∈ A, ¬ G.Adj a y := fun y hy => by
      have := Finset.mem_filter.1 (h1 hy)
      exact ⟨(Finset.mem_sdiff.1 this.1).1, (Finset.mem_sdiff.1 this.1).2, this.2⟩
    refine ⟨Finset.union_subset (hA.trans hTU) fun y hy => (hJ' y hy).1, ?_, ?_⟩
    · intro a ha b hb
      rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
      · exact hi a ha b hb
      · exact (hJ' b hb).2.2 a ha
      · exact fun h => (hJ' a ha).2.2 b hb h.symm
      · exact h2 a ha b hb
    · ext y
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, hT⟩
        · exact h
        · exact absurd hT (hJ' y h).2.1
      · exact fun h => ⟨Or.inl h, hA h⟩
  · intro I hI
    simp only [Finset.mem_filter] at hI
    rw [← hI.2.2, Finset.union_comm]
    exact Finset.sdiff_union_inter I T
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hJ
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hT⟩
      · exact absurd (hA h) hT
      · exact h
    · exact fun h => ⟨Or.inr h, (Finset.mem_sdiff.1 (Finset.mem_filter.1 (hJ.1 h)).1).2⟩
  · intro I hI
    simp only [Finset.mem_filter] at hI
    rw [← pow_add]
    congr 1
    rw [← hI.2.2, add_comm]
    exact (Finset.card_sdiff_add_card_inter I T).symm

lemma Z_pos (S : Finset V) {x : ℝ} (hx : 0 < x) : 0 < Z G S x := by
  unfold Z
  refine Finset.sum_pos (fun I _ => by positivity) ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, fun a ha => ?_⟩⟩
  simp at ha

lemma Z_le (S : Finset V) (v : V) {x : ℝ} (hx : 0 < x) : Z G (S.erase v) x ≤ Z G S x := by
  unfold Z
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun I _ _ => by positivity
  exact Finset.filter_subset_filter _ (Finset.powerset_mono.2 (Finset.erase_subset _ _))

lemma occ_eq {T A : Finset V} {v : V} (hv : v ∉ T) (hA : A ⊆ T) (hi : Indep G A) {x : ℝ}
    (hx : 0 < x) :
    occupied G x T A v = 1 - Z G ((free G Finset.univ T A).erase v) x / Z G (free G Finset.univ T A) x := by
  have h1 := sum_cond G Finset.univ T A (Finset.subset_univ _) hA hi x
  have h2 := sum_cond G (Finset.univ.erase v) T A
    (fun y hy => Finset.mem_erase.2 ⟨fun h => hv (h ▸ hy), Finset.mem_univ _⟩) hA hi x
  have e1 : free G (Finset.univ.erase v) T A = (free G Finset.univ T A).erase v := by
    ext y; simp only [free, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and]; tauto
  rw [e1] at h2
  rw [Finset.powerset_univ] at h1
  have h3 : (∑ I : Finset V with Indep G I ∧ I ∩ T = A ∧ v ∈ I, x ^ I.card)
      + ∑ I ∈ (Finset.univ.erase v).powerset with Indep G I ∧ I ∩ T = A, x ^ I.card
      = ∑ I : Finset V with Indep G I ∧ I ∩ T = A, x ^ I.card := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun I : Finset V => Indep G I ∧ I ∩ T = A) (fun I => v ∈ I)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.subset_iff,
        Finset.mem_erase, and_true]
      constructor
      · rintro ⟨a, b⟩; exact ⟨b, fun h => a h rfl⟩
      · rintro ⟨a, b⟩; exact ⟨fun y hy h => b (h ▸ hy), a⟩
  unfold occupied
  have hp : 0 < x ^ A.card * Z G (free G Finset.univ T A) x := mul_pos (by positivity) (Z_pos G _ hx)
  rw [h1] at h3 ⊢
  rw [h2] at h3
  rw [div_eq_iff hp.ne', eq_sub_of_add_eq h3]
  have := (Z_pos G (free G Finset.univ T A) hx).ne'
  field_simp

end marg

lemma Z_cast {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (x : ℝ) :
    Z G S (x : ℂ) = ((Z G S x : ℝ) : ℂ) := by
  unfold Z; push_cast; rfl

/-- comparison of vacancy probabilities after removing far vertices -/
lemma compare {V : Type} [Fintype V] (G : SimpleGraph V) {R x : ℝ} (hx : 0 < x) (hxR : x < R)
    (hz : ∀ (S : Finset V) (z : ℂ), ‖z‖ < R → Z G S z ≠ 0) (S D : Finset V) (v : V) (d : ℕ)
    (hD : ∀ u ∈ D, (d : ℕ∞) ≤ G.edist v u) :
    ∃ y : ℝ, |y| ≤ 4 * Fintype.card V * (x / R) ^ (d + 1) / (1 - x / R) ∧
      Z G (S.erase v) x / Z G S x = Real.exp y * (Z G ((S \ D).erase v) x / Z G (S \ D) x) := by
  have hR : 0 < R := hx.trans hxR
  have h : ∀ S, (P G S).natDegree ≤ Fintype.card V ∧ (P G S).eval 0 = 1 ∧
      ∀ z : ℂ, ‖z‖ < R → (P G S).eval z ≠ 0 := fun S =>
    ⟨P_deg G S, by rw [P_eval, Z_zero], fun z h => by rw [P_eval]; exact hz S z h⟩
  obtain ⟨y, h1, h2⟩ := ratio hR _ _ _ _ (h (S \ D)) (h (S.erase v)) (h S) (h ((S \ D).erase v))
    (dvd_E G d S D v hD) x hx hxR
  refine ⟨y, h1, ?_⟩
  have n : ∀ S, ‖(P G S).eval (x : ℂ)‖ = Z G S x := fun S => by
    rw [P_eval, Z_cast, Complex.norm_real, Real.norm_of_nonneg (Z_pos G S hx).le]
  rw [norm_mul, norm_mul, n, n, n, n] at h2
  have := (Z_pos G S hx).ne'
  have := (Z_pos G (S \ D) hx).ne'
  field_simp
  linarith

lemma exp_diff {q q0 y y' : ℝ} {q' : ℝ} (h1 : q = Real.exp y * q0) (h2 : q' = Real.exp y' * q0)
    (hq : 0 < q ∧ q ≤ 1) (hq' : 0 < q' ∧ q' ≤ 1) : |q - q'| ≤ |y| + |y'| := by
  have e1 : q' = Real.exp (y' - y) * q := by
    rw [h1, h2, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : q = Real.exp (y - y') * q' := by
    rw [h1, h2, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have a1 := Real.add_one_le_exp (y' - y)
  have a2 := Real.add_one_le_exp (y - y')
  have b1 := neg_abs_le y
  have b2 := le_abs_self y
  have b3 := neg_abs_le y'
  have b4 := le_abs_self y'
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right a2 hq'.1.le]
  · nlinarith [mul_le_mul_of_nonneg_right a1 hq.1.le]

end CD20

open CD20 OMA.S_arxiv_2011_04915_c2 Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915_c2.main := by
  intro V _ G R x hx hxR hz T A A' v d hv hA hA' hi hi' hd
  have hR : 0 < R := hx.trans hxR
  have r1 : x / R < 1 := (div_lt_one hR).2 hxR
  have r0 : 0 < x / R := div_pos hx hR
  rw [occ_eq G hv hA hi hx, occ_eq G hv hA' hi' hx]
  set S := free G Finset.univ T A with hS
  set S' := free G Finset.univ T A' with hS'
  have b : ∀ S : Finset V, 0 < Z G (S.erase v) x / Z G S x ∧ Z G (S.erase v) x / Z G S x ≤ 1 := fun S =>
    ⟨div_pos (Z_pos G _ hx) (Z_pos G _ hx), (div_le_one (Z_pos G _ hx)).2 (Z_le G S v hx)⟩
  have bS := b S
  have bS' := b S'
  have e : ∀ a b : ℝ, |1 - a - (1 - b)| = |a - b| := fun a b => by rw [← abs_neg]; congr 1; ring
  rw [e]
  rcases d with _ | d
  · have hV : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.2 ⟨v⟩
    have h1 : |Z G (S.erase v) x / Z G S x - Z G (S'.erase v) x / Z G S' x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [bS.1, bS.2, bS'.1, bS'.2]
    refine h1.trans ?_
    rw [pow_zero, mul_one, le_div_iff₀ (by linarith)]
    linarith
  · have far : ∀ B B' : Finset V, B ⊆ T → B' ⊆ T → (∀ t ∈ T, ¬ (t ∈ B ↔ t ∈ B') → ((d + 1 : ℕ) : ℕ∞) ≤ G.edist v t) →
        ∀ u ∈ free G Finset.univ T B \ free G Finset.univ T B', (d : ℕ∞) ≤ G.edist v u := by
      intro B B' hB hB' h u hu
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      have h5 : ∃ a ∈ B', G.Adj a u := by
        by_contra hcon
        push Not at hcon
        exact h2 (Finset.mem_filter.2 ⟨h3, hcon⟩)
      obtain ⟨a, ha, hadj⟩ := h5
      have h6 := h a (hB' ha) (fun hh => h4 a (hh.2 ha) hadj)
      have h7 : G.edist v a ≤ G.edist v u + G.edist u a := G.edist_triangle
      rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj.symm] at h7
      have h8 := h6.trans h7
      push_cast at h8
      exact (ENat.add_le_add_iff_right (by simp)).1 h8
    obtain ⟨y, y1, y2⟩ := compare G hx hxR hz S (S \ S') v d (far A A' hA hA' hd)
    obtain ⟨y', y1', y2'⟩ := compare G hx hxR hz S' (S' \ S) v d
      (far A' A hA' hA fun t ht h => hd t ht fun h' => h h'.symm)
    have es : S \ (S \ S') = S' \ (S' \ S) := by
      ext t; simp only [Finset.mem_sdiff]; tauto
    rw [← es] at y2'
    refine (exp_diff y2 y2' bS bS').trans ((add_le_add y1 y1').trans (le_of_eq ?_))
    ring
