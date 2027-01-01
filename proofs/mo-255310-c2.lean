import OMAStatements.S_mo_255310_c2

/-!
# Completions of K(x): the p-adic digits of a rational function (proof)

Notation: `d = deg p ≥ 1`, `S_N = ∑_{n < N} aₙ pⁿ`, `π` the image of `p` in the completion `K_p`.

1. Valuations. In `K_p` the valuation of a polynomial `r` is `exp (-e)` where `pᵉ ∥ r`; so `π` has
   valuation `exp (-1)`, digits have valuation `≤ 1`, and `v(r) ≤ exp (-N)` iff `p^N ∣ r`.
2. Series (`hasSum_iff_bound`). If `v(tₙ) ≤ v(πⁿ)`, then `∑ tₙ = Y` in `K_p` if and only if
   `v(Y - ∑_{n<N} tₙ) ≤ v(π^N)` for all `N` (ultrametric inequality; the valuation topology).
3. Reduction to polynomials (`isExpansion_iff_dvd`). Every `f` can be written
   `f pᵐ = g / q` with `p ∤ q` (split off the `p`-part of the denominator). Multiplying the series by
   `πᵐ`, `f = ∑ aₙ p^(n-m)` holds if and only if `p^N ∣ g - q S_N` for every `N`.
4. Existence (`exists_digits`). Take `u` with `u q ≡ 1 (mod p)`, `G₀ = g`,
   `aₙ = G_n u mod p`, `G_{n+1} = (G_n - q aₙ) / p` (exact). Then `g - q S_N = p^N G_N`.
5. Uniqueness (`digits_unique`). Two digit sequences for the same `g, q` give `p^N ∣ q (S_N - S'_N)`,
   hence `p^N ∣ S_N - S'_N`; if the first `N` digits agree then `p ∣ a_N - a'_N`, a polynomial of
   degree `< d`, so it is `0`. For expansions of the same `f` with the same `m`, apply this to the
   difference, an expansion of `0 = 0/1`.
6. Rational implies recurrent (`linRec_of_rational`). Write `g - q S_N = p^N G_N`; then
   `p G_{N+1} = G_N - q a_N`, so `deg G_N ≤ D = max(deg g, deg q)` for all `N`. The `D + 2`
   polynomials `G_0, …, G_{D+1}` lie in a space of dimension `D + 1`, so `∑ λᵢ Gᵢ = 0` for some
   `λ ≠ 0`. With `h_n = ∑ λᵢ G_{n+i}` and `b_n = ∑ λᵢ a_{n+i}` we get `p h_{n+1} = h_n - q b_n`; by
   induction `h_n = 0`, because `p ∣ q b_n`, `p ∤ q` and `deg b_n < d` force `b_n = 0`. So
   `∑ λᵢ a_{n+i} = 0` for all `n`; dividing by the last nonzero `λᵢ` gives a recurrence
   (`linRec_of_annihilator`). An expansion with shift `m` is first padded with zeros so that
   step 3 applies (`pad`, `linRec_of_pad`).
7. Recurrent implies rational (`rational_of_linRec`). If `a_{n+k} = ∑ cᵢ a_{n+i}`, put
   `q = 1 - ∑ cᵢ p^(k-i)` (so `q ≡ 1 mod p`) and `eₘ = aₘ - ∑_{k-i ≤ m} cᵢ a_{m-(k-i)}`, which is `0`
   for `m ≥ k`. In `K[x][T]`, `(∑_{n<M} aₙ Tⁿ)(1 - ∑ cᵢ T^(k-i)) ≡ ∑_{m<M} eₘ Tᵐ (mod T^M)`;
   evaluating at `T = p` gives `p^M ∣ g - q S_M` with `g = ∑_{m<k} eₘ pᵐ`.
8. Eventually recurrent implies recurrent by adding zero coefficients; coordinates: a recurrence
   for the digits gives the same one for each coefficient sequence, and conversely each
   coefficient sequence gives a rational function `fⱼ` with digits `cⱼ(n) xʲ` (step 7), and
   `∑_{j<d} fⱼ` has the digits `aₙ` (sums of expansions), so step 6 applies.

Prior work: the case `p = x` (rational power series have linearly recurrent coefficients and
conversely, Stanley, Enumerative Combinatorics I, Theorem 4.1.1) and the `p`-adic analogue
(rational iff eventually periodic digits). K. Conrad's comment on the source is discussed in the
statement. The argument above is the standard one for these facts, carried over to digits of
degree `< deg p`.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_255310_c2_aux
open OMA.S_mo_255310_c2 Polynomial IsDedekindDomain

variable {K : Type*} [Field K]

lemma linRec_of_annihilator {V : Type*} [AddCommGroup V] [Module K V] (r : ℕ → V) :
    ∀ (M : ℕ) (l : Fin M → K), l ≠ 0 → (∀ n, ∑ i, l i • r (n + i) = 0) → IsLinRec K r
  | 0, l, hl, _ => absurd (_root_.funext (fun i : Fin 0 => Fin.elim0 i)) hl
  | M + 1, l, hl, h => by
    by_cases hlast : l (Fin.last M) = 0
    · refine linRec_of_annihilator r M (fun i => l i.castSucc) ?_ ?_
      · intro h0
        apply hl
        refine _root_.funext fun i => ?_
        induction i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact congrFun h0 j
      · intro n
        have := h n
        rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at this
        simpa using this
    · rcases M with _ | M
      · refine ⟨1, one_pos, fun _ => 0, fun n => ?_⟩
        have := h (n + 1)
        rw [Fin.sum_univ_one] at this
        simp only [Fin.val_zero, add_zero] at this
        have h0 : l 0 ≠ 0 := hlast
        rw [smul_eq_zero] at this
        simp [this.resolve_left h0]
      · refine ⟨M + 1, Nat.succ_pos _, fun i => -(l i.castSucc) / l (Fin.last (M + 1)), fun n => ?_⟩
        have := h n
        rw [Fin.sum_univ_castSucc] at this
        simp only [Fin.val_last, Fin.val_castSucc] at this
        have hne : l (Fin.last (M + 1)) ≠ 0 := hlast
        have hB := eq_neg_of_add_eq_zero_right this
        have e : r (n + (M + 1)) =
            (l (Fin.last (M + 1)))⁻¹ • (-∑ i : Fin (M + 1), l i.castSucc • r (n + i)) := by
          rw [← hB, smul_smul, inv_mul_cancel₀ hne, one_smul]
        rw [e, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← neg_smul]
        congr 1
        simp only
        rw [div_eq_mul_inv, neg_mul, mul_comm]

lemma linRec_of_eventually {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ → V}
    (h : IsEventuallyLinRec K r) : IsLinRec K r := by
  obtain ⟨N₀, k, hk, c, hc⟩ := h
  refine ⟨N₀ + k, by omega, Fin.append (0 : Fin N₀ → K) c, fun n => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
    Fin.append_right, Fin.val_natAdd]
  have := hc (n + N₀) (by omega)
  rw [← add_assoc, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc]

lemma eventually_of_linRec {V : Type*} [AddCommGroup V] [Module K V] {r : ℕ → V}
    (h : IsLinRec K r) : IsEventuallyLinRec K r := by
  obtain ⟨k, hk, c, hc⟩ := h
  exact ⟨0, k, hk, c, fun n _ => hc n⟩

noncomputable def S (p : K[X]) (a : ℕ → K[X]) (N : ℕ) : K[X] :=
  ∑ n ∈ Finset.range N, a n * p ^ n

lemma S_zero (p : K[X]) (a : ℕ → K[X]) : S p a 0 = 0 := by simp [S]

lemma S_succ (p : K[X]) (a : ℕ → K[X]) (N : ℕ) : S p a (N + 1) = S p a N + a N * p ^ N :=
  Finset.sum_range_succ _ _

noncomputable def st (p q u g : K[X]) : ℕ → K[X]
  | 0 => g
  | n + 1 => (st p q u g n - q * (st p q u g n * u % p)) / p

lemma exists_digits {p q : K[X]} (hp : Irreducible p) (hq : IsCoprime q p) (g : K[X]) :
    ∃ a : ℕ → K[X], (∀ n, (a n).degree < p.degree) ∧ ∀ N, p ^ N ∣ g - q * S p a N := by
  obtain ⟨u, v, huv⟩ := hq
  have key : ∀ n, p * st p q u g (n + 1) = st p q u g n - q * (st p q u g n * u % p) := by
    intro n
    have hdvd : p ∣ st p q u g n - q * (st p q u g n * u % p) := by
      rw [EuclideanDomain.mod_eq_sub_mul_div]
      exact ⟨st p q u g n * v + q * (st p q u g n * u / p),
        by linear_combination (-(st p q u g n)) * huv⟩
    exact EuclideanDomain.mul_div_cancel' hp.ne_zero hdvd
  refine ⟨fun n => st p q u g n * u % p, fun n => degree_mod_lt _ hp.ne_zero, fun N => ?_⟩
  have : ∀ N, g - q * S p (fun n => st p q u g n * u % p) N = p ^ N * st p q u g N := by
    intro N
    induction N with
    | zero => simp [S, st]
    | succ N ih =>
      rw [S_succ, pow_succ, mul_assoc, key]
      linear_combination ih
  exact ⟨_, this N⟩

lemma digits_unique {p q g : K[X]} (hp : Irreducible p) (hq : IsCoprime q p) {a b : ℕ → K[X]}
    (ha : ∀ n, (a n).degree < p.degree) (hb : ∀ n, (b n).degree < p.degree)
    (hSa : ∀ N, p ^ N ∣ g - q * S p a N) (hSb : ∀ N, p ^ N ∣ g - q * S p b N) : a = b := by
  have hd : ∀ N, p ^ N ∣ S p a N - S p b N := by
    intro N
    have h1 : p ^ N ∣ q * (S p a N - S p b N) := by
      have := dvd_sub (hSb N) (hSa N)
      convert this using 1; ring
    exact (hq.pow_right.symm).dvd_of_dvd_mul_left h1
  have key : ∀ N, ∀ n < N, a n = b n := by
    intro N
    induction N with
    | zero => intro n hn; omega
    | succ N ih =>
      intro n hn
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with h | rfl
      · exact ih n h
      · have hS : S p a n = S p b n :=
          Finset.sum_congr rfl (fun i hi => by rw [ih i (Finset.mem_range.mp hi)])
        have e : S p a (n + 1) - S p b (n + 1) = p ^ n * (a n - b n) := by
          rw [S_succ, S_succ, hS]; ring
        have h2 := hd (n + 1)
        rw [e, pow_succ] at h2
        have h3 : p ∣ a n - b n := (mul_dvd_mul_iff_left (pow_ne_zero n hp.ne_zero)).mp h2
        have h4 := eq_zero_of_dvd_of_degree_lt h3
          (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (ha n) (hb n)))
        exact sub_eq_zero.mp h4
  funext n
  exact key (n + 1) n (Nat.lt_succ_self n)

lemma natDegree_digit_lt {p a : K[X]} (hdeg : 0 < p.natDegree)
    (ha : a.degree < p.degree) : a.natDegree < p.natDegree := by
  by_cases h : a = 0
  · rw [h, natDegree_zero]; exact hdeg
  · exact natDegree_lt_natDegree h ha

lemma linRec_of_rational {p q g : K[X]} (hp : Irreducible p) (hq : IsCoprime q p)
    {a : ℕ → K[X]} (ha : ∀ n, (a n).degree < p.degree) (hS : ∀ N, p ^ N ∣ g - q * S p a N) :
    IsLinRec K a := by
  choose G hG using hS
  have hp0 := hp.ne_zero
  have hrec : ∀ N, p * G (N + 1) = G N - q * a N := by
    intro N
    apply mul_left_cancel₀ (pow_ne_zero N hp0)
    rw [← mul_assoc, ← pow_succ, ← hG (N + 1), S_succ, mul_sub, ← hG N]
    ring
  have hG0 : G 0 = g := by have := hG 0; simpa [S] using this.symm
  set d := p.natDegree with hd_def
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hadeg : ∀ n, (a n).natDegree < d := fun n => natDegree_digit_lt hd (ha n)
  set D := max g.natDegree q.natDegree with hD
  have hgD : g.natDegree ≤ D := le_max_left _ _
  have hqD : q.natDegree ≤ D := le_max_right _ _
  have hbound : ∀ N, (G N).natDegree ≤ D := by
    intro N
    induction N with
    | zero => rw [hG0]; exact hgD
    | succ N ih =>
      by_cases h0 : G (N + 1) = 0
      · rw [h0]; simp
      · have hsub : (G N - q * a N).natDegree ≤ D + (d - 1) :=
          (natDegree_sub_le _ _).trans (max_le (by omega)
            (natDegree_mul_le.trans (by have := hadeg N; omega)))
        rw [← hrec, natDegree_mul hp0 h0] at hsub
        omega
  have hmem : ∀ N, G N ∈ degreeLT K (D + 1) := fun N =>
    mem_degreeLT.mpr ((degree_le_of_natDegree_le (hbound N)).trans_lt
      (by exact_mod_cast Nat.lt_succ_self D))
  have : Module.Finite K (degreeLT K (D + 1)) :=
    Module.Finite.equiv (degreeLTEquiv K (D + 1)).symm
  have hfin : Module.finrank K (degreeLT K (D + 1)) = D + 1 :=
    (degreeLTEquiv K (D + 1)).finrank_eq.trans (Module.finrank_fin_fun K)
  let v : Fin (D + 2) → degreeLT K (D + 1) := fun i => ⟨G i, hmem i⟩
  have hnot : ¬ LinearIndependent K v := by
    intro hli
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hfin] at this
    omega
  obtain ⟨l, hl, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hl' : ∑ i, l i • G i = 0 := by
    have := congrArg Subtype.val hl
    simpa [v] using this
  have hrec2 : ∀ n, p * (∑ i : Fin (D + 2), l i • G (n + 1 + i)) =
      ∑ i : Fin (D + 2), l i • G (n + i) - q * ∑ i : Fin (D + 2), l i • a (n + i) := by
    intro n
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_sub, show n + 1 + (i : ℕ) = n + i + 1 by omega, hrec]
  have hdeg_b : ∀ n, (∑ i : Fin (D + 2), l i • a (n + i)).degree < p.degree := by
    intro n
    have hmemb : ∑ i : Fin (D + 2), l i • a (n + i) ∈ degreeLT K d :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (mem_degreeLT.mpr (by rw [hd_def, ← degree_eq_natDegree hp0]; exact ha _))
    rw [mem_degreeLT] at hmemb
    rwa [hd_def, ← degree_eq_natDegree hp0] at hmemb
  have hall : ∀ n, ∑ i : Fin (D + 2), l i • G (n + i) = 0 := by
    intro n
    induction n with
    | zero => simpa using hl'
    | succ n ih =>
      have e := hrec2 n
      rw [ih, zero_sub] at e
      have hpd : p ∣ q * ∑ i : Fin (D + 2), l i • a (n + i) :=
        (dvd_neg).mp ⟨_, e.symm⟩
      have hb0 := eq_zero_of_dvd_of_degree_lt (hq.symm.dvd_of_dvd_mul_left hpd) (hdeg_b n)
      rw [hb0, mul_zero, neg_zero] at e
      exact (mul_eq_zero.mp e).resolve_left hp0
  have hann : ∀ n, ∑ i : Fin (D + 2), l i • a (n + i) = 0 := by
    intro n
    have e := hrec2 n
    rw [hall, hall, mul_zero, zero_sub, zero_eq_neg] at e
    exact eq_zero_of_dvd_of_degree_lt
      (hq.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_zero p)) (hdeg_b n)
  exact linRec_of_annihilator a (D + 2) l (fun h => hi0 (congrFun h i0)) hann

lemma rational_of_linRec {p : K[X]} {a : ℕ → K[X]} (h : IsLinRec K a) :
    ∃ g q : K[X], IsCoprime q p ∧ ∀ N, p ^ N ∣ g - q * S p a N := by
  obtain ⟨k, hk, c, hc⟩ := h
  obtain ⟨W, hW⟩ : ∃ W : Polynomial K[X], W =
      1 - ∑ i : Fin k, Polynomial.C (Polynomial.C (c i)) * Polynomial.X ^ (k - (i : ℕ)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : K[X], q = 1 - ∑ i : Fin k, Polynomial.C (c i) * p ^ (k - (i : ℕ)) :=
    ⟨_, rfl⟩
  have hWq : W.eval p = q := by simp [hW, hq, eval_finsetSum]
  obtain ⟨e, he_def⟩ : ∃ e : ℕ → K[X], e = fun m =>
      a m - ∑ i : Fin k, if k - (i : ℕ) ≤ m then c i • a (m - (k - (i : ℕ))) else 0 :=
    ⟨_, rfl⟩
  have he : ∀ n, e (n + k) = 0 := by
    intro n
    rw [he_def]
    simp only
    rw [hc n, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [if_pos (by omega), show n + k - (k - (i : ℕ)) = n + i by omega]
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ → Polynomial K[X], A = fun M =>
      ∑ n ∈ Finset.range M, Polynomial.C (a n) * Polynomial.X ^ n := ⟨_, rfl⟩
  have hA : ∀ M t, t < M → (A M).coeff t = a t := by
    intro M t ht
    rw [hA_def]
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range M) t (fun n => a n)]
    simp [ht]
  have hcoeff : ∀ M t, t < M → (A M * W).coeff t = e t := by
    intro M t ht
    have hmul : A M * W = A M - ∑ i : Fin k,
        Polynomial.C (Polynomial.C (c i)) * (Polynomial.X ^ (k - (i : ℕ)) * A M) := by
      rw [hW, mul_sub, mul_one, Finset.mul_sum]
      exact congrArg (A M - ·) (Finset.sum_congr rfl fun i _ => by ring)
    rw [hmul, coeff_sub, hA M t ht, finsetSum_coeff, he_def]
    refine congrArg (a t - ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h1
    · rw [hA M _ (by omega), smul_eq_C_mul]
    · rw [mul_zero]
  have hdiv : ∀ M, (Polynomial.X : Polynomial K[X]) ^ M ∣
      A M * W - ∑ m ∈ Finset.range M, Polynomial.C (e m) * Polynomial.X ^ m := by
    intro M
    rw [X_pow_dvd_iff]
    intro t ht
    rw [coeff_sub, hcoeff M t ht, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range M) t (fun n => e n)]
    simp [Finset.mem_range.mpr ht]
  have hev : ∀ M, p ^ M ∣ S p a M * q - ∑ m ∈ Finset.range M, e m * p ^ m := by
    intro M
    have := map_dvd (Polynomial.evalRingHom p) (hdiv M)
    rw [map_pow, coe_evalRingHom, eval_X, eval_sub, eval_mul, hWq, hA_def] at this
    simpa [S, eval_finsetSum] using this
  refine ⟨∑ m ∈ Finset.range k, e m * p ^ m, q, ?_, fun N => ?_⟩
  · refine ⟨1, ∑ i : Fin k, Polynomial.C (c i) * p ^ (k - (i : ℕ) - 1), ?_⟩
    have hs : ∑ i : Fin k, Polynomial.C (c i) * p ^ (k - (i : ℕ) - 1) * p =
        ∑ i : Fin k, Polynomial.C (c i) * p ^ (k - (i : ℕ)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, ← pow_succ, show k - (i : ℕ) - 1 + 1 = k - (i : ℕ) by omega]
    rw [hq, one_mul, Finset.sum_mul, hs, sub_add_cancel]
  · have h2 : p ^ N ∣ ∑ m ∈ Finset.range k, e m * p ^ m - ∑ m ∈ Finset.range N, e m * p ^ m := by
      have e1 := Finset.sum_range_add (fun m => e m * p ^ m) N k
      have e2 := Finset.sum_range_add (fun m => e m * p ^ m) k N
      have e3 : ∑ x ∈ Finset.range N, e (k + x) * p ^ (k + x) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [add_comm k x, he, zero_mul]
      rw [e3, add_zero, add_comm k N, e1] at e2
      rw [← e2, add_sub_cancel_left]
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (pow_dvd_pow p (Nat.le_add_right N j)) _
    have := dvd_sub h2 (hev N)
    convert this using 1
    ring


open Filter Topology WithZero

section Valued

variable {R : Type*} [Field R] [Valued R ℤᵐ⁰]

lemma nhds_ball (x z : R) (hz : Valued.v z ≠ 0) :
    {y | Valued.v (y - x) < Valued.v z} ∈ 𝓝 x := by
  rw [Valued.mem_nhds]
  refine ⟨Units.mk0 (Valued.v.restrict z) ?_, fun y hy => ?_⟩
  · exact ((Valuation.restrict_pos_iff _ _).mpr (zero_lt_iff.mpr hz)).ne'
  · simp only [Set.mem_ofPred_eq, Units.val_mk0] at hy ⊢
    exact (Valuation.restrict_lt_iff _).mp hy

lemma hasSum_iff_bound (t : ℕ → R) (Y π : R) (hπ : Valued.v π = exp (-1))
    (ht : ∀ n, Valued.v (t n) ≤ Valued.v (π ^ n)) :
    HasSum t Y ↔ ∀ N, Valued.v (Y - ∑ n ∈ Finset.range N, t n) ≤ Valued.v (π ^ N) := by
  have hle1 : Valued.v π ≤ 1 := by
    rw [hπ, ← exp_zero, exp_le_exp]; norm_num
  have hmono : ∀ {n N : ℕ}, N ≤ n → Valued.v (π ^ n) ≤ Valued.v (π ^ N) := by
    intro n N h
    rw [map_pow, map_pow]
    exact pow_le_pow_right_of_le_one' hle1 h
  have hπN : ∀ N, Valued.v (π ^ N) ≠ 0 := by
    intro N; rw [map_pow, hπ]; exact pow_ne_zero _ exp_ne_zero
  constructor
  · intro h N
    have hT := h.tendsto_sum_nat
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (hT (nhds_ball Y (π ^ N) (hπN N)))
    have h1 : Valued.v (∑ n ∈ Finset.range (max M0 N), t n - Y) < Valued.v (π ^ N) :=
      hM0 _ (le_max_left _ _)
    have h2 : Valued.v (∑ n ∈ Finset.Ico N (max M0 N), t n) ≤ Valued.v (π ^ N) :=
      Valuation.map_sum_le _ fun n hn => (ht n).trans (hmono (Finset.mem_Ico.mp hn).1)
    have e : Y - ∑ n ∈ Finset.range N, t n =
        -(∑ n ∈ Finset.range (max M0 N), t n - Y) + ∑ n ∈ Finset.Ico N (max M0 N), t n := by
      rw [← Finset.sum_range_add_sum_Ico _ (le_max_right M0 N)]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact h1.le) h2
  · intro h
    show Tendsto _ _ _
    rw [SummationFilter.unconditional_filter, Filter.tendsto_def]
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    have hpow := Valued.tendsto_zero_pow_of_le_exp_neg_one (le_of_eq hπ)
    have h0 : {y : R | Valued.v.restrict (y - 0) < γ.1} ∈ 𝓝 (0 : R) :=
      Valued.mem_nhds.mpr ⟨γ, subset_rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow h0)
    have hN' : Valued.v.restrict (π ^ N) < γ.1 := by simpa using hN N le_rfl
    rw [Filter.mem_atTop_sets]
    refine ⟨Finset.range N, fun s hs => hγ ?_⟩
    simp only [Set.mem_ofPred_eq]
    refine lt_of_le_of_lt ?_ hN'
    rw [Valuation.restrict_le_iff]
    have e : ∑ n ∈ s, t n - Y =
        -(Y - ∑ n ∈ Finset.range N, t n) + ∑ n ∈ s \ Finset.range N, t n := by
      rw [← Finset.sum_sdiff hs]; ring
    rw [e]
    refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact h N)
      (Valuation.map_sum_le _ fun n hn => (ht n).trans (hmono ?_))
    simpa using (Finset.mem_sdiff.mp hn).2

end Valued


section Adic

variable {K : Type*} [Field K] {p : K[X]} (hp : Irreducible p)

lemma asIdeal_place : (place p hp).asIdeal = Ideal.span {p} := rfl

lemma v_alg (r : K[X]) :
    Valued.v (algebraMap K[X] (Completion p hp) r) = (place p hp).intValuation r := by
  rw [show algebraMap K[X] (Completion p hp) r =
      ((algebraMap K[X] (RatFunc K) r : RatFunc K) : Completion p hp) from rfl]
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
    HeightOneSpectrum.valuation_of_algebraMap]

lemma intVal_le_iff (r : K[X]) (N : ℕ) :
    (place p hp).intValuation r ≤ exp (-(N : ℤ)) ↔ p ^ N ∣ r := by
  rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, asIdeal_place, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

lemma intVal_eq_one_iff (r : K[X]) : (place p hp).intValuation r = 1 ↔ ¬ p ∣ r := by
  rw [HeightOneSpectrum.intValuation_eq_one_iff, asIdeal_place, Ideal.mem_span_singleton]

lemma v_pi : Valued.v (algebraMap K[X] (Completion p hp) p) = exp (-1) := by
  rw [v_alg]; exact HeightOneSpectrum.intValuation_singleton _ hp.ne_zero rfl

lemma v_pi_pow (N : ℕ) :
    Valued.v (algebraMap K[X] (Completion p hp) p ^ N) = exp (-(N : ℤ)) := by
  rw [map_pow, v_pi, ← exp_nsmul]; congr 1; simp

lemma pi_ne_zero : algebraMap K[X] (Completion p hp) p ≠ 0 := by
  intro h; have := v_pi hp; rw [h, map_zero] at this; exact exp_ne_zero this.symm

lemma isExpansion_iff_hasSum (f : RatFunc K) (m : ℕ) (a : ℕ → K[X]) :
    IsExpansion p hp f m a ↔ HasSum (fun n => algebraMap K[X] (Completion p hp) (a n) *
        algebraMap K[X] (Completion p hp) p ^ n)
      (algebraMap K[X] (Completion p hp) p ^ m * algebraMap (RatFunc K) (Completion p hp) f) := by
  have hπ := pi_ne_zero hp
  rw [IsExpansion, ← hasSum_mul_left_iff (pow_ne_zero m hπ)]
  apply iff_of_eq
  congr 1
  funext n
  rw [mul_left_comm, ← zpow_natCast (algebraMap K[X] (Completion p hp) p) m, ← zpow_add₀ hπ,
    show ((m : ℤ) + ((n : ℤ) - m)) = (n : ℤ) by ring, zpow_natCast]

lemma isExpansion_iff_dvd {f : RatFunc K} {m : ℕ} {g q : K[X]} (hq : IsCoprime q p)
    (hf : f * algebraMap K[X] (RatFunc K) p ^ m =
      algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) q)
    (a : ℕ → K[X]) :
    IsExpansion p hp f m a ↔ ∀ N, p ^ N ∣ g - q * S p a N := by
  have hqv : Valued.v (algebraMap K[X] (Completion p hp) q) = 1 := by
    rw [v_alg, intVal_eq_one_iff]; exact hp.coprime_iff_not_dvd.mp hq.symm
  have hq0 : algebraMap K[X] (Completion p hp) q ≠ 0 := by
    intro h; rw [h, map_zero] at hqv; exact zero_ne_one hqv
  have hY : algebraMap K[X] (Completion p hp) p ^ m * algebraMap (RatFunc K) (Completion p hp) f
      = algebraMap K[X] (Completion p hp) g / algebraMap K[X] (Completion p hp) q := by
    have := congrArg (algebraMap (RatFunc K) (Completion p hp)) hf
    rw [map_mul, map_pow, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    rw [mul_comm]; exact this
  rw [isExpansion_iff_hasSum, hasSum_iff_bound _ _ _ (v_pi hp)]
  · refine forall_congr' fun N => ?_
    have hS : algebraMap K[X] (Completion p hp) (S p a N) = ∑ n ∈ Finset.range N,
        algebraMap K[X] (Completion p hp) (a n) * algebraMap K[X] (Completion p hp) p ^ n := by
      simp [S, map_sum, map_mul, map_pow]
    have e : algebraMap K[X] (Completion p hp) g / algebraMap K[X] (Completion p hp) q -
        ∑ n ∈ Finset.range N, algebraMap K[X] (Completion p hp) (a n) *
          algebraMap K[X] (Completion p hp) p ^ n =
        algebraMap K[X] (Completion p hp) (g - q * S p a N) /
          algebraMap K[X] (Completion p hp) q := by
      rw [map_sub, map_mul, hS, eq_div_iff hq0, sub_mul, div_mul_cancel₀ _ hq0]
      ring
    rw [hY, e, v_pi_pow, map_div₀, hqv, div_one, v_alg, intVal_le_iff]
  · intro n
    rw [map_mul]
    exact mul_le_of_le_one_left' (by rw [v_alg]; exact HeightOneSpectrum.intValuation_le_one _ _)

include hp in
lemma exists_rep (f : RatFunc K) : ∃ (m : ℕ) (g q : K[X]), IsCoprime q p ∧
    f * algebraMap K[X] (RatFunc K) p ^ m =
      algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) q := by
  obtain ⟨m, q, hndvd, hden⟩ := WfDvdMonoid.max_power_factor (RatFunc.denom_ne_zero f) hp
  refine ⟨m, f.num, q, (hp.coprime_iff_not_dvd.mpr hndvd).symm, ?_⟩
  have hq0 : q ≠ 0 := by rintro rfl; exact hndvd (dvd_zero p)
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  have hp0 : algebraMap K[X] (RatFunc K) p ≠ 0 := (map_ne_zero_iff _ hinj).mpr hp.ne_zero
  have hq0' : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).mpr hq0
  conv_lhs => rw [← RatFunc.num_div_denom f, hden]
  rw [map_mul, map_pow]
  field_simp

end Adic

section Main

variable {K : Type*} [Field K] {p : K[X]} (hp : Irreducible p)

/-- Prepend `j` zero digits. -/
noncomputable def pad (j : ℕ) (a : ℕ → K[X]) : ℕ → K[X] := fun n => if n < j then 0 else a (n - j)

include hp in
lemma zero_degree_lt : (0 : K[X]).degree < p.degree := by
  rw [degree_zero]; exact bot_lt_iff_ne_bot.mpr (fun h => hp.ne_zero (degree_eq_bot.mp h))

include hp in
lemma pad_digit {a : ℕ → K[X]} (ha : IsDigitSeq p a) (j : ℕ) : IsDigitSeq p (pad j a) := by
  intro n
  unfold pad
  split_ifs
  · exact zero_degree_lt hp
  · exact ha _

lemma pad_expansion {f : RatFunc K} {m : ℕ} {a : ℕ → K[X]} (h : IsExpansion p hp f m a)
    (j : ℕ) : IsExpansion p hp f (m + j) (pad j a) := by
  unfold IsExpansion at h ⊢
  rw [← hasSum_nat_add_iff' j]
  have h0 : ∑ i ∈ Finset.range j, algebraMap K[X] (Completion p hp) (pad j a i) *
      algebraMap K[X] (Completion p hp) p ^ ((i : ℤ) - ((m + j : ℕ) : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [pad, Finset.mem_range.mp hi]
  rw [h0, sub_zero]
  refine h.congr_fun fun n => ?_
  simp only [pad, if_neg (show ¬ n + j < j by omega), Nat.add_sub_cancel]
  congr 2
  push_cast; ring

lemma linRec_of_pad {a : ℕ → K[X]} {j : ℕ} (h : IsLinRec K (pad j a)) : IsLinRec K a := by
  obtain ⟨k, hk, c, hc⟩ := h
  refine ⟨k, hk, c, fun n => ?_⟩
  have := hc (n + j)
  simp only [pad] at this
  rw [if_neg (by omega), show n + j + k - j = n + k by omega] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_neg (by omega), show n + j + (i : ℕ) - j = n + i by omega]

lemma expansion_linRec {a : ℕ → K[X]} (ha : IsDigitSeq p a) {f : RatFunc K} {m : ℕ}
    (h : IsExpansion p hp f m a) : IsLinRec K a := by
  obtain ⟨m', g, q, hq, hf⟩ := exists_rep hp f
  have hf' : f * algebraMap K[X] (RatFunc K) p ^ (m + m') =
      algebraMap K[X] (RatFunc K) (g * p ^ m) / algebraMap K[X] (RatFunc K) q := by
    rw [pow_add, map_mul, map_pow,
      show f * (algebraMap K[X] (RatFunc K) p ^ m * algebraMap K[X] (RatFunc K) p ^ m') =
        (f * algebraMap K[X] (RatFunc K) p ^ m') * algebraMap K[X] (RatFunc K) p ^ m by ring,
      hf, div_mul_eq_mul_div]
  have hd := (isExpansion_iff_dvd hp hq hf' (pad m' a)).mp (pad_expansion hp h m')
  exact linRec_of_pad (linRec_of_rational hp hq (pad_digit hp ha m') hd)

lemma linRec_expansion {a : ℕ → K[X]} (h : IsLinRec K a) :
    ∃ f : RatFunc K, IsExpansion p hp f 0 a := by
  obtain ⟨g, q, hq, hS⟩ := rational_of_linRec (p := p) h
  exact ⟨algebraMap K[X] (RatFunc K) g / algebraMap K[X] (RatFunc K) q,
    (isExpansion_iff_dvd hp hq (by simp) a).mpr hS⟩

lemma isExpansion_sum {ι : Type*} (s : Finset ι) (F : ι → RatFunc K) (m : ℕ)
    (A : ι → ℕ → K[X]) (h : ∀ i ∈ s, IsExpansion p hp (F i) m (A i)) :
    IsExpansion p hp (∑ i ∈ s, F i) m (fun n => ∑ i ∈ s, A i n) := by
  unfold IsExpansion at *
  rw [map_sum]
  convert hasSum_sum h using 1
  funext n
  rw [map_sum, Finset.sum_mul]

lemma coeff_linRec {a : ℕ → K[X]} (h : IsLinRec K a) (j : ℕ) :
    IsLinRec K (fun n => (a n).coeff j) := by
  obtain ⟨k, hk, c, hc⟩ := h
  refine ⟨k, hk, c, fun n => ?_⟩
  simp only [hc n, finsetSum_coeff, coeff_smul]

include hp in
lemma linRec_of_coeff {a : ℕ → K[X]} (ha : IsDigitSeq p a)
    (h : ∀ j, IsLinRec K (fun n => (a n).coeff j)) : IsLinRec K a := by
  have hb : ∀ j, IsLinRec K (fun n => monomial j ((a n).coeff j)) := by
    intro j
    obtain ⟨k, hk, c, hc⟩ := h j
    refine ⟨k, hk, c, fun n => ?_⟩
    have := hc n
    simp only at this
    show monomial j ((a (n + k)).coeff j) = ∑ i, c i • monomial j ((a (n + i)).coeff j)
    rw [this, map_sum]
    simp only [map_smul]
  choose F hF using fun j => linRec_expansion hp (hb j)
  have hsum := isExpansion_sum hp (Finset.range p.natDegree) F 0
    (fun j n => monomial j ((a n).coeff j)) (fun j _ => hF j)
  have hd : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have heq : (fun n => ∑ j ∈ Finset.range p.natDegree, monomial j ((a n).coeff j)) = a := by
    funext n; exact (as_sum_range' (a n) _ (natDegree_digit_lt hd (ha n))).symm
  rw [heq] at hsum
  exact expansion_linRec hp ha hsum

lemma expansion_unique {f : RatFunc K} {m : ℕ} {a b : ℕ → K[X]} (ha : IsDigitSeq p a)
    (hb : IsDigitSeq p b) (hfa : IsExpansion p hp f m a) (hfb : IsExpansion p hp f m b) :
    a = b := by
  have hsub : IsExpansion p hp 0 m (a - b) := by
    unfold IsExpansion at *
    have := hfa.sub hfb
    rw [sub_self, ← map_zero (algebraMap (RatFunc K) (Completion p hp))] at this
    refine this.congr_fun fun n => ?_
    rw [Pi.sub_apply, map_sub, sub_mul]
  have hrep : (0 : RatFunc K) * algebraMap K[X] (RatFunc K) p ^ m =
      algebraMap K[X] (RatFunc K) 0 / algebraMap K[X] (RatFunc K) 1 := by simp
  have hd1 := (isExpansion_iff_dvd hp isCoprime_one_left hrep (a - b)).mp hsub
  have hd2 : ∀ N, p ^ N ∣ 0 - 1 * S p 0 N := fun N => by simp [S]
  have hab := digits_unique hp isCoprime_one_left
    (fun n => (degree_sub_le (a n) (b n)).trans_lt (max_lt (ha n) (hb n)))
    (fun _ => zero_degree_lt hp) hd1 hd2
  funext n
  exact sub_eq_zero.mp (congrFun hab n)

end Main

end OMA_mo_255310_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_255310_c2.main := by
  intro K _ p hp
  open OMA_mo_255310_c2_aux in
  refine ⟨fun f => ?_, fun f m a b ha hb hfa hfb => expansion_unique hp ha hb hfa hfb,
    fun a ha => ⟨⟨fun ⟨f, m, h⟩ => expansion_linRec hp ha h,
      fun h => ⟨_, 0, (linRec_expansion hp h).choose_spec⟩⟩,
      ⟨eventually_of_linRec, linRec_of_eventually⟩,
      ⟨fun h => coeff_linRec h, linRec_of_coeff hp ha⟩⟩⟩
  obtain ⟨m, g, q, hq, hf⟩ := OMA_mo_255310_c2_aux.exists_rep hp f
  obtain ⟨a, ha, hS⟩ := OMA_mo_255310_c2_aux.exists_digits hp hq g
  exact ⟨m, a, ha, (OMA_mo_255310_c2_aux.isExpansion_iff_dvd hp hq hf a).mpr hS⟩
