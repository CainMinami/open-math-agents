import OMAStatements.S_oeis_a368364

/-!
Proof of the A368364 generating function. For b >= 2, k >= 3, N = b^k, a start s in the window
[N - b^2, N - 1] is written s = b*w + v with u = b^(k-1) - w in [1, b] and v < b. One comma step
from such s either crosses N, ends the sequence, or moves to the state (u - v - 1, v - 1)
(or to a state with last digit b - 1, which always crosses). By strong induction on u the
failing states are exactly those with v + 2 <= b and u = (n^2+3n)/2 + n*i, v = i + n for some
n >= 1. This gives a bijection with the pairs (n, i), n >= 1, (n^2+3n)/2 + n*i <= b, minus the
pair (1, b - 2), and the generating function follows by comparing coefficients.
-/

namespace OMA.Aux_oeis_a368364
open OMA.S_oeis_a368364 PowerSeries
open scoped Classical PowerSeries.WithPiTopology

theorem reaches_iff {b s N : ℕ} (h : s < N) :
    Reaches b s N ↔ ∃ y, commaNext b s = some y ∧ Reaches b y N := by
  have hseq : ∀ j, commaSeq b s (j + 1) = (commaNext b s).bind (fun y => commaSeq b y j) := by
    intro j
    induction j with
    | zero => simp [commaSeq]
    | succ j ih => rw [commaSeq, ih, Option.bind_assoc]; rfl
  constructor
  · rintro ⟨_ | j, x, hj, hx⟩
    · cases hj; omega
    · obtain ⟨y, hy, hj⟩ := Option.bind_eq_some_iff.1 ((hseq j).symm.trans hj)
      exact ⟨y, hy, j, x, hj, hx⟩
  · rintro ⟨y, hy, j, x, hj, hx⟩
    exact ⟨j + 1, x, by rw [hseq, hy]; exact hj, hx⟩

theorem lead {b m d z : ℕ} (hd : 1 ≤ d) (hdb : d < b) (h1 : d * b ^ m ≤ z)
    (h2 : z < (d + 1) * b ^ m) : leadDigit b z = d := by
  rw [leadDigit, Nat.log_eq_of_pow_le_of_lt_pow (m := m)]
  · exact Nat.div_eq_of_lt_le h1 h2
  · exact (Nat.le_mul_of_pos_left _ hd).trans h1
  · rw [pow_succ']; exact h2.trans_le (Nat.mul_le_mul_right _ hdb)

theorem step {b k x : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hx1 : b ^ k - b ^ 2 ≤ x) (hx2 : x < b ^ k) :
    Reaches b x (b ^ k) ↔ b ^ k ≤ x + b * (x % b) + 1 ∨
      x + b * (x % b) + (b - 1) < b ^ k ∧ Reaches b (x + b * (x % b) + (b - 1)) (b ^ k) := by
  have hk' := mul_pow_sub_one (show k ≠ 0 by omega) b
  have h2 : b ^ 2 ≤ b ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : b * (x % b + 1) ≤ b ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by omega))
  rw [mul_add_one] at h3
  have h4 : b ^ 2 ≤ b ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have L : ∀ y < b, leadDigit b (x + b * (x % b) + y) =
      if x + b * (x % b) + y < b ^ k then b - 1 else 1 := by
    intro y hy
    split_ifs
    · refine lead (m := k - 1) (by omega) (by omega) ?_ ?_
      · rw [Nat.sub_mul, one_mul]; omega
      · rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]; omega
    · exact lead (m := k) le_rfl hb (by omega) (by omega)
  have key : ∀ y, Admissible b x y → y = 1 ∧ b ^ k ≤ x + b * (x % b) + 1 ∨
      y = b - 1 ∧ x + b * (x % b) + (b - 1) < b ^ k := by
    rintro y ⟨-, h5, h6⟩
    rw [L y h5] at h6
    split_ifs at h6 with h7 <;> subst h6
    · exact Or.inr ⟨rfl, h7⟩
    · exact Or.inl ⟨rfl, by omega⟩
  rw [reaches_iff hx2]
  constructor
  · rintro ⟨y, hy, hr⟩
    unfold commaNext at hy
    split_ifs at hy with h
    cases hy
    rcases key _ (Nat.find_spec h) with ⟨-, h1⟩ | ⟨e, h1⟩
    · exact Or.inl h1
    · rw [e] at hr; exact Or.inr ⟨h1, hr⟩
  · rintro (h1 | ⟨h1, hr⟩)
    · have h : ∃ y, Admissible b x y := ⟨1, le_rfl, hb, by rw [L 1 hb, if_neg (by omega)]⟩
      have := (Nat.find_spec h).1
      exact ⟨_, dif_pos h, 0, _, rfl, by omega⟩
    · have h : ∃ y, Admissible b x y :=
        ⟨b - 1, by omega, by omega, by rw [L _ (by omega), if_pos h1]⟩
      have := key _ (Nat.find_spec h)
      refine ⟨_, ?_, hr⟩
      rw [commaNext, dif_pos h, show Nat.find h = b - 1 by omega]

def T (n : ℕ) : ℕ := (n ^ 2 + 3 * n) / 2

theorem two_T (n : ℕ) : 2 * T n = n ^ 2 + 3 * n :=
  Nat.two_mul_div_two_of_even (by simp [Nat.even_add, Nat.even_mul, Nat.even_pow, parity_simps])

theorem T_succ (n : ℕ) : T (n + 1) = T n + n + 2 := by
  have := two_T n
  have := two_T (n + 1)
  nlinarith

theorem bnd {n i : ℕ} (h : 1 ≤ n) : 2 * n + i ≤ T n + n * i := by
  refine add_le_add ?_ (Nat.le_mul_of_pos_left i h)
  have := Nat.le_self_pow two_ne_zero n
  unfold T; omega

/-- the failing states -/
def P (b u v : ℕ) : Prop :=
  v + 2 ≤ b ∧ ∃ n i, 1 ≤ n ∧ u = T n + n * i ∧ v = i + n

theorem P_iff {b u v : ℕ} :
    P b u v ↔ v + 2 ≤ b ∧ 1 ≤ v ∧ (u = v + 1 ∨ P b (u - v - 1) (v - 1)) := by
  constructor
  · rintro ⟨hb, _ | _ | m, i, hn, rfl, rfl⟩
    · cases hn
    · exact ⟨hb, by omega, Or.inl (by simp [T]; omega)⟩
    · have := T_succ (m + 1)
      have := add_one_mul (m + 1) i
      exact ⟨hb, by omega, Or.inr ⟨by omega, m + 1, i, by omega, by omega, by omega⟩⟩
  · rintro ⟨hb, hv, rfl | ⟨-, m, i, hm, hu, hv'⟩⟩
    · exact ⟨hb, 1, v - 1, le_rfl, by simp [T]; omega, by omega⟩
    · have := T_succ m
      have := add_one_mul m i
      have := bnd (i := i) hm
      exact ⟨hb, m + 1, i, by omega, by omega, by omega⟩

theorem core {b k M : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) (hN : b ^ k = b * M) :
    ∀ u w v, w + u = M → 1 ≤ u → u ≤ b → v < b →
      (¬ Reaches b (b * w + v) (b ^ k) ↔ P b u v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro w v hwu hu1 hub hv
  have hbM : b * M = b * w + b * u := by rw [← hwu, mul_add]
  have hbub : b * u ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hub
  have hbu1 : b ≤ b * u := Nat.le_mul_of_pos_right _ hu1
  have hmod : ∀ c < b, (b * w + c) % b = c := fun c hc => by simp [Nat.mod_eq_of_lt hc]
  have hcr : ∀ c < b, u ≤ c ∨ u = c + 1 ∧ c + 1 = b → Reaches b (b * w + c) (b ^ k) := by
    intro c hc h
    refine (step hb hk (by omega) (by omega)).2 (Or.inl ?_)
    rw [hmod c hc]
    rcases h with h | ⟨rfl, h⟩
    · have := Nat.mul_le_mul_left b h; omega
    · rw [mul_add_one] at hbM; omega
  rw [P_iff]
  by_cases hc : u ≤ v ∨ u = v + 1 ∧ v + 1 = b
  · refine iff_of_false (not_not_intro (hcr v hv hc)) ?_
    rintro ⟨h1, -, h2 | ⟨-, n, i, hn, h2, -⟩⟩
    · omega
    · have := bnd (i := i) hn; omega
  rw [step hb hk (by omega) (by omega), hmod v hv]
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · refine iff_of_false (not_not_intro (Or.inr ⟨by omega, ?_⟩)) (by simp)
    simpa using hcr (b - 1) (by omega) (by omega)
  obtain h2 | h2 : u = v + 1 ∨ v + 2 ≤ u := by omega
  · subst h2
    rw [mul_add_one] at hbM
    exact iff_of_true (by rintro (h | ⟨h, -⟩) <;> omega) ⟨by omega, hv0, Or.inl rfl⟩
  · have h3 := Nat.mul_le_mul_left b h2
    rw [mul_add] at h3
    rw [or_iff_right (by omega), and_iff_right (by omega),
      show b * w + v + b * v + (b - 1) = b * (w + v + 1) + (v - 1) by
        rw [mul_add_one, mul_add]; omega,
      ih (u - v - 1) (by omega) (w + v + 1) (v - 1) (by omega) (by omega) (by omega) (by omega),
      and_iff_right (by omega : v + 2 ≤ b), and_iff_right (by omega : 1 ≤ v),
      or_iff_right (by omega)]

def Rset (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter
    (fun p => 1 ≤ p.1 ∧ T p.1 + p.1 * p.2 ≤ b)

theorem mem_R {t n i : ℕ} : (n, i) ∈ Rset t ↔ 1 ≤ n ∧ T n + n * i ≤ t := by
  simp only [Rset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine and_iff_right_of_imp fun h => ?_
  have := bnd (i := i) h.1
  omega

theorem T_inj {a b i j : ℕ} (e1 : T a + a * i = T b + b * j) (e2 : i + a = j + b) : a = b := by
  wlog h : a ≤ b generalizing a b i j
  · exact (this e1.symm e2.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain rfl : i = j + d := by omega
  have := two_T a
  have := two_T (a + d)
  nlinarith

theorem count {b k : ℕ} (hb : 2 ≤ b) (hk : 3 ≤ k) : A b k + 1 = (Rset b).card := by
  have hN := (mul_pow_sub_one (show k ≠ 0 by omega) b).symm
  have hbM := Nat.le_self_pow (show k - 1 ≠ 0 by omega) b
  generalize b ^ (k - 1) = M at hN hbM
  have hmem : (1, b - 2) ∈ Rset b := mem_R.2 ⟨le_rfl, by simp [T]; omega⟩
  rw [← Finset.card_erase_add_one hmem, A]
  congr 1
  symm
  refine Finset.card_bij (fun p _ => b * (M - (T p.1 + p.1 * p.2)) + (p.2 + p.1)) ?_ ?_ ?_
  · rintro ⟨n, i⟩ hp
    rw [Finset.mem_erase, mem_R, ne_eq, Prod.mk.injEq] at hp
    obtain ⟨hne, hn, hu⟩ := hp
    have := bnd (i := i) hn
    have hv : i + n + 2 ≤ b := by omega
    have hbu : b * (T n + n * i) ≤ b ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hu
    have := Nat.le_mul_of_pos_right b (show 0 < T n + n * i by omega)
    have := Nat.mul_le_mul_left b (hu.trans hbM)
    rw [Finset.mem_filter, Finset.mem_Icc]
    dsimp only
    refine ⟨by rw [Nat.mul_sub]; omega,
      (core hb hk hN _ _ (i + n) (Nat.sub_add_cancel (hu.trans hbM)) (by omega) hu (by omega)).2
        ⟨hv, n, i, hn, rfl, rfl⟩⟩
  · rintro ⟨n, i⟩ hp ⟨m, j⟩ hq h
    rw [Finset.mem_erase, mem_R] at hp hq
    have := bnd (i := i) hp.2.1
    have := bnd (i := j) hq.2.1
    have h1 : i + n < b := by omega
    have h2 : j + m < b := by omega
    have hv := congrArg (· % b) h
    have hd := congrArg (· / b) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    simp only [Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
      add_zero] at hd
    obtain rfl := T_inj (a := n) (b := m) (by omega) hv
    obtain rfl : i = j := by omega
    rfl
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_Icc] at hs
    obtain ⟨⟨hs1, hs2⟩, hnr⟩ := hs
    have hdm := Nat.div_add_mod s b
    have hv := Nat.mod_lt s (show 0 < b by omega)
    have : 0 < b ^ k := by positivity
    have hw1 : s / b < M := Nat.div_lt_of_lt_mul (by omega)
    have hw2 : M - b ≤ s / b := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.sub_mul, mul_comm M, ← sq]; omega
    obtain ⟨hv2, n, i, hn, hu, he⟩ := (core hb hk hN (M - s / b) (s / b) (s % b) (by omega) (by omega)
      (by omega) hv).1 (by rwa [hdm])
    refine ⟨(n, i), ?_, ?_⟩
    · rw [Finset.mem_erase, mem_R]
      exact ⟨by rintro ⟨⟩; omega, hn, by omega⟩
    · simp only [← hu, ← he, Nat.sub_sub_self hw1.le, hdm]

theorem card_R (t : ℕ) : ((Rset t).card : ℚ) =
    ∑ m ∈ Finset.range (t + 1), coeff m (∑' n, summand n) := by
  have h0 : ∀ m n, m < n → coeff m (summand n) = 0 := fun m n h => by
    have := bnd (i := 0) (show 1 ≤ n by omega)
    rw [summand, if_neg (by omega), coeff_X_pow_mul', if_neg]
    unfold T at this; omega
  have hs : Summable summand :=
    (PowerSeries.WithPiTopology.summable_iff_summable_coeff ℚ).2 fun m =>
      summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn => h0 _ _ (by simpa using hn)
  have h1 : ∀ m ∈ Finset.range (t + 1),
      coeff m (∑' n, summand n) = ∑ n ∈ Finset.range (t + 1), coeff m (summand n) := by
    intro m hm
    rw [← ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).1 hs.hasSum m).tsum_eq]
    exact tsum_eq_sum fun n hn => h0 _ _ (by simp at hm hn; omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Rset, Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [summand]
  have hc : ∀ m, coeff m (summand n) = if T n ≤ m then if n ∣ m - T n then 1 else 0 else 0 := by
    intro m
    have h : (1 - X ^ n : ℚ⟦X⟧)⁻¹ = expand n hn (mk 1) := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hn]), ← expand_X n hn,
        ← map_one (expand n hn), ← map_sub, ← map_mul, mk_one_mul_one_sub_eq_one]
    rw [summand, if_neg hn, h, coeff_X_pow_mul', coeff_expand]
    simp [T]; congr
  simp only [hc, ← ite_and, Finset.sum_boole]
  refine congrArg Nat.cast (Finset.card_bij (fun i _ => T n + n * i) (fun i hi => ?_)
    (fun i _ j _ h => ?_) fun m hm => ?_)
  · simp at hi ⊢; omega
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (Nat.add_left_cancel h)
  · simp at hm
    obtain ⟨h2, h3, q, hq⟩ := hm
    have := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hn)
    exact ⟨q, by simp; omega, by omega⟩

theorem gf : ∀ k : ℕ, 3 ≤ k →
    PowerSeries.mk (fun n => if 2 ≤ n then (A n k : ℚ) else 0) =
      ((∑' n : ℕ, summand n) - X ^ 2) * (1 - X)⁻¹ := by
  intro k hk
  have h : (1 - X : ℚ⟦X⟧)⁻¹ = mk 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), mk_one_mul_one_sub_eq_one]
  ext t
  rw [h, sub_mul, map_sub, coeff_X_pow_mul', coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, Pi.one_apply, mul_one, ← card_R]
  split_ifs with ht
  · rw [← count ht hk]; push_cast; ring
  · rw [show (Rset t).card = 0 by interval_cases t <;> decide]; simp

end OMA.Aux_oeis_a368364

open OMA.S_oeis_a368364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a368364.main := by
  exact OMA.Aux_oeis_a368364.gf
