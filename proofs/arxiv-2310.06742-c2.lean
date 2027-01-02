import OMAStatements.S_arxiv_2310_06742_c2
import Mathlib

/-!
Proof of arxiv-2310.06742-c2. Source of the argument: Liam Cregg, Fady Alajaji and Serdar Yuksel, Sliding Window Codes:
Near-Optimality and Q-Learning for Zero-Delay Coding, https://arxiv.org/abs/2310.06742 (Theorems III.3 to III.5,
Corollary III.7 and their proofs in the appendix; the contraction lemma is due to Dobrushin and, for filters, to
McDonald and Yuksel). Written here with worst-case expectations over all policies in place of the suprema of the paper.
-/

namespace C2P
open Finset hiding expect
open OMA.S_arxiv_2310_06742_c2

section Gen
variable {S U Y : Type*} [Fintype Y] {p : S → U → Y → ℝ} {next : S → U → Y → S}

lemma expect_mono (hp : ∀ s u y, 0 ≤ p s u y) (g : S → U) (n : ℕ) {f f' : S → ℝ} (h : ∀ s, f s ≤ f' s) (s : S) :
    expect p next g n f s ≤ expect p next g n f' s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)

lemma expect_nonneg (hp : ∀ s u y, 0 ≤ p s u y) (g : S → U) (n : ℕ) {f : S → ℝ} (h : ∀ s, 0 ≤ f s) (s : S) :
    0 ≤ expect p next g n f s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact sum_nonneg fun y _ => mul_nonneg (hp _ _ _) (ih _)

lemma sum_p_const_le (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) (s : S) (u : U) {C : ℝ} (hC : 0 ≤ C) :
    ∑ y, p s u y * C ≤ C := by
  rw [← sum_mul]
  nlinarith [hp1 s u]

lemma expect_le_const (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) (g : S → U) (n : ℕ)
    {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, f s ≤ C) (s : S) :
    expect p next g n f s ≤ C := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)).trans (sum_p_const_le hp1 s _ hC)

lemma expect_comb (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) (hp : ∀ s u y, 0 ≤ p s u y) (g : S → U) (n m : ℕ) (k r β : ℝ)
    (hr : 0 ≤ r) (F : ℕ → S → ℝ) (s : S) :
    expect p next g n (fun s => k * ∑ t ∈ range m, β ^ t * F t s + r) s
      ≤ k * ∑ t ∈ range m, β ^ t * expect p next g n (F t) s + r := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    calc expect p next g (n+1) (fun s => k * ∑ t ∈ range m, β ^ t * F t s + r) s
        ≤ ∑ y, p s (g s) y * (k * ∑ t ∈ range m, β ^ t * expect p next g n (F t) (next s (g s) y) + r) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)
      _ = k * ∑ t ∈ range m, β ^ t * expect p next g (n+1) (F t) s + ∑ y, p s (g s) y * r := by
          simp only [expect, mul_add, sum_add_distrib]
          congr 1
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring
      _ ≤ _ := by linarith [sum_p_const_le (p := p) hp1 s (g s) hr]

/-- partial sums of the discounted cost -/
noncomputable def Jn (p : S → U → Y → ℝ) (next : S → U → Y → S) (c : S → U → ℝ) (β : ℝ) (g : S → U) (n : ℕ) (s : S) : ℝ :=
  ∑ t ∈ range n, β ^ t * expect p next g t (fun s' => c s' (g s')) s

lemma Jn_succ (c : S → U → ℝ) (β : ℝ) (g : S → U) (n : ℕ) (s : S) :
    Jn p next c β g (n+1) s = c s (g s) + β * ∑ y, p s (g s) y * Jn p next c β g n (next s (g s) y) := by
  unfold Jn
  rw [sum_range_succ']
  simp only [pow_zero, one_mul, expect, mul_sum]
  rw [add_comm, sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring

lemma summ (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β D : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) (g : S → U) (s : S) :
    Summable (fun t : ℕ => β ^ t * expect p next g t (fun s' => c s' (g s')) s) := by
  refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hβ0 _) (expect_nonneg hp g t (fun s => hc0 _ _) s))
    (fun t => mul_le_mul_of_nonneg_left (expect_le_const hp hp1 g t hD (fun s => hcD _ _) s) (pow_nonneg hβ0 _))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right D)

lemma Jn_le (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β D : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) (g : S → U) (n : ℕ) (s : S) :
    Jn p next c β g n s ≤ discounted p next c β g s :=
  (summ hp hp1 hβ0 hβ1 hc0 hcD hD g s).sum_le_tsum _
    (fun t _ => mul_nonneg (pow_nonneg hβ0 _) (expect_nonneg hp g t (fun s => hc0 _ _) s))

lemma J_le_Jn (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β D : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) (g : S → U) (n : ℕ) (s : S) :
    discounted p next c β g s ≤ Jn p next c β g n s + β ^ n * (D / (1 - β)) := by
  have hs := summ (next := next) hp hp1 hβ0 hβ1 hc0 hcD hD g s
  unfold discounted Jn
  rw [← hs.sum_add_tsum_nat_add n]
  refine add_le_add le_rfl ?_
  have h2 : Summable (fun t : ℕ => β ^ n * (β ^ t * D)) :=
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right D).mul_left _
  calc _ ≤ ∑' t : ℕ, β ^ n * (β ^ t * D) := by
        refine Summable.tsum_le_tsum (fun t => ?_) ((summable_nat_add_iff n).2 hs) h2
        rw [pow_add]
        have := mul_le_mul_of_nonneg_left (expect_le_const (next := next) hp hp1 g (t+n) hD (fun s => hcD s (g s)) s)
          (mul_nonneg (pow_nonneg hβ0 t) (pow_nonneg hβ0 n))
        linarith
    _ = _ := by rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; ring

lemma J_nonneg (hp : ∀ s u y, 0 ≤ p s u y) {c : S → U → ℝ} {β : ℝ} (hβ0 : 0 ≤ β)
    (hc0 : ∀ s u, 0 ≤ c s u) (g : S → U) (s : S) : 0 ≤ discounted p next c β g s :=
  tsum_nonneg fun t => mul_nonneg (pow_nonneg hβ0 _) (expect_nonneg hp g t (fun s => hc0 _ _) s)

lemma J_le (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β D : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) (g : S → U) (s : S) :
    discounted p next c β g s ≤ D / (1 - β) := by
  simpa [Jn] using J_le_Jn (next := next) hp hp1 hβ0 hβ1 hc0 hcD hD g 0 s

lemma J_eq (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β D : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) (g : S → U) (s : S) :
    discounted p next c β g s = c s (g s) + β * ∑ y, p s (g s) y * discounted p next c β g (next s (g s) y) := by
  have ht : ∀ s, Filter.Tendsto (fun n => Jn p next c β g n s) Filter.atTop (nhds (discounted p next c β g s)) :=
    fun s => (summ hp hp1 hβ0 hβ1 hc0 hcD hD g s).hasSum.tendsto_sum_nat
  have h1 := (Filter.tendsto_add_atTop_iff_nat 1).2 (ht s)
  have h2 : Filter.Tendsto (fun n => c s (g s) + β * ∑ y, p s (g s) y * Jn p next c β g n (next s (g s) y))
      Filter.atTop (nhds (c s (g s) + β * ∑ y, p s (g s) y * discounted p next c β g (next s (g s) y))) :=
    ((tendsto_finsetSum _ fun y _ => (ht _).const_mul _).const_mul _).const_add _
  refine tendsto_nhds_unique h1 (h2.congr fun n => (Jn_succ c β g n s).symm)

/-- worst-case expectation over all policies -/
noncomputable def W [Fintype U] [Nonempty U] (p : S → U → Y → ℝ) (next : S → U → Y → S) : ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | t + 1, f, s => univ.sup' univ_nonempty fun u => ∑ y, p s u y * W p next t f (next s u y)

variable [Fintype U] [Nonempty U]

lemma le_W_succ (t : ℕ) (f : S → ℝ) (s : S) (u : U) :
    ∑ y, p s u y * W p next t f (next s u y) ≤ W p next (t+1) f s :=
  le_sup' (f := fun u => ∑ y, p s u y * W p next t f (next s u y)) (mem_univ u)

lemma W_add (m n : ℕ) (f : S → ℝ) (s : S) : W p next (m+n) f s = W p next m (W p next n f) s := by
  induction m generalizing s with
  | zero => simp [W]
  | succ m ih => rw [Nat.succ_add]; simp only [W, ih]

lemma W_le_const (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) (n : ℕ)
    {f : S → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, f s ≤ C) (s : S) : W p next n f s ≤ C := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    refine sup'_le _ _ fun u _ => ?_
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)).trans (sum_p_const_le hp1 s _ hC)

lemma expect_le_W (hp : ∀ s u y, 0 ≤ p s u y) (g : S → U) (n : ℕ) (f : S → ℝ) (s : S) :
    expect p next g n f s ≤ W p next n f s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)).trans (le_W_succ n f s (g s))

noncomputable def Rn (p : S → U → Y → ℝ) (next : S → U → Y → S) (β : ℝ) (e : S → ℝ) (n : ℕ) (s : S) : ℝ :=
  ∑ t ∈ range n, β ^ t * W p next t e s

lemma Rn_succ {β : ℝ} (hβ0 : 0 ≤ β) (e : S → ℝ) (n : ℕ) (s : S) (u : U) :
    e s + β * ∑ y, p s u y * Rn p next β e n (next s u y) ≤ Rn p next β e (n+1) s := by
  unfold Rn
  rw [sum_range_succ', add_comm]
  refine add_le_add ?_ (by simp [W])
  calc β * ∑ y, p s u y * ∑ t ∈ range n, β ^ t * W p next t e (next s u y)
      = ∑ t ∈ range n, β ^ (t+1) * ∑ y, p s u y * W p next t e (next s u y) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun y _ => by ring
    _ ≤ _ := sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (le_W_succ t e s u) (pow_nonneg hβ0 _)

lemma dp_lower (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β K C : ℝ} (hβ0 : 0 ≤ β)
    (hK : 0 ≤ K) (hC : 0 ≤ C) {V e : S → ℝ} (g : S → U)
    (hV : ∀ s, V s ≤ c s (g s) + β * ∑ y, p s (g s) y * V (next s (g s) y) + K * e s) (hVC : ∀ s, V s ≤ C)
    (n : ℕ) (s : S) :
    V s ≤ Jn p next c β g n s + K * Rn p next β e n s + β ^ n * C := by
  induction n generalizing s with
  | zero => simpa [Jn, Rn] using hVC s
  | succ n ih =>
    have h1 : ∑ y, p s (g s) y * V (next s (g s) y) ≤ ∑ y, p s (g s) y * Jn p next c β g n (next s (g s) y)
        + K * ∑ y, p s (g s) y * Rn p next β e n (next s (g s) y) + β ^ n * C := by
      calc _ ≤ ∑ y, p s (g s) y * (Jn p next c β g n (next s (g s) y) + K * Rn p next β e n (next s (g s) y) + β ^ n * C) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)
        _ = ∑ y, p s (g s) y * Jn p next c β g n (next s (g s) y)
            + K * ∑ y, p s (g s) y * Rn p next β e n (next s (g s) y) + ∑ y, p s (g s) y * (β ^ n * C) := by
            simp only [mul_add, sum_add_distrib, mul_sum]
            congr 2
            exact sum_congr rfl fun y _ => by ring
        _ ≤ _ := by linarith [sum_p_const_le (p := p) hp1 s (g s) (mul_nonneg (pow_nonneg hβ0 n) hC)]
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0
    have h3 := mul_le_mul_of_nonneg_left (Rn_succ (p := p) (next := next) hβ0 e n s (g s)) hK
    rw [Jn_succ, pow_succ]
    nlinarith [hV s]

lemma dp_upper (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ} {β K C : ℝ} (hβ0 : 0 ≤ β)
    (hK : 0 ≤ K) (hC : 0 ≤ C) {V e : S → ℝ} (g : S → U)
    (hV : ∀ s, c s (g s) + β * ∑ y, p s (g s) y * V (next s (g s) y) ≤ V s + K * e s) (hVC : ∀ s, -C ≤ V s)
    (n : ℕ) (s : S) :
    Jn p next c β g n s ≤ V s + K * Rn p next β e n s + β ^ n * C := by
  induction n generalizing s with
  | zero => simp only [Jn, Rn, range_zero, sum_empty, mul_zero, pow_zero, one_mul]; linarith [hVC s]
  | succ n ih =>
    have h1 : ∑ y, p s (g s) y * Jn p next c β g n (next s (g s) y) ≤ ∑ y, p s (g s) y * V (next s (g s) y)
        + K * ∑ y, p s (g s) y * Rn p next β e n (next s (g s) y) + β ^ n * C := by
      calc _ ≤ ∑ y, p s (g s) y * (V (next s (g s) y) + K * Rn p next β e n (next s (g s) y) + β ^ n * C) :=
            sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih _) (hp _ _ _)
        _ = ∑ y, p s (g s) y * V (next s (g s) y)
            + K * ∑ y, p s (g s) y * Rn p next β e n (next s (g s) y) + ∑ y, p s (g s) y * (β ^ n * C) := by
            simp only [mul_add, sum_add_distrib, mul_sum]
            congr 2
            exact sum_congr rfl fun y _ => by ring
        _ ≤ _ := by linarith [sum_p_const_le (p := p) hp1 s (g s) (mul_nonneg (pow_nonneg hβ0 n) hC)]
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0
    have h3 := mul_le_mul_of_nonneg_left (Rn_succ (p := p) (next := next) hβ0 e n s (g s)) hK
    rw [Jn_succ, pow_succ]
    nlinarith [hV s]

lemma le_of_geom {a b C β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (h : ∀ n : ℕ, a ≤ b + β ^ n * C) : a ≤ b := by
  have ht : Filter.Tendsto (fun n : ℕ => b + β ^ n * C) Filter.atTop (nhds (b + 0 * C)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const C).const_add b
  simpa using ge_of_tendsto' ht h

lemma exists_bellman [Finite S] (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) (c : S → U → ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ V : S → ℝ, ∃ g : S → U, (∀ s u, V s ≤ c s u + β * ∑ y, p s u y * V (next s u y)) ∧
      ∀ s, V s = c s (g s) + β * ∑ y, p s (g s) y * V (next s (g s) y) := by
  classical
  have := Fintype.ofFinite S
  let B : (S → ℝ) → S → ℝ := fun V s => univ.inf' univ_nonempty fun u => c s u + β * ∑ y, p s u y * V (next s u y)
  have key : ∀ V V' : S → ℝ, ∀ s, B V s ≤ B V' s + β * dist V V' := by
    intro V V' s
    obtain ⟨u, -, hu⟩ := exists_mem_eq_inf' (univ_nonempty (α := U)) (fun u => c s u + β * ∑ y, p s u y * V' (next s u y))
    have h1 : B V s ≤ c s u + β * ∑ y, p s u y * V (next s u y) :=
      inf'_le (f := fun u => c s u + β * ∑ y, p s u y * V (next s u y)) (mem_univ u)
    have h2 : ∑ y, p s u y * V (next s u y) ≤ ∑ y, p s u y * V' (next s u y) + dist V V' := by
      calc _ ≤ ∑ y, p s u y * (V' (next s u y) + dist V V') := by
            refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp _ _ _)
            have := dist_le_pi_dist V V' (next s u y)
            rw [Real.dist_eq] at this
            linarith [(abs_le.1 this).2]
        _ = ∑ y, p s u y * V' (next s u y) + ∑ y, p s u y * dist V V' := by simp only [mul_add, sum_add_distrib]
        _ ≤ _ := by linarith [sum_p_const_le (p := p) hp1 s u (dist_nonneg (x := V) (y := V'))]
    have h3 := mul_le_mul_of_nonneg_left h2 hβ0
    have h4 : B V' s = c s u + β * ∑ y, p s u y * V' (next s u y) := hu
    rw [h4]; linarith
  have hB : ContractingWith ⟨β, hβ0⟩ B := by
    refine ⟨by exact_mod_cast hβ1, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
    refine (dist_pi_le_iff (mul_nonneg hβ0 dist_nonneg)).2 fun s => ?_
    rw [Real.dist_eq, abs_le]
    have h1 := key V V' s
    have h2 := key V' V s
    rw [dist_comm V' V] at h2
    change -(β * dist V V') ≤ _ ∧ _ ≤ β * dist V V'
    constructor <;> linarith
  have hfix : B (hB.fixedPoint B) = hB.fixedPoint B := hB.fixedPoint_isFixedPt
  set V := hB.fixedPoint B
  have hg : ∀ s, ∃ u, V s = c s u + β * ∑ y, p s u y * V (next s u y) := by
    intro s
    obtain ⟨u, -, hu⟩ := exists_mem_eq_inf' (univ_nonempty (α := U)) (fun u => c s u + β * ∑ y, p s u y * V (next s u y))
    exact ⟨u, by rw [← hu]; exact (congrFun hfix s).symm⟩
  choose g hg using hg
  refine ⟨V, g, fun s u => ?_, hg⟩
  have h1 : V s = B V s := (congrFun hfix s).symm
  rw [h1]
  exact inf'_le (f := fun u => c s u + β * ∑ y, p s u y * V (next s u y)) (mem_univ u)

lemma exists_opt [Finite S] (hp : ∀ s u y, 0 ≤ p s u y) (hp1 : ∀ s u, ∑ y, p s u y ≤ 1) {c : S → U → ℝ}
    {β D : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hc0 : ∀ s u, 0 ≤ c s u) (hcD : ∀ s u, c s u ≤ D) (hD : 0 ≤ D) :
    ∃ g : S → U, (∀ g' s, discounted p next c β g s ≤ discounted p next c β g' s) ∧
      ∀ s u, discounted p next c β g s ≤ c s u + β * ∑ y, p s u y * discounted p next c β g (next s u y) := by
  have := Fintype.ofFinite S
  obtain ⟨V, g, hle, heq⟩ := exists_bellman (next := next) hp hp1 c hβ0 hβ1
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |V s| ≤ C :=
    ⟨∑ s, |V s|, sum_nonneg fun _ _ => abs_nonneg _, fun s =>
      single_le_sum (f := fun s => |V s|) (fun _ _ => abs_nonneg _) (mem_univ s)⟩
  have low : ∀ g' s, V s ≤ discounted p next c β g' s := by
    intro g' s
    refine le_of_geom (C := C) hβ0 hβ1 fun n => ?_
    have := dp_lower (next := next) (e := fun _ => 0) hp hp1 hβ0 le_rfl hC0 g' (fun s => by simpa using hle s (g' s))
      (fun s => (abs_le.1 (hC s)).2) n s
    have h2 := Jn_le (next := next) hp hp1 hβ0 hβ1 hc0 hcD hD g' n s
    linarith
  have up : ∀ s, discounted p next c β g s ≤ V s := by
    intro s
    refine le_of_geom (C := C + D / (1 - β)) hβ0 hβ1 fun n => ?_
    have := dp_upper (next := next) (e := fun _ => 0) hp hp1 hβ0 le_rfl hC0 g (fun s => by simpa using (heq s).ge)
      (fun s => (abs_le.1 (hC s)).1) n s
    have h2 := J_le_Jn (next := next) hp hp1 hβ0 hβ1 hc0 hcD hD g n s
    linarith
  have hJV : discounted p next c β g = V := funext fun s => le_antisymm (up s) (low g s)
  refine ⟨g, fun g' s => (up s).trans (low g' s), ?_⟩
  rw [hJV]; exact hle

end Gen

/-! ### The Dobrushin contraction -/

lemma dob {α β : Type*} [Fintype α] [Fintype β] (K : α → β → ℝ) (hK : ∀ a, K a ∈ stdSimplex ℝ β) {δ : ℝ}
    (hδ : ∀ a a', δ ≤ ∑ b, min (K a b) (K a' b)) (v : α → ℝ) (hv : ∑ a, v a = 0) :
    ∑ b, |∑ a, K a b * v a| ≤ (1 - δ) * ∑ a, |v a| := by
  set s := ∑ a, max (v a) 0 with hs
  have hs' : ∑ a, max (-v a) 0 = s := by
    have : ∑ a, (max (v a) 0 - max (-v a) 0) = 0 := by
      refine Eq.trans (sum_congr rfl fun a _ => ?_) hv
      rcases le_total (v a) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [sum_sub_distrib] at this; linarith
  have habs : ∑ a, |v a| = 2 * s := by
    have : ∑ a, |v a| = ∑ a, (max (v a) 0 + max (-v a) 0) :=
      sum_congr rfl fun a _ => by
        rcases le_total (v a) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    rw [this, sum_add_distrib, hs', ← hs]; ring
  have hs0 : 0 ≤ s := sum_nonneg fun a _ => le_max_right _ _
  rcases hs0.eq_or_lt with h0 | hpos
  · have hz : ∀ a, v a = 0 := by
      have h1 : ∑ a, |v a| = 0 := by rw [habs, ← h0]; ring
      intro a
      exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg (fun a _ => abs_nonneg (v a))).1 h1 a (mem_univ a))
    simp [hz]
  have hrow : ∀ a a', ∑ b, |K a b - K a' b| ≤ 2 * (1 - δ) := by
    intro a a'
    have h1 : ∑ b, |K a b - K a' b| = ∑ b, (K a b + K a' b - 2 * min (K a b) (K a' b)) :=
      sum_congr rfl fun b _ => by
        rcases le_total (K a b) (K a' b) with h | h
        · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
    rw [h1, sum_sub_distrib, sum_add_distrib, (hK a).2, (hK a').2, ← mul_sum]
    linarith [hδ a a']
  have hid : ∀ b, s * ∑ a, K a b * v a = ∑ a, ∑ a', max (v a) 0 * max (-v a') 0 * (K a b - K a' b) := by
    intro b
    have h1 : ∑ a, ∑ a', max (v a) 0 * max (-v a') 0 * (K a b - K a' b)
        = (∑ a, max (v a) 0 * K a b) * ∑ a', max (-v a') 0 - (∑ a, max (v a) 0) * ∑ a', max (-v a') 0 * K a' b := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun a' _ => by ring
    rw [h1, hs', ← hs, mul_comm _ s, ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rcases le_total (v a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hmain : s * ∑ b, |∑ a, K a b * v a| ≤ s * ((1 - δ) * ∑ a, |v a|) := by
    calc s * ∑ b, |∑ a, K a b * v a| = ∑ b, |s * ∑ a, K a b * v a| := by
          rw [mul_sum]; exact sum_congr rfl fun b _ => by rw [abs_mul, abs_of_pos hpos]
      _ ≤ ∑ b, ∑ a, ∑ a', max (v a) 0 * max (-v a') 0 * |K a b - K a' b| := by
          refine sum_le_sum fun b _ => ?_
          rw [hid b]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun a' _ => ?_))
          rw [abs_mul, abs_of_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))]
      _ = ∑ a, ∑ a', max (v a) 0 * max (-v a') 0 * ∑ b, |K a b - K a' b| := by
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun a' _ => by rw [mul_sum]
      _ ≤ ∑ a, ∑ a', max (v a) 0 * max (-v a') 0 * (2 * (1 - δ)) :=
          sum_le_sum fun a _ => sum_le_sum fun a' _ =>
            mul_le_mul_of_nonneg_left (hrow a a') (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = s * ((1 - δ) * ∑ a, |v a|) := by
          simp only [← sum_mul]
          rw [← sum_mul_sum, hs', ← hs, habs]; ring
  exact le_of_mul_le_mul_left hmain hpos

lemma dobrushin_le {α β : Type*} [Finite α] [Fintype β] (K : Matrix α β ℝ) (a a' : α) :
    dobrushin K ≤ ∑ b, min (K a b) (K a' b) :=
  ciInf_le (Set.finite_range _).bddBelow (a, a')

lemma dobrushin_le_one {α β : Type*} [Finite α] [Nonempty α] [Fintype β] (K : Matrix α β ℝ) (hK : IsKernel K) :
    dobrushin K ≤ 1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine (dobrushin_le K a a).trans ?_
  simp [(hK a).2]

section Coding
variable {X M Y A : Type*} [Fintype X] [Fintype M] [Fintype Y] [Fintype A] [Nonempty X] [Nonempty M] [Nonempty A]
  {T : Matrix X X ℝ} {O : Matrix M Y ℝ}

/-- probability vector or zero -/
def Good (π : X → ℝ) : Prop := (∀ x, 0 ≤ π x) ∧ (∑ x, π x = 1 ∨ π = 0)

lemma Good.sum_le {π : X → ℝ} (h : Good π) : ∑ x, π x ≤ 1 := by
  rcases h.2 with h | h
  · exact h.le
  · simp [h]

lemma outProb_nonneg (hO : IsKernel O) {π : X → ℝ} (h : ∀ x, 0 ≤ π x) (Q : X → M) (y : Y) : 0 ≤ outProb O π Q y :=
  sum_nonneg fun x _ => mul_nonneg ((hO _).1 _) (h x)

lemma sum_outProb (hO : IsKernel O) (π : X → ℝ) (Q : X → M) : ∑ y, outProb O π Q y = ∑ x, π x := by
  unfold outProb
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_mul, (hO _).2, one_mul]

lemma update_zero {π : X → ℝ} {Q : X → M} {y : Y} (h : outProb O π Q y = 0) : update T O π Q y = 0 := by
  funext x'; simp [update, h]

lemma sum_update (hT : IsKernel T) {π : X → ℝ} {Q : X → M} {y : Y} (h : outProb O π Q y ≠ 0) :
    ∑ x', update T O π Q y x' = 1 := by
  unfold update
  rw [sum_comm]
  simp only [← sum_mul, (hT _).2, one_mul, ← sum_div]
  exact div_self h

lemma good_update (hT : IsKernel T) (hO : IsKernel O) {π : X → ℝ} (h : ∀ x, 0 ≤ π x) (Q : X → M) (y : Y) :
    Good (update T O π Q y) := by
  refine ⟨fun x' => sum_nonneg fun x _ => mul_nonneg ((hT _).1 _)
    (div_nonneg (mul_nonneg ((hO _).1 _) (h x)) (outProb_nonneg hO h Q y)), ?_⟩
  by_cases h0 : outProb O π Q y = 0
  · exact Or.inr (update_zero h0)
  · exact Or.inl (sum_update hT h0)

lemma good_belief (hT : IsKernel T) (hO : IsKernel O) {μ : X → ℝ} (hμ : μ ∈ stdSimplex ℝ X)
    (h : List (Y × (X → M))) : Good (belief T O μ h) := by
  induction h with
  | nil => exact ⟨hμ.1, Or.inl hμ.2⟩
  | cons e h ih => exact good_update hT hO ih.1 _ _

lemma contr_y (hT : IsKernel T) (hO : IsKernel O) {π ν : X → ℝ} (hπ : ∀ x, 0 ≤ π x) (hν : ∀ x, 0 ≤ ν x)
    (Q : X → M) (y : Y) (hp : outProb O π Q y ≠ 0) (hq : outProb O ν Q y ≠ 0) :
    outProb O π Q y * ∑ x', |update T O π Q y x' - update T O ν Q y x'|
      ≤ (1 - dobrushin T) * (∑ x, O (Q x) y * |π x - ν x| + |∑ x, O (Q x) y * (π x - ν x)|) := by
  set P := outProb O π Q y with hP
  set R := outProb O ν Q y with hR
  have hP0 : 0 < P := lt_of_le_of_ne (outProb_nonneg hO hπ Q y) hp.symm
  have hR0 : 0 < R := lt_of_le_of_ne (outProb_nonneg hO hν Q y) hq.symm
  let u : X → ℝ := fun x => O (Q x) y * π x / P - O (Q x) y * ν x / R
  have hu : ∑ x, u x = 0 := by
    simp only [u, sum_sub_distrib, ← sum_div]
    change P / P - R / R = 0
    rw [div_self hp, div_self hq, sub_self]
  have h1 := dob T hT (dobrushin_le T) u hu
  have h2 : ∀ x', update T O π Q y x' - update T O ν Q y x' = ∑ x, T x x' * u x := by
    intro x'
    simp only [update, u, mul_sub, sum_sub_distrib, ← hP, ← hR]
  simp only [h2]
  have h3 : P * ∑ x, |u x| ≤ ∑ x, O (Q x) y * |π x - ν x| + |∑ x, O (Q x) y * (π x - ν x)| := by
    have h4 : ∑ x, O (Q x) y * (π x - ν x) = P - R := by
      simp only [mul_sub, sum_sub_distrib]; rfl
    have h5 : |P - R| = ∑ x, |P / R - 1| * (O (Q x) y * ν x) := by
      rw [← mul_sum]
      change _ = |P / R - 1| * R
      rw [← abs_of_pos hR0, ← abs_mul, abs_of_pos hR0]
      congr 1; field_simp
    rw [h4, h5, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have h6 : P * |u x| = |O (Q x) y * (π x - ν x) - (P / R - 1) * (O (Q x) y * ν x)| := by
      rw [← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0]
      congr 1; simp only [u]; field_simp; ring
    rw [h6]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ((hO (Q x)).1 y), abs_of_nonneg (mul_nonneg ((hO (Q x)).1 y) (hν x))]
  have hδ : 0 ≤ 1 - dobrushin T := by linarith [dobrushin_le_one T hT]
  calc P * ∑ x', |∑ x, T x x' * u x| ≤ P * ((1 - dobrushin T) * ∑ x, |u x|) := mul_le_mul_of_nonneg_left h1 hP0.le
    _ = (1 - dobrushin T) * (P * ∑ x, |u x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hδ

lemma outProb_pos_of_ac (hO : IsKernel O) {π ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (hac : ∀ x, ν x = 0 → π x = 0) (Q : X → M) (y : Y) (hp : outProb O π Q y ≠ 0) : outProb O ν Q y ≠ 0 := by
  intro h
  apply hp
  have h1 := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg ((hO (Q x)).1 y) (hν x))).1 h
  refine sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.1 (h1 x hx) with h2 | h2
  · rw [h2, zero_mul]
  · rw [hac x h2, mul_zero]

lemma ac_update (hT : IsKernel T) (hO : IsKernel O) {π ν : X → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (hac : ∀ x, ν x = 0 → π x = 0) (Q : X → M) (y : Y) (hq : outProb O ν Q y ≠ 0) (x' : X)
    (h : update T O ν Q y x' = 0) : update T O π Q y x' = 0 := by
  have h1 := (sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg ((hT x).1 x')
    (div_nonneg (mul_nonneg ((hO (Q x)).1 y) (hν x)) (outProb_nonneg hO hν Q y)))).1 h
  refine sum_eq_zero fun x hx => ?_
  rcases mul_eq_zero.1 (h1 x hx) with h2 | h2
  · rw [h2, zero_mul]
  · rcases mul_eq_zero.1 ((div_eq_zero_iff.1 h2).resolve_right hq) with h3 | h3
    · rw [h3]; simp
    · rw [hac x h3]; simp

lemma alpha_nonneg (hT : IsKernel T) (hO : IsKernel O) : 0 ≤ (1 - dobrushin T) * (2 - dobrushin O) :=
  mul_nonneg (by linarith [dobrushin_le_one T hT]) (by linarith [dobrushin_le_one O hO])

/-- one step of the predictor recursion contracts in expectation (Theorem III.5) -/
lemma step_contr (hT : IsKernel T) (hO : IsKernel O) {π ν : X → ℝ} (hπ : Good π) (hν : ν ∈ stdSimplex ℝ X)
    (hac : ∀ x, ν x = 0 → π x = 0) (Q : X → M) :
    ∑ y, outProb O π Q y * ∑ x', |update T O π Q y x' - update T O ν Q y x'|
      ≤ (1 - dobrushin T) * (2 - dobrushin O) * ∑ x, |π x - ν x| := by
  have hδ : 0 ≤ 1 - dobrushin T := by linarith [dobrushin_le_one T hT]
  rcases hπ.2 with hs | hz
  · have h1 : ∀ y, outProb O π Q y * ∑ x', |update T O π Q y x' - update T O ν Q y x'|
        ≤ (1 - dobrushin T) * (∑ x, O (Q x) y * |π x - ν x| + |∑ x, O (Q x) y * (π x - ν x)|) := by
      intro y
      by_cases hp : outProb O π Q y = 0
      · rw [hp, zero_mul]
        exact mul_nonneg hδ (add_nonneg (sum_nonneg fun x _ => mul_nonneg ((hO (Q x)).1 y) (abs_nonneg _)) (abs_nonneg _))
      · exact contr_y hT hO hπ.1 hν.1 Q y hp (outProb_pos_of_ac hO hν.1 hac Q y hp)
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← mul_sum, sum_add_distrib, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hδ
    have h2 : ∑ y, ∑ x, O (Q x) y * |π x - ν x| = ∑ x, |π x - ν x| := sum_outProb hO (fun x => |π x - ν x|) Q
    have h3 := dob (fun x => O (Q x)) (fun x => hO (Q x)) (fun a a' => dobrushin_le O (Q a) (Q a'))
      (fun x => π x - ν x) (by rw [sum_sub_distrib, hs, hν.2, sub_self])
    rw [h2]; linarith
  · have : ∀ y, outProb O π Q y = 0 := fun y => by simp [outProb, hz]
    simp only [this, zero_mul, sum_const_zero]
    exact mul_nonneg (alpha_nonneg hT hO) (sum_nonneg fun _ _ => abs_nonneg _)

lemma belief_append (μ : X → ℝ) (l h : List (Y × (X → M))) :
    belief T O μ (l ++ h) = belief T O (belief T O μ h) l := by
  simp [belief, List.foldr_append]

lemma W_contr [DecidableEq X] (hT : IsKernel T) (hO : IsKernel O) {μ : X → ℝ} (hμ : μ ∈ stdSimplex ℝ X) (n : ℕ)
    (h : List (Y × (X → M))) (ν : X → ℝ) (f : List (Y × (X → M)) → ℝ) (hν : ν ∈ stdSimplex ℝ X)
    (hac : ∀ x, ν x = 0 → belief T O μ h x = 0)
    (hf : ∀ l : List (Y × (X → M)), l.length = n → f (l ++ h) ≤ ∑ x, |belief T O μ (l ++ h) x - belief T O ν l x|) :
    W (fun h Q y => outProb O (belief T O μ h) Q y) (fun h Q y => (y, Q) :: h) n f h
      ≤ ((1 - dobrushin T) * (2 - dobrushin O)) ^ n * ∑ x, |belief T O μ h x - ν x| := by
  induction n generalizing h ν with
  | zero => simpa [W, belief] using hf [] rfl
  | succ n ih =>
    refine sup'_le _ _ fun Q _ => ?_
    have hg := good_belief hT hO hμ h
    have h1 : ∀ y, outProb O (belief T O μ h) Q y *
        W (fun h Q y => outProb O (belief T O μ h) Q y) (fun h Q y => (y, Q) :: h) n f ((y, Q) :: h)
        ≤ ((1 - dobrushin T) * (2 - dobrushin O)) ^ n * (outProb O (belief T O μ h) Q y *
          ∑ x, |update T O (belief T O μ h) Q y x - update T O ν Q y x|) := by
      intro y
      by_cases hp : outProb O (belief T O μ h) Q y = 0
      · simp [hp]
      · have hq := outProb_pos_of_ac hO hν.1 hac Q y hp
        have h2 := ih ((y, Q) :: h) (update T O ν Q y)
          ⟨(good_update hT hO hν.1 Q y).1, sum_update hT hq⟩ (ac_update hT hO hν.1 hac Q y hq) (by
            intro l hl
            have h3 := hf (l ++ [(y, Q)]) (by simp [hl])
            rw [belief_append ν l [(y, Q)]] at h3
            simpa [belief] using h3)
        have h3 := mul_le_mul_of_nonneg_left h2 (outProb_nonneg hO hg.1 Q y)
        refine h3.trans (le_of_eq ?_)
        simp only [belief, List.foldr_cons]
        ring
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [← mul_sum, pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_contr hT hO hg hν hac Q) (pow_nonneg (alpha_nonneg hT hO) n)

lemma zeta_pos [DecidableEq X] {ζ : X → ℝ} (hT : IsKernel T) (hirr : ∀ x x', ∃ n : ℕ, 0 < (T ^ n) x x') (hζ : ζ ∈ stdSimplex ℝ X)
    (hinv : Matrix.vecMul ζ T = ζ) (x' : X) : 0 < ζ x' := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < ζ x := by
    by_contra hcon
    push Not at hcon
    have : ∑ x, ζ x ≤ 0 := sum_nonpos fun x _ => hcon x
    linarith [hζ.2]
  have hpow : ∀ n : ℕ, Matrix.vecMul ζ (T ^ n) = ζ ∧ ∀ a b, 0 ≤ (T ^ n) a b := by
    intro n
    induction n with
    | zero => exact ⟨by simp, fun a b => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ, ← Matrix.vecMul_vecMul, ih.1, hinv], fun a b => ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun c _ => mul_nonneg (ih.2 a c) ((hT c).1 b)
  obtain ⟨n, hn⟩ := hirr x x'
  have h1 := congrFun (hpow n).1 x'
  rw [← h1]
  change 0 < ∑ a, ζ a * (T ^ n) a x'
  exact sum_pos' (fun a _ => mul_nonneg (hζ.1 a) ((hpow n).2 a x')) ⟨x, mem_univ x, mul_pos hx hn⟩

/-! ### Costs -/

lemma ciInf_le_add {f f' : A → ℝ} {r : ℝ} (h : ∀ a, f a ≤ f' a + r) : ⨅ a, f a ≤ (⨅ a, f' a) + r := by
  have : (⨅ a, f a) - r ≤ ⨅ a, f' a :=
    le_ciInf fun a => by linarith [ciInf_le (Set.finite_range f).bddBelow a, h a]
  linarith

lemma d_le (d : X → A → ℝ) (x : X) (a : A) : d x a ≤ ⨆ p : X × A, d p.1 p.2 :=
  le_ciSup (f := fun p : X × A => d p.1 p.2) (Set.finite_range _).bddAbove (x, a)

lemma cost_diff (hO : IsKernel O) {d : X → A → ℝ} (hd : ∀ x a, 0 ≤ d x a) (π π' : X → ℝ) (Q : X → M) :
    stageCost O d π Q ≤ stageCost O d π' Q + (⨆ p : X × A, d p.1 p.2) * ∑ x, |π x - π' x| := by
  have h1 : ∑ x, |π x - π' x| = ∑ y, ∑ x, O (Q x) y * |π x - π' x| := (sum_outProb hO (fun x => |π x - π' x|) Q).symm
  unfold stageCost
  rw [h1, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ciInf_le_add fun a => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h2 : d x a * O (Q x) y * (π x - π' x) ≤ (⨆ p : X × A, d p.1 p.2) * (O (Q x) y * |π x - π' x|) := by
    rw [mul_assoc]
    have hO0 := (hO (Q x)).1 y
    calc d x a * (O (Q x) y * (π x - π' x)) ≤ d x a * (O (Q x) y * |π x - π' x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hO0) (hd x a)
      _ ≤ _ := mul_le_mul_of_nonneg_right (d_le d x a) (mul_nonneg hO0 (abs_nonneg _))
  linarith

lemma cost_nonneg (hO : IsKernel O) {d : X → A → ℝ} (hd : ∀ x a, 0 ≤ d x a) {π : X → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (Q : X → M) : 0 ≤ stageCost O d π Q :=
  sum_nonneg fun y _ => le_ciInf fun a => sum_nonneg fun x _ =>
    mul_nonneg (mul_nonneg (hd x a) ((hO (Q x)).1 y)) (hπ x)

lemma D_nonneg {d : X → A → ℝ} (hd : ∀ x a, 0 ≤ d x a) : 0 ≤ ⨆ p : X × A, d p.1 p.2 :=
  (hd (Classical.arbitrary X) (Classical.arbitrary A)).trans (d_le d _ _)

lemma cost_le (hO : IsKernel O) {d : X → A → ℝ} (hd : ∀ x a, 0 ≤ d x a) {π : X → ℝ} (hπ : Good π)
    (Q : X → M) : stageCost O d π Q ≤ ⨆ p : X × A, d p.1 p.2 := by
  have h1 := cost_diff hO hd π 0 Q
  have h2 : stageCost O d (0 : X → ℝ) Q = 0 := by simp [stageCost]
  have h3 : ∑ x, |π x - (0 : X → ℝ) x| ≤ 1 := by
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) hπ.sum_le
    rw [Pi.zero_apply, sub_zero, abs_of_nonneg (hπ.1 x)]
  nlinarith [D_nonneg hd]

lemma prob_diff (hO : IsKernel O) (π π' : X → ℝ) (Q : X → M) (v : Y → ℝ) {C : ℝ} (hv : ∀ y, |v y| ≤ C) :
    ∑ y, outProb O π Q y * v y ≤ ∑ y, outProb O π' Q y * v y + C * ∑ x, |π x - π' x| := by
  have h1 : ∑ x, |π x - π' x| = ∑ y, ∑ x, O (Q x) y * |π x - π' x| := (sum_outProb hO (fun x => |π x - π' x|) Q).symm
  rw [h1, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold outProb
  rw [sum_mul, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h2 : O (Q x) y * ((π x - π' x) * v y) ≤ O (Q x) y * (|π x - π' x| * C) := by
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) ((hO (Q x)).1 y)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)
  linarith

lemma takeD_cons (N : ℕ) {α : Type*} (e : α) (h : List α) (a : α) :
    (e :: h).takeD N a = (e :: h.takeD N a).take N := by
  have key : ∀ (n : ℕ) (h : List α), (h.takeD (n+1) a).take n = h.takeD n a := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [List.takeD, List.take_succ_cons, ih]
      rfl
  cases N with
  | zero => simp
  | succ n =>
    rw [List.take_succ_cons, key]
    rfl

end Coding

section Final
variable {X M Y A : Type*} [Fintype X] [DecidableEq X] [Fintype M] [Fintype Y] [Fintype A] [Nonempty X] [Nonempty M]
  [Nonempty Y] [Nonempty A] {T : Matrix X X ℝ} {O : Matrix M Y ℝ} {d : X → A → ℝ} {β : ℝ} {ζ μ : X → ℝ}

lemma window_finite (N : ℕ) : Finite (Window X M Y N) := by
  classical
  exact (List.finite_length_eq (Y × (X → M)) N).to_subtype

/-- one-step probabilities of the model with prior `μ`, on histories -/
lemma hp0 (hT : IsKernel T) (hO : IsKernel O) (hμ : μ ∈ stdSimplex ℝ X) (h : List (Y × (X → M))) (Q : X → M) (y : Y) :
    0 ≤ outProb O (belief T O μ h) Q y := outProb_nonneg hO (good_belief hT hO hμ h).1 Q y

lemma hp1 (hT : IsKernel T) (hO : IsKernel O) (hμ : μ ∈ stdSimplex ℝ X) (h : List (Y × (X → M))) (Q : X → M) :
    ∑ y, outProb O (belief T O μ h) Q y ≤ 1 := by
  rw [sum_outProb hO]; exact (good_belief hT hO hμ h).sum_le

lemma window_opt (N : ℕ) (hT : IsKernel T) (hO : IsKernel O) (hd : ∀ x a, 0 ≤ d x a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hζ : ζ ∈ stdSimplex ℝ X) :
    ∃ g : Window X M Y N → (X → M), IsWindowOptimal T O d β ζ g ∧
      ∀ i Q, windowCost T O d β ζ g i ≤ stageCost O d (belief T O ζ i.1) Q
        + β * ∑ y, outProb O (belief T O ζ i.1) Q y * windowCost T O d β ζ g (slide i (y, Q)) := by
  have := window_finite (X := X) (M := M) (Y := Y) N
  exact exists_opt (S := Window X M Y N) (next := fun i Q y => slide i (y, Q))
    (p := fun i Q y => outProb O (belief T O ζ i.1) Q y) (c := fun i Q => stageCost O d (belief T O ζ i.1) Q)
    (fun i Q y => hp0 hT hO hζ i.1 Q y) (fun i Q => hp1 hT hO hζ i.1 Q) hβ0 hβ1
    (fun i Q => cost_nonneg hO hd (good_belief hT hO hζ i.1).1 Q)
    (fun i Q => cost_le hO hd (good_belief hT hO hζ i.1) Q) (D_nonneg hd)

/-- distance between the true predictor and the one computed from the window -/
noncomputable def err (T : Matrix X X ℝ) (O : Matrix M Y ℝ) (ζ μ : X → ℝ) (N : ℕ) (h : List (Y × (X → M))) : ℝ :=
  ∑ x, |belief T O μ h x - belief T O ζ (h.takeD N (Classical.arbitrary _)) x|

lemma err_bound (N t : ℕ) (hT : IsKernel T) (hO : IsKernel O) (hζ : ζ ∈ stdSimplex ℝ X) (hpos : ∀ x, 0 < ζ x)
    (hμ : μ ∈ stdSimplex ℝ X) (γ : List (Y × (X → M)) → (X → M)) :
    histExpect T O μ γ N (W (fun h Q y => outProb O (belief T O μ h) Q y) (fun h Q y => (y, Q) :: h) t (err T O ζ μ N))
      ≤ 2 * ((1 - dobrushin T) * (2 - dobrushin O)) ^ N := by
  unfold histExpect
  refine (expect_le_W (fun h Q y => hp0 hT hO hμ h Q y) γ N _ []).trans ?_
  rw [← W_add, Nat.add_comm, W_add]
  have hα := pow_nonneg (alpha_nonneg hT hO) N
  refine W_le_const (fun h Q y => hp0 hT hO hμ h Q y) (fun h Q => hp1 hT hO hμ h Q) t (by positivity) (fun h => ?_) _
  refine (W_contr hT hO hμ N h ζ _ hζ (fun x hx => absurd hx (hpos x).ne') (fun l hl => ?_)).trans ?_
  · unfold err
    rw [List.takeD_left' hl]
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hα
    have hg := good_belief hT hO hμ h
    calc ∑ x, |belief T O μ h x - ζ x| ≤ ∑ x, (belief T O μ h x + ζ x) :=
          sum_le_sum fun x _ => (abs_sub _ _).trans (by rw [abs_of_nonneg (hg.1 x), abs_of_nonneg (hζ.1 x)])
      _ ≤ 2 := by rw [sum_add_distrib, hζ.2]; linarith [hg.sum_le]

lemma bound (N : ℕ) (hT : IsKernel T) (hO : IsKernel O) (hd : ∀ x a, 0 ≤ d x a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hζ : ζ ∈ stdSimplex ℝ X) (hpos : ∀ x, 0 < ζ x) (g : Window X M Y N → (X → M)) (hg : IsWindowOptimal T O d β ζ g)
    (hμ : μ ∈ stdSimplex ℝ X) (γ : List (Y × (X → M)) → (X → M)) :
    histExpect T O μ γ N (fun h => |trueCost T O d β μ (extend g) h - optCost T O d β μ h|)
      ≤ 4 * (⨆ p : X × A, d p.1 p.2) / (1 - β) ^ 2 * ((1 - dobrushin T) * (2 - dobrushin O)) ^ N := by
  set D := ⨆ p : X × A, d p.1 p.2 with hDdef
  have hD : 0 ≤ D := D_nonneg hd
  have h1β : 0 < 1 - β := by linarith
  set C := D / (1 - β) with hCdef
  have hC : 0 ≤ C := div_nonneg hD h1β.le
  have hDC : D + β * C = C := by rw [hCdef]; field_simp; ring
  have hpζ0 := fun (i : Window X M Y N) Q y => hp0 hT hO hζ i.1 Q y
  have hpζ1 := fun (i : Window X M Y N) Q => hp1 hT hO hζ i.1 Q
  have hcζ0 := fun (i : Window X M Y N) Q => cost_nonneg hO hd (good_belief hT hO hζ i.1).1 Q
  have hcζD := fun (i : Window X M Y N) Q => cost_le hO hd (good_belief hT hO hζ i.1) Q
  have hpμ0 := fun (h : List (Y × (X → M))) Q y => hp0 hT hO hμ h Q y
  have hpμ1 := fun (h : List (Y × (X → M))) Q => hp1 hT hO hμ h Q
  have hcμ0 := fun (h : List (Y × (X → M))) Q => cost_nonneg hO hd (good_belief hT hO hμ h).1 Q
  have hcμD := fun (h : List (Y × (X → M))) Q => cost_le hO hd (good_belief hT hO hμ h) Q
  set V := windowCost T O d β ζ g with hVdef
  have hV0 : ∀ i, 0 ≤ V i := fun i => J_nonneg hpζ0 hβ0 hcζ0 g i
  have hVC : ∀ i, V i ≤ C := fun i => J_le hpζ0 hpζ1 hβ0 hβ1 hcζ0 hcζD hD g i
  have hVeq : ∀ i, V i = stageCost O d (belief T O ζ i.1) (g i)
      + β * ∑ y, outProb O (belief T O ζ i.1) (g i) y * V (slide i (y, g i)) :=
    fun i => J_eq (next := fun (i : Window X M Y N) Q y => slide i (y, Q)) hpζ0 hpζ1 hβ0 hβ1 hcζ0 hcζD hD g i
  have hVle : ∀ i Q, V i ≤ stageCost O d (belief T O ζ i.1) Q
      + β * ∑ y, outProb O (belief T O ζ i.1) Q y * V (slide i (y, Q)) := by
    obtain ⟨g₀, hg₀, hb⟩ := window_opt (d := d) (β := β) N hT hO hd hβ0 hβ1 hζ
    have : V = windowCost T O d β ζ g₀ := funext fun i => le_antisymm (hg g₀ i) (hg₀ g i)
    rw [this]; exact hb
  let win : List (Y × (X → M)) → Window X M Y N := fun h => ⟨h.takeD N (Classical.arbitrary _), List.takeD_length _ _ _⟩
  have hwin : ∀ h y Q, win ((y, Q) :: h) = slide (win h) (y, Q) := fun h y Q => Subtype.ext (takeD_cons N _ h _)
  have habs : ∀ i, |V i| ≤ C := fun i => by rw [abs_of_nonneg (hV0 i)]; exact hVC i
  have hlow : ∀ h Q, V (win h) ≤ stageCost O d (belief T O μ h) Q
      + β * ∑ y, outProb O (belief T O μ h) Q y * V (win ((y, Q) :: h)) + C * err T O ζ μ N h := by
    intro h Q
    have h1 := hVle (win h) Q
    have h2 := cost_diff hO hd (belief T O ζ (win h).1) (belief T O μ h) Q
    have h3 := prob_diff hO (belief T O ζ (win h).1) (belief T O μ h) Q (fun y => V (slide (win h) (y, Q)))
      (fun y => habs _)
    have h4 : ∑ x, |belief T O ζ (win h).1 x - belief T O μ h x| = err T O ζ μ N h :=
      sum_congr rfl fun x _ => abs_sub_comm _ _
    rw [h4] at h2 h3
    simp only [hwin]
    have h5 := mul_le_mul_of_nonneg_left h3 hβ0
    have h6 : C * err T O ζ μ N h = D * err T O ζ μ N h + β * (C * err T O ζ μ N h) := by
      rw [← mul_assoc, ← add_mul, hDC]
    linarith
  have hup : ∀ h, stageCost O d (belief T O μ h) (extend g h)
      + β * ∑ y, outProb O (belief T O μ h) (extend g h) y * V (win ((y, extend g h) :: h))
      ≤ V (win h) + C * err T O ζ μ N h := by
    intro h
    have h1 := hVeq (win h)
    have h2 := cost_diff hO hd (belief T O μ h) (belief T O ζ (win h).1) (g (win h))
    have h3 := prob_diff hO (belief T O μ h) (belief T O ζ (win h).1) (g (win h))
      (fun y => V (slide (win h) (y, g (win h)))) (fun y => habs _)
    have h4 : ∑ x, |belief T O μ h x - belief T O ζ (win h).1 x| = err T O ζ μ N h := rfl
    rw [h4] at h2 h3
    have he : extend g h = g (win h) := rfl
    simp only [hwin, he]
    have h5 := mul_le_mul_of_nonneg_left h3 hβ0
    have h6 : C * err T O ζ μ N h = D * err T O ζ μ N h + β * (C * err T O ζ μ N h) := by
      rw [← mul_assoc, ← add_mul, hDC]
    linarith
  set p : List (Y × (X → M)) → (X → M) → Y → ℝ := fun h Q y => outProb O (belief T O μ h) Q y with hpdef
  set nx : List (Y × (X → M)) → (X → M) → Y → List (Y × (X → M)) := fun h Q y => (y, Q) :: h with hnx
  have hdiff : ∀ n h, |trueCost T O d β μ (extend g) h - optCost T O d β μ h|
      ≤ 2 * C * ∑ t ∈ range n, β ^ t * W p nx t (err T O ζ μ N) h + β ^ n * (3 * C) := by
    intro n h
    have hbdd : BddBelow (Set.range fun γ : List (Y × (X → M)) → (X → M) => trueCost T O d β μ γ h) :=
      ⟨0, by rintro _ ⟨γ', rfl⟩; exact J_nonneg hpμ0 hβ0 hcμ0 γ' h⟩
    have h1 : optCost T O d β μ h ≤ trueCost T O d β μ (extend g) h := ciInf_le hbdd (extend g)
    have h2 : V (win h) - C * Rn p nx β (err T O ζ μ N) n h - β ^ n * C ≤ optCost T O d β μ h := by
      refine le_ciInf fun γ' => ?_
      have h3 := dp_lower (p := p) (next := nx) (V := fun h => V (win h)) (e := err T O ζ μ N)
        (c := fun h Q => stageCost O d (belief T O μ h) Q) hpμ0 hpμ1 hβ0 hC hC γ'
        (fun h => hlow h (γ' h)) (fun h => hVC (win h)) n h
      have h4 : Jn p nx (fun h Q => stageCost O d (belief T O μ h) Q) β γ' n h ≤ trueCost T O d β μ γ' h :=
        Jn_le hpμ0 hpμ1 hβ0 hβ1 hcμ0 hcμD hD γ' n h
      linarith
    have h3 := dp_upper (p := p) (next := nx) (V := fun h => V (win h)) (e := err T O ζ μ N)
      (c := fun h Q => stageCost O d (belief T O μ h) Q) hpμ0 hpμ1 hβ0 hC hC (extend g) hup
      (fun h => by linarith [hV0 (win h)]) n h
    have h4 : trueCost T O d β μ (extend g) h
        ≤ Jn p nx (fun h Q => stageCost O d (belief T O μ h) Q) β (extend g) n h + β ^ n * C :=
      J_le_Jn hpμ0 hpμ1 hβ0 hβ1 hcμ0 hcμD hD (extend g) n h
    rw [abs_of_nonneg (by linarith)]
    have h5 : Rn p nx β (err T O ζ μ N) n h = ∑ t ∈ range n, β ^ t * W p nx t (err T O ζ μ N) h := rfl
    rw [← h5]
    linarith
  set α := (1 - dobrushin T) * (2 - dobrushin O) with hα
  have hα0 : 0 ≤ α ^ N := pow_nonneg (alpha_nonneg hT hO) N
  refine le_of_geom (C := 3 * C) hβ0 hβ1 fun n => ?_
  calc histExpect T O μ γ N (fun h => |trueCost T O d β μ (extend g) h - optCost T O d β μ h|)
      ≤ histExpect T O μ γ N (fun h => 2 * C * ∑ t ∈ range n, β ^ t * W p nx t (err T O ζ μ N) h + β ^ n * (3 * C)) :=
        expect_mono hpμ0 γ N (hdiff n) []
    _ ≤ 2 * C * ∑ t ∈ range n, β ^ t * histExpect T O μ γ N (W p nx t (err T O ζ μ N)) + β ^ n * (3 * C) :=
        expect_comb hpμ1 hpμ0 γ N n (2 * C) (β ^ n * (3 * C)) β (by positivity) (fun t => W p nx t (err T O ζ μ N)) []
    _ ≤ 2 * C * ∑ t ∈ range n, β ^ t * (2 * α ^ N) + β ^ n * (3 * C) := by
        gcongr with t _
        exact err_bound N t hT hO hζ hpos hμ γ
    _ ≤ 4 * D / (1 - β) ^ 2 * α ^ N + β ^ n * (3 * C) := by
        refine add_le_add ?_ le_rfl
        rw [← sum_mul]
        have h1 : ∑ t ∈ range n, β ^ t ≤ 1 / (1 - β) := by
          have := (summable_geometric_of_lt_one hβ0 hβ1).sum_le_tsum (range n) (fun t _ => pow_nonneg hβ0 t)
          rwa [tsum_geometric_of_lt_one hβ0 hβ1, ← one_div] at this
        calc 2 * C * ((∑ t ∈ range n, β ^ t) * (2 * α ^ N)) ≤ 2 * C * (1 / (1 - β) * (2 * α ^ N)) := by gcongr
          _ = _ := by rw [hCdef]; field_simp; ring

end Final

end C2P

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_06742_c2.main := by
  intro X M Y A _ _ _ _ _ _ _ _ T O d β ζ hT hirr hO hd hβ0 hβ1 hζ hinv hα
  have hne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hζ.2
    simp at this
  have hpos := C2P.zeta_pos hT hirr hζ hinv
  refine ⟨fun N => ⟨?_, fun g hg μ hμ γ => C2P.bound N hT hO hd hβ0.le hβ1 hζ hpos g hg hμ γ⟩, fun ε hε => ?_⟩
  · obtain ⟨g, hg, -⟩ := C2P.window_opt (d := d) (β := β) N hT hO hd hβ0.le hβ1 hζ
    exact ⟨g, hg⟩
  · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (C2P.alpha_nonneg hT hO) hα).const_mul
      (4 * (⨆ p : X × A, d p.1 p.2) / (1 - β) ^ 2)
    rw [mul_zero] at ht
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    exact ⟨N₀, fun N hN g hg μ hμ γ => (C2P.bound N hT hO hd hβ0.le hβ1 hζ hpos g hg hμ γ).trans (hN₀ N hN).le⟩
