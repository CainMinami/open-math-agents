import OMAStatements.S_arxiv_1807_08610_c2
import Mathlib

/-!
Proof for the two-server Join-the-Shortest-Queue model. Summing the balance equations over the states with at most `n`
customers gives a cut equation, from which the first part follows. For existence, the expected occupation of an excursion from
the empty state is summed; it is finite because the total number of customers has negative drift away from the empty state.
-/

namespace JSQ

open OMA.S_arxiv_1807_08610_c2 Finset

lemma _root_.HasSum.jcongr {ι : Type} {f g : ι → ℝ} {a : ℝ} (h : HasSum f a) (e : ∀ s, g s = f s) : HasSum g a := by
  rwa [funext e]

section Cut
variable {l m₁ m₂ p : ℝ} {π : ℕ × ℕ → ℝ}

lemma cut (h : ∀ i j, outRate l m₁ m₂ i j * π (i, j) = inflow l m₁ m₂ p π i j) (n : ℕ) :
    l * total π n = m₁ * ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) + m₂ * ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) := by
  induction n with
  | zero =>
    have := h 0 0
    simp only [outRate, inflow, lt_irrefl, if_false] at this
    simp [total]; linarith
  | succ n ih =>
    have h1 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), outRate l m₁ m₂ s.1 s.2 * π (s.1, s.2) =
        ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), inflow l m₁ m₂ p π s.1 s.2 := sum_congr rfl fun s _ => h s.1 s.2
    have e1 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), (if 0 < s.1 then m₁ else 0) * π (s.1, s.2) =
        m₁ * ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) := by
      rw [Nat.sum_antidiagonal_succ, mul_sum]; simp
    have e2 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), (if 0 < s.2 then m₂ else 0) * π (s.1, s.2) =
        m₂ * ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) := by
      rw [Nat.sum_antidiagonal_succ', mul_sum]; simp
    have e3 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), (if 0 < s.1 then join p (s.1 - 1) s.2 * π (s.1 - 1, s.2) else 0) =
        ∑ s ∈ HasAntidiagonal.antidiagonal n, join p s.1 s.2 * π s := by
      rw [Nat.sum_antidiagonal_succ]; simp
    have e4 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), (if 0 < s.2 then (1 - join p s.1 (s.2 - 1)) * π (s.1, s.2 - 1) else 0) =
        ∑ s ∈ HasAntidiagonal.antidiagonal n, (1 - join p s.1 s.2) * π s := by
      rw [Nat.sum_antidiagonal_succ']; simp
    have e5 : ∑ s ∈ HasAntidiagonal.antidiagonal n, join p s.1 s.2 * π s + ∑ s ∈ HasAntidiagonal.antidiagonal n, (1 - join p s.1 s.2) * π s =
        total π n := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
    simp only [outRate, inflow, add_mul, sum_add_distrib, ← mul_sum] at h1
    rw [e1, e2, e3, e4] at h1
    have e6 : ∑ s ∈ HasAntidiagonal.antidiagonal (n + 1), π (s.1, s.2) = total π (n + 1) := rfl
    rw [e6] at h1
    linear_combination h1 + ih + l * e5

lemma recursion (h : ∀ i j, outRate l m₁ m₂ i j * π (i, j) = inflow l m₁ m₂ p π i j) (n : ℕ) :
    (m₁ + m₂) * total π (n + 1) = l * total π n + m₁ * π (0, n + 1) + m₂ * π (n + 1, 0) := by
  have h1 : total π (n + 1) = π (0, n + 1) + ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) :=
    Nat.sum_antidiagonal_succ
  have h2 : total π (n + 1) = π (n + 1, 0) + ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) :=
    Nat.sum_antidiagonal_succ'
  rw [cut h n]
  linear_combination m₁ * h1 + m₂ * h2

lemma total_sum {a : ℝ} (h : HasSum π a) : HasSum (total π) a :=
  ((_root_.Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h).sigma fun n => by
    have := (HasAntidiagonal.antidiagonal n).hasSum π
    exact this

lemma first (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (h : IsStationary l m₁ m₂ p π) :
      l < m₁ + m₂ ∧
      (∀ n, (m₁ + m₂) * total π (n + 1) = l * total π n + m₁ * π (0, n + 1) + m₂ * π (n + 1, 0)) ∧
      (∀ n, (l / (m₁ + m₂)) ^ n ≤ 1 - ∑ k ∈ range n, total π k) ∧
      m₁ * ∑' j, π (0, j) + m₂ * ∑' i, π (i, 0) = m₁ + m₂ - l := by
  obtain ⟨h0, hs, hb⟩ := h
  have hM : 0 < m₁ + m₂ := by linarith
  have hr := recursion hb
  have hA := total_sum hs
  have hA0 : ∀ n, 0 ≤ total π n := fun n => sum_nonneg fun s _ => h0 s
  have hT : ∀ n, HasSum (fun k => total π (k + n)) (1 - ∑ k ∈ range n, total π k) := fun n =>
    (hasSum_nat_add_iff' n).2 hA
  have step : ∀ n, l * (1 - ∑ k ∈ range n, total π k) ≤ (m₁ + m₂) * (1 - ∑ k ∈ range (n + 1), total π k) := fun n => by
    refine hasSum_le (fun k => ?_) ((hT n).mul_left l) ((hT (n + 1)).mul_left (m₁ + m₂))
    have := hr (k + n)
    rw [show k + (n + 1) = k + n + 1 by ring, this]
    have := mul_nonneg h1.le (h0 (0, k + n + 1))
    have := mul_nonneg h2.le (h0 (k + n + 1, 0))
    linarith
  have tail : ∀ n, (l / (m₁ + m₂)) ^ n ≤ 1 - ∑ k ∈ range n, total π k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 : l / (m₁ + m₂) * (1 - ∑ k ∈ range n, total π k) ≤ 1 - ∑ k ∈ range (n + 1), total π k := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hM]; linarith [step n]
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans h3
  have pos : 0 < total π 0 := by
    refine lt_of_le_of_ne (hA0 0) fun h00 => ?_
    have all : ∀ n, total π n = 0 := by
      intro n
      induction n with
      | zero => exact h00.symm
      | succ n ih =>
        have hc := cut hb n
        rw [ih, mul_zero] at hc
        have u0 : 0 ≤ ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) := sum_nonneg fun s _ => h0 _
        have v0 : 0 ≤ ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) := sum_nonneg fun s _ => h0 _
        have u1 : ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) = 0 := by nlinarith [mul_nonneg h1.le u0, mul_nonneg h2.le v0]
        have v1 : ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) = 0 := by nlinarith [mul_nonneg h1.le u0, mul_nonneg h2.le v0]
        have t1 : total π (n + 1) = π (0, n + 1) + ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1 + 1, s.2) := Nat.sum_antidiagonal_succ
        have t2 : π (0, n + 1) ≤ ∑ s ∈ HasAntidiagonal.antidiagonal n, π (s.1, s.2 + 1) :=
          single_le_sum (f := fun s : ℕ × ℕ => π (s.1, s.2 + 1)) (fun s _ => h0 _) (by simp : (0, n) ∈ HasAntidiagonal.antidiagonal n)
        have := h0 (0, n + 1)
        rw [t1, u1]; linarith
    have : HasSum (total π) 0 := by rw [funext all]; exact hasSum_zero
    exact one_ne_zero (hA.unique this)
  have t00 : total π 0 = π (0, 0) := by simp [total]
  refine ⟨?_, hr, tail, ?_⟩
  · have := step 0
    simp only [range_zero, sum_empty, sub_zero, mul_one, zero_add, sum_range_one] at this
    nlinarith [mul_pos hM pos]
  · have s1 : Summable fun j => π (0, j) := hs.summable.comp_injective (i := fun j : ℕ => ((0 : ℕ), j)) fun a b h => by simpa using h
    have s2 : Summable fun i => π (i, 0) := hs.summable.comp_injective (i := fun i : ℕ => (i, (0 : ℕ))) fun a b h => by simpa using h
    have a1 := (hasSum_nat_add_iff' 1).2 s1.hasSum
    have a2 := (hasSum_nat_add_iff' 1).2 s2.hasSum
    have b1 := ((hA.mul_left l).add (a1.mul_left m₁)).add (a2.mul_left m₂)
    have b2 := (hT 1).mul_left (m₁ + m₂)
    have := b2.unique (by simpa only [hr] using b1)
    simp only [sum_range_one, t00] at this
    linear_combination -this
end Cut

section Existence

/-- The uniformised one-step operator on measures. -/
noncomputable def J (l m₁ m₂ p : ℝ) (m : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : ℝ :=
  ((l + m₁ + m₂ - outRate l m₁ m₂ s.1 s.2) * m s + inflow l m₁ m₂ p m s.1 s.2) / (l + m₁ + m₂)

/-- The dual operator on functions. -/
noncomputable def J' (l m₁ m₂ p : ℝ) (φ : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : ℝ :=
  ((l + m₁ + m₂ - outRate l m₁ m₂ s.1 s.2) * φ s + l * (join p s.1 s.2 * φ (s.1 + 1, s.2)) +
    l * ((1 - join p s.1 s.2) * φ (s.1, s.2 + 1)) + m₁ * (if 0 < s.1 then φ (s.1 - 1, s.2) else 0) +
    m₂ * (if 0 < s.2 then φ (s.1, s.2 - 1) else 0)) / (l + m₁ + m₂)

noncomputable def N (s : ℕ × ℕ) : ℝ := s.1 + s.2

lemma N_nonneg (s : ℕ × ℕ) : 0 ≤ N s := by unfold N; positivity

lemma join_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i j : ℕ) : 0 ≤ join p i j ∧ join p i j ≤ 1 := by
  unfold join; split_ifs <;> constructor <;> linarith

lemma inj1 : Function.Injective fun s : ℕ × ℕ => (s.1 + 1, s.2) := fun a b h => by
  simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
lemma inj2 : Function.Injective fun s : ℕ × ℕ => (s.1, s.2 + 1) := fun a b h => by
  simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2

/-- Sum over the states with a nonempty first queue. -/
lemma shift1 {g : ℕ × ℕ → ℝ} (hg : ∀ j, g (0, j) = 0) {a : ℝ} :
    HasSum (fun s : ℕ × ℕ => g (s.1 + 1, s.2)) a ↔ HasSum g a :=
  inj1.hasSum_iff (f := g) fun x hx => by
    obtain ⟨i, j⟩ := x
    rcases i with _ | i
    · exact hg j
    · exact absurd ⟨(i, j), rfl⟩ hx
lemma shift2 {g : ℕ × ℕ → ℝ} (hg : ∀ i, g (i, 0) = 0) {a : ℝ} :
    HasSum (fun s : ℕ × ℕ => g (s.1, s.2 + 1)) a ↔ HasSum g a :=
  inj2.hasSum_iff (f := g) fun x hx => by
    obtain ⟨i, j⟩ := x
    rcases j with _ | j
    · exact hg i
    · exact absurd ⟨(i, j), rfl⟩ hx

variable {l m₁ m₂ p : ℝ}

lemma duality (h0 : 0 ≤ p) (h1 : p ≤ 1) {m φ : ℕ × ℕ → ℝ} (hm : ∀ s, 0 ≤ m s)
    (hs : Summable fun s => (N s + 1) * m s) (hφ : ∀ s, 0 ≤ φ s) (hφ' : ∀ s, φ s ≤ N s + 1) :
    HasSum (fun s => φ s * J l m₁ m₂ p m s) (∑' s, J' l m₁ m₂ p φ s * m s) := by
  have dom : ∀ g : ℕ × ℕ → ℝ, (∀ s, 0 ≤ g s) → (∀ s, g s ≤ 2 * (N s + 1)) → Summable fun s => g s * m s := by
    intro g g0 g1
    refine Summable.of_nonneg_of_le (fun s => mul_nonneg (g0 s) (hm s)) (fun s => ?_) (hs.mul_left 2)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (g1 s) (hm s)
  have N0 := N_nonneg
  have k1 := dom (fun s => φ s) hφ fun s => by linarith [hφ' s, N0 s]
  have k2 := dom (fun s => join p s.1 s.2 * φ (s.1 + 1, s.2)) (fun s => mul_nonneg (join_mem h0 h1 _ _).1 (hφ _)) fun s => by
    have a := hφ' (s.1 + 1, s.2)
    have b := join_mem h0 h1 s.1 s.2
    have c := hφ (s.1 + 1, s.2)
    have d := N0 s
    simp only [N, Nat.cast_add, Nat.cast_one] at a d ⊢
    nlinarith
  have k3 := dom (fun s => (1 - join p s.1 s.2) * φ (s.1, s.2 + 1))
    (fun s => mul_nonneg (by linarith [(join_mem h0 h1 s.1 s.2).2]) (hφ _)) fun s => by
    have a := hφ' (s.1, s.2 + 1)
    have b := join_mem h0 h1 s.1 s.2
    have c := hφ (s.1, s.2 + 1)
    have d := N0 s
    simp only [N, Nat.cast_add, Nat.cast_one] at a d ⊢
    nlinarith
  have k4 := dom (fun s => if 0 < s.1 then φ (s.1 - 1, s.2) else 0) (fun s => by split_ifs; exacts [hφ _, le_rfl]) fun s => by
    obtain ⟨i, j⟩ := s
    have d := N0 (i, j)
    dsimp only
    split_ifs with h
    · have a := hφ' (i - 1, j)
      simp only [N, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h.ne'), Nat.cast_one] at a d ⊢
      linarith
    · linarith
  have k5 := dom (fun s => if 0 < s.2 then φ (s.1, s.2 - 1) else 0) (fun s => by split_ifs; exacts [hφ _, le_rfl]) fun s => by
    obtain ⟨i, j⟩ := s
    have d := N0 (i, j)
    dsimp only
    split_ifs with h
    · have a := hφ' (i, j - 1)
      simp only [N, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h.ne'), Nat.cast_one] at a d ⊢
      linarith
    · linarith
  have k6 := dom (fun s => if 0 < s.1 then φ s else 0) (fun s => by split_ifs; exacts [hφ _, le_rfl]) fun s => by
    have := hφ' s
    have := N0 s
    split_ifs <;> linarith
  have k7 := dom (fun s => if 0 < s.2 then φ s else 0) (fun s => by split_ifs; exacts [hφ _, le_rfl]) fun s => by
    have := hφ' s
    have := N0 s
    split_ifs <;> linarith
  -- the five shifted sums
  have r2 : HasSum (fun s : ℕ × ℕ => φ s * (if 0 < s.1 then join p (s.1 - 1) s.2 * m (s.1 - 1, s.2) else 0)) _ :=
    (shift1 (by simp)).1 (k2.hasSum.jcongr (fun s => by simp; ring))
  have r3 : HasSum (fun s : ℕ × ℕ => φ s * (if 0 < s.2 then (1 - join p s.1 (s.2 - 1)) * m (s.1, s.2 - 1) else 0)) _ :=
    (shift2 (by simp)).1 (k3.hasSum.jcongr (fun s => by simp; ring))
  have r4 : HasSum (fun s : ℕ × ℕ => φ s * m (s.1 + 1, s.2)) _ :=
    ((shift1 (g := fun s => (if 0 < s.1 then φ (s.1 - 1, s.2) else 0) * m s) (by simp)).2 k4.hasSum).jcongr (fun s => by simp)
  have r5 : HasSum (fun s : ℕ × ℕ => φ s * m (s.1, s.2 + 1)) _ :=
    ((shift2 (g := fun s => (if 0 < s.2 then φ (s.1, s.2 - 1) else 0) * m s) (by simp)).2 k5.hasSum).jcongr (fun s => by simp)
  have base := ((k1.hasSum.mul_left (m₁ + m₂)).sub (k6.hasSum.mul_left m₁)).sub (k7.hasSum.mul_left m₂)
  have lhs := (((((base.add (r2.mul_left l)).add (r3.mul_left l)).add (r4.mul_left m₁)).add (r5.mul_left m₂))).div_const
    (l + m₁ + m₂)
  have rhs := (((((base.add (k2.hasSum.mul_left l)).add (k3.hasSum.mul_left l)).add (k4.hasSum.mul_left m₁)).add
    (k5.hasSum.mul_left m₂))).div_const (l + m₁ + m₂)
  have rhs' := rhs.jcongr (g := fun s => J' l m₁ m₂ p φ s * m s) (fun s => by
    simp only [J', outRate]; split_ifs <;> ring)
  rw [rhs'.tsum_eq]
  exact lhs.jcongr (fun s => by simp only [J, outRate, inflow]; split_ifs <;> ring)

/-- Nonnegative with finite first moment. -/
def Fin1 (m : ℕ × ℕ → ℝ) : Prop := (∀ s, 0 ≤ m s) ∧ Summable fun s => (N s + 1) * m s

lemma Fin1.sum0 {m : ℕ × ℕ → ℝ} (h : Fin1 m) : Summable m :=
  Summable.of_nonneg_of_le h.1 (fun s => by nlinarith [N_nonneg s, h.1 s, mul_nonneg (N_nonneg s) (h.1 s)]) h.2
lemma Fin1.sum1 {m : ℕ × ℕ → ℝ} (h : Fin1 m) : Summable fun s => N s * m s :=
  Summable.of_nonneg_of_le (fun s => mul_nonneg (N_nonneg s) (h.1 s)) (fun s => by nlinarith [h.1 s]) h.2

lemma J_nonneg (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ × ℕ → ℝ}
    (hm : ∀ s, 0 ≤ m s) (s : ℕ × ℕ) : 0 ≤ J l m₁ m₂ p m s := by
  have a1 := fun i j => (join_mem hp hp1 i j).1
  have a2 : ∀ i j, 0 ≤ 1 - join p i j := fun i j => by linarith [(join_mem hp hp1 i j).2]
  have b1 : 0 ≤ l + m₁ + m₂ - outRate l m₁ m₂ s.1 s.2 := by unfold outRate; split_ifs <;> linarith
  have c1 : 0 ≤ if 0 < s.1 then join p (s.1 - 1) s.2 * m (s.1 - 1, s.2) else 0 := by
    split_ifs; exacts [mul_nonneg (a1 _ _) (hm _), le_rfl]
  have c2 : 0 ≤ if 0 < s.2 then (1 - join p s.1 (s.2 - 1)) * m (s.1, s.2 - 1) else 0 := by
    split_ifs; exacts [mul_nonneg (a2 _ _) (hm _), le_rfl]
  have d1 := hm s
  have d2 := hm (s.1 + 1, s.2)
  have d3 := hm (s.1, s.2 + 1)
  unfold J inflow
  positivity

lemma J_mass (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ × ℕ → ℝ} (hm : Fin1 m) :
    HasSum (J l m₁ m₂ p m) (∑' s, m s) := by
  have hL : l + m₁ + m₂ ≠ 0 := by positivity
  have := duality (l := l) (m₁ := m₁) (m₂ := m₂) hp hp1 (φ := fun _ => 1) hm.1 hm.2 (fun _ => zero_le_one)
    fun s => by linarith [N_nonneg s]
  have e : ∀ s, J' l m₁ m₂ p (fun _ => 1) s = 1 := fun s => by
    unfold J' outRate; rw [div_eq_one_iff_eq hL]; split_ifs <;> ring
  simpa only [e, one_mul] using this

lemma J_first (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ × ℕ → ℝ} (hm : Fin1 m) :
    HasSum (fun s => N s * J l m₁ m₂ p m s) (∑' s, J' l m₁ m₂ p N s * m s) :=
  duality hp hp1 hm.1 hm.2 N_nonneg fun s => by linarith

lemma J'_N (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (s : ℕ × ℕ) : J' l m₁ m₂ p N s =
    N s + (l - (if 0 < s.1 then m₁ else 0) - (if 0 < s.2 then m₂ else 0)) / (l + m₁ + m₂) := by
  have hL : l + m₁ + m₂ ≠ 0 := by positivity
  obtain ⟨i, j⟩ := s
  rcases i with _ | i <;> rcases j with _ | j <;> simp [J', outRate, N] <;> field_simp <;> ring

lemma J_fin1 (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (hp : 0 ≤ p) (hp1 : p ≤ 1) {m : ℕ × ℕ → ℝ} (hm : Fin1 m) :
    Fin1 (J l m₁ m₂ p m) :=
  ⟨J_nonneg hl h1 h2 hp hp1 hm.1, by
    have := (J_first hl h1 h2 hp hp1 hm).summable.add (J_mass hl h1 h2 hp hp1 hm).summable
    simpa only [add_mul, one_mul] using this⟩

noncomputable def dirac (s : ℕ × ℕ) : ℝ := if s = (0, 0) then 1 else 0
/-- Remove the mass at the empty state. -/
noncomputable def er (f : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : ℝ := if s = (0, 0) then 0 else f s

lemma N0 : N (0, 0) = 0 := by simp [N]

lemma dirac_fin1 : Fin1 dirac := by
  refine ⟨fun s => by unfold dirac; split_ifs <;> norm_num, ?_⟩
  refine (hasSum_ite_eq (0, 0) (1 : ℝ)).summable.congr fun s => ?_
  unfold dirac; split_ifs with h
  · simp [h, N0]
  · simp

lemma er_sum {f : ℕ × ℕ → ℝ} {a : ℝ} (h : HasSum f a) : HasSum (er f) (a - f (0, 0)) :=
  (h.sub (hasSum_ite_eq (0, 0) (f (0, 0)))).jcongr fun s => by
    unfold er; split_ifs with h
    · simp [h]
    · simp

lemma er_N (f : ℕ × ℕ → ℝ) (s : ℕ × ℕ) : N s * er f s = N s * f s := by
  unfold er; split_ifs with h
  · simp [h, N0]
  · rfl

lemma er_fin1 {f : ℕ × ℕ → ℝ} (h : Fin1 f) : Fin1 (er f) := by
  refine ⟨fun s => by unfold er; split_ifs; exacts [le_rfl, h.1 s], ?_⟩
  have := h.sum1.add (er_sum h.sum0.hasSum).summable
  refine this.congr fun s => ?_
  rw [add_mul, er_N, one_mul]

/-- The `k`-th step of the excursion. -/
noncomputable def e (l m₁ m₂ p : ℝ) : ℕ → ℕ × ℕ → ℝ
  | 0 => er (J l m₁ m₂ p dirac)
  | k + 1 => er (J l m₁ m₂ p (e l m₁ m₂ p k))

lemma J_add (f g : ℕ × ℕ → ℝ) (s : ℕ × ℕ) :
    J l m₁ m₂ p (fun s => f s + g s) s = J l m₁ m₂ p f s + J l m₁ m₂ p g s := by
  unfold J inflow; split_ifs <;> ring

lemma J_hasSum {f : ℕ → ℕ × ℕ → ℝ} {q : ℕ × ℕ → ℝ} (h : ∀ s, HasSum (fun k => f k s) (q s)) (s : ℕ × ℕ) :
    HasSum (fun k => J l m₁ m₂ p (f k) s) (J l m₁ m₂ p q s) := by
  have c : ∀ (P : Prop) [Decidable P] (a : ℝ) (t : ℕ × ℕ),
      HasSum (fun k => if P then a * f k t else 0) (if P then a * q t else 0) := by
    intro P _ a t
    split_ifs
    · exact (h t).mul_left a
    · exact hasSum_zero
  unfold J inflow
  exact (((h s).mul_left _).add ((((c _ _ _).mul_left l).add ((c _ _ _).mul_left l)).add
    ((h (s.1 + 1, s.2)).mul_left m₁) |>.add ((h (s.1, s.2 + 1)).mul_left m₂))).div_const _

lemma exist (hl : 0 < l) (h1 : 0 < m₁) (h2 : 0 < m₂) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl1 : l < m₁) (hl2 : l < m₂) :
    ∃ π, IsStationary l m₁ m₂ p π := by
  have hL : 0 < l + m₁ + m₂ := by positivity
  set E := e l m₁ m₂ p with hE
  have F : ∀ k, Fin1 (E k) := by
    intro k
    induction k with
    | zero => exact er_fin1 (J_fin1 hl h1 h2 hp hp1 dirac_fin1)
    | succ k ih => exact er_fin1 (J_fin1 hl h1 h2 hp hp1 ih)
  have E0 : ∀ k, E k (0, 0) = 0 := by intro k; cases k <;> simp [hE, e, er]
  have Lrec : ∀ k, ∑' s, E (k + 1) s = ∑' s, E k s - J l m₁ m₂ p (E k) (0, 0) := fun k =>
    (er_sum (J_mass hl h1 h2 hp hp1 (F k))).tsum_eq
  have hd : ∑' s, dirac s = 1 := (hasSum_ite_eq (0, 0) (1 : ℝ)).tsum_eq
  have L0 : ∑' s, E 0 s = 1 - J l m₁ m₂ p dirac (0, 0) := by
    have := (er_sum (J_mass hl h1 h2 hp hp1 dirac_fin1)).tsum_eq
    rwa [hd] at this
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ (m₁ - l) / (l + m₁ + m₂) ∧ ε ≤ (m₂ - l) / (l + m₁ + m₂) :=
    ⟨min ((m₁ - l) / (l + m₁ + m₂)) ((m₂ - l) / (l + m₁ + m₂)),
      lt_min (div_pos (by linarith) hL) (div_pos (by linarith) hL), min_le_left _ _, min_le_right _ _⟩
  have drift : ∀ s, s ≠ (0, 0) → J' l m₁ m₂ p N s ≤ N s - ε := by
    intro s hs
    rw [J'_N hl h1 h2]
    obtain ⟨i, j⟩ := s
    rcases i with _ | i
    · rcases j with _ | j
      · exact absurd rfl hs
      · have : (l - 0 - m₂) / (l + m₁ + m₂) = -((m₂ - l) / (l + m₁ + m₂)) := by ring
        simp only [lt_irrefl, if_false, Nat.succ_pos, if_true]; rw [this]; linarith
    · have : (l - m₁ - (if 0 < j then m₂ else 0)) / (l + m₁ + m₂) ≤ -((m₁ - l) / (l + m₁ + m₂)) := by
        rw [← neg_div]; refine div_le_div_of_nonneg_right ?_ hL.le
        split_ifs <;> linarith
      simp only [Nat.succ_pos, if_true]; linarith
  have Vrec : ∀ k, ∑' s, N s * E (k + 1) s ≤ ∑' s, N s * E k s - ε * ∑' s, E k s := by
    intro k
    have a : ∑' s, N s * E (k + 1) s = ∑' s, J' l m₁ m₂ p N s * E k s := by
      rw [← (J_first hl h1 h2 hp hp1 (F k)).tsum_eq]
      exact tsum_congr fun s => er_N _ s
    have b := (F k).sum1.hasSum.sub ((F k).sum0.hasSum.mul_left ε)
    rw [a]
    have le : ∀ s, J' l m₁ m₂ p N s * E k s ≤ N s * E k s - ε * E k s := fun s => by
      by_cases hs : s = (0, 0)
      · simp [hs, E0]
      · rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (drift s hs) ((F k).1 s)
    have low : Summable fun s => J' l m₁ m₂ p N s * E k s := by
      have c := (F k).sum0.mul_left (l / (l + m₁ + m₂) + (m₁ + m₂) / (l + m₁ + m₂))
      refine ((((F k).sum1.add ((F k).sum0.mul_left (l / (l + m₁ + m₂)))).sub
        (Summable.of_nonneg_of_le (f := fun s => (m₁ + m₂) / (l + m₁ + m₂) * E k s)
          (g := fun s => ((if 0 < s.1 then m₁ else 0) + (if 0 < s.2 then m₂ else 0)) / (l + m₁ + m₂) * E k s)
          (fun s => ?_) (fun s => ?_) ((F k).sum0.mul_left _)))).congr fun s => ?_
      · refine mul_nonneg (div_nonneg ?_ hL.le) ((F k).1 s); split_ifs <;> linarith
      · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hL.le) ((F k).1 s); split_ifs <;> linarith
      · rw [J'_N hl h1 h2]; ring
    rw [← b.tsum_eq]
    exact low.tsum_le_tsum le b.summable
  have Lpos : ∀ k, 0 ≤ ∑' s, E k s := fun k => tsum_nonneg (F k).1
  have Vpos : ∀ k, 0 ≤ ∑' s, N s * E k s := fun k => tsum_nonneg fun s => mul_nonneg (N_nonneg s) ((F k).1 s)
  have Lsum : Summable fun k => ∑' s, E k s := by
    refine summable_of_sum_range_le (c := (∑' s, N s * E 0 s) / ε) Lpos fun n => ?_
    have : ε * ∑ k ∈ range n, ∑' s, E k s ≤ ∑' s, N s * E 0 s - ∑' s, N s * E n s := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, mul_add]; linarith [Vrec n]
    rw [le_div_iff₀ hε]; linarith [Vpos n]
  have ptw : ∀ k s, E k s ≤ ∑' s, E k s := fun k s => (F k).sum0.le_tsum s fun t _ => (F k).1 t
  have Es : ∀ s, Summable fun k => E k s := fun s => Summable.of_nonneg_of_le (fun k => (F k).1 s) (fun k => ptw k s) Lsum
  set q : ℕ × ℕ → ℝ := fun s => ∑' k, E k s with hq
  have q0 : ∀ s, 0 ≤ q s := fun s => tsum_nonneg fun k => (F k).1 s
  have qs : Summable q := by
    refine summable_of_sum_le (c := ∑' k, ∑' s, E k s) q0 fun S => ?_
    rw [← Summable.tsum_finsetSum fun s _ => Es s]
    exact (summable_sum fun s _ => Es s).tsum_le_tsum (fun k => (F k).sum0.sum_le_tsum S fun t _ => (F k).1 t) Lsum
  have hJq := fun s => J_hasSum (l := l) (m₁ := m₁) (m₂ := m₂) (p := p) (f := E) (q := q) (fun s => (Es s).hasSum) s
  have fix : ∀ s, J l m₁ m₂ p (fun s => dirac s + q s) s = dirac s + q s := by
    intro s
    rw [J_add]
    by_cases hs : s = (0, 0)
    · subst hs
      have a : HasSum (fun k => J l m₁ m₂ p (E k) (0, 0)) (∑' s, E 0 s) := by
        have b := Lsum.hasSum.sub ((hasSum_nat_add_iff' 1).2 Lsum.hasSum)
        rw [sum_range_one, sub_sub_cancel] at b
        exact b.jcongr fun k => by rw [Lrec]; ring
      rw [(hJq (0, 0)).unique a, L0]
      have : q (0, 0) = 0 := by simp [hq, E0]
      rw [this]; simp [dirac]
    · have a := (hasSum_nat_add_iff' 1).2 (Es s).hasSum
      have b : HasSum (fun k => E (k + 1) s) (J l m₁ m₂ p q s) := (hJq s).jcongr fun k => by simp [hE, e, er, hs]
      have c := b.unique a
      rw [sum_range_one] at c
      have d : E 0 s = J l m₁ m₂ p dirac s := by simp [hE, e, er, hs]
      rw [c, d]; simp [dirac, hs, hq]
  have ps : Summable fun s => dirac s + q s := dirac_fin1.sum0.add qs
  have pn : ∀ s, 0 ≤ dirac s + q s := fun s => add_nonneg (dirac_fin1.1 s) (q0 s)
  set Z := ∑' s, (dirac s + q s) with hZ
  have Zpos : 0 < Z := by
    have := ps.le_tsum (0, 0) fun t _ => pn t
    have h' : dirac (0, 0) = 1 := by simp [dirac]
    rw [h'] at this; linarith [q0 (0, 0)]
  refine ⟨fun s => (dirac s + q s) / Z, fun s => div_nonneg (pn s) Zpos.le, ?_, fun i j => ?_⟩
  · have := ps.hasSum.div_const Z
    rwa [← hZ, div_self Zpos.ne'] at this
  · have a := fix (i, j)
    unfold J at a
    rw [div_eq_iff hL.ne'] at a
    have b : outRate l m₁ m₂ i j * (dirac (i, j) + q (i, j)) = inflow l m₁ m₂ p (fun s => dirac s + q s) i j := by
      linear_combination -a
    have c : inflow l m₁ m₂ p (fun s => (dirac s + q s) / Z) i j = inflow l m₁ m₂ p (fun s => dirac s + q s) i j / Z := by
      unfold inflow; split_ifs <;> ring
    rw [c, ← b]; ring

end Existence
end JSQ

open JSQ in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610_c2.main :=
  fun _ _ _ _ hl h1 h2 hp hp1 => ⟨fun _ h => first hl h1 h2 h, fun a b => exist hl h1 h2 hp hp1 a b⟩
