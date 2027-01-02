import OMAReductions.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1

-- Reduction opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1 of step opg-grahams-conjecture-on-tree-reconstruction.R2.H1.R1.H3.R1.H1.R1.H3.R1.H1
-- Credit: @JasonZhu314

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph Finset
open scoped Classical

/- Start at the first line graph. Its four maximizers span a clique.
At level j the maximum degree is 2 + 3 * 2^j and the maximizers have
internal degree 2 + 2^j. We divide the sum of the exponential gap weights
by one fourth of the number of maximizers. The scale u is held fixed
as j increases. No convergence of these sums is needed. -/

-- The lower bound counts just maximizers. For the upper bound, use
-- exp(-u*(x+y)) ≤ (exp(-2*u*x)+exp(-2*u*y))/2 along each edge.
-- Separate the zero gaps to start at large u, then halve u finitely often.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    (∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    let A := fun (j : ℕ) (u : ℝ) =>
      let X := (lineStep^[j+1]) ⟨V,G⟩
      (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
        (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
    ∀ u : ℝ, 0 < u → ∃ M : ℝ, ∀ j : ℕ, 1 ≤ A j u ∧ A j u ≤ M

-- For one graph, transfer the sum at j to the order at floor(3*u*2^j).
-- The upper estimate uses convexity. For the reverse estimate, propagate
-- masses from bounded gaps, using the Laplacian estimate on each seed.
-- A multiplicative loss tending to 1 as u tends to 0 suffices here.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e : V),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    (∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    let A := fun (j : ℕ) (u : ℝ) =>
      let X := (lineStep^[j+1]) ⟨V,G⟩
      (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
        (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
    let O := (fun n : ℕ =>
        (lineSeq ⟨V,G⟩ (n+1) : ℝ) / ∏ i ∈ range n, (1 + 3 * (2:ℝ)^i/2))
    let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
    ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ c → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      9999 * A j u ≤ 10000 * (D j * O ⌊3*u*2^j⌋₊) ∧
      10000 * (D j * O ⌊3*u*2^j⌋₊) ≤ 10001 * A j u

/- A finite matching statement. Keep the K4 and give each of its eight
external incidences a separate leaf with its inherited gap. In the
second iterate, this keeps exactly pairs meeting at a maximizer.
Omitted vertices have gap at least two and no maximizing neighbor,
so their descendants at j have gap at least j.

Use the same retained graph with three labelings. The gaps r use one
on every leaf. For a and b, nest the sets of maximizers with two
gap-one spokes. The count at degree seven equals four plus the size
of this set. Thus a ≤ b and at least one spoke improves. Averaging
over a cyclic permutation of the eight leaves (opposite leaves paired)
gives the sum inequality, since this permutation preserves r and gaps
add at each step. The weight w accounts for the common normalization.
All labels are inherited, never recomputed as degrees after pruning. -/
def H3 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    (∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, J.Adj f x → ∃ y, J.Adj x y ∧ J.degree y = 3) →
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ) <
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) →
    let A := fun (j : ℕ) (u : ℝ) =>
      let X := (lineStep^[j+1]) ⟨V,G⟩
      (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
        (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
    let B := fun (j : ℕ) (u : ℝ) =>
      let X := (lineStep^[j+1]) ⟨W,J⟩
      (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
        (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
    ∀ j : ℕ, 2 ≤ j → ∃ (n m : ℕ) (a b r : Fin n → ℝ) (d : Fin m → ℝ) (w : ℝ),
      0 ≤ w ∧ (∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i) ∧
      (∀ i, (j : ℝ) ≤ d i) ∧
      (∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
        (∑ i, r i * h (r i)) ≤ 8 * ∑ i, (b i - a i) * h (r i)) ∧
      (∀ u : ℝ, 0 < u → w * (∑ i, Real.exp (-u * a i)) ≤ A j u) ∧
      (∀ u : ℝ, 0 < u → B j u =
        w * ((∑ i, Real.exp (-u * b i)) + ∑ i, Real.exp (-u * d i)))

section

private lemma middle_bounds {u r a b : ℝ} (hu : 0 < u)
    (h : 0 ≤ r ∧ r ≤ a ∧ a ≤ b ∧ b ≤ 2*r) :
    Real.exp (-(2*u)*b) - Real.exp (-(4*u)*b) ≤
      4*u * (r * Real.exp (-(2*u)*r)) ∧
    u * ((b-a) * Real.exp (-(2*u)*r)) ≤
      Real.exp (-u*a) - Real.exp (-u*b) := by
  obtain ⟨hr,ha,hab,hb⟩ := h
  have hx : 0 ≤ b := hr.trans (ha.trans hab)
  constructor
  · have aux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*u)*b))
        (Real.exp_pos (-(2*u)*b)).le
    rw [← Real.exp_add, show -(2*u)*b + -(2*u)*b = -(4*u)*b by ring] at aux
    calc
      _ ≤ (2*u*b) * Real.exp (-(2*u)*b) := by linarith only [aux]
      _ ≤ (4*u*r) * Real.exp (-(2*u)*r) := by
        apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
        · linarith only [mul_le_mul_of_nonneg_left hb hu.le]
        · exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_left (ha.trans hab) (by linarith))
      _ = _ := by ring
  · have aux := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u*(b-a)))
        (Real.exp_pos (-u*b)).le
    rw [← Real.exp_add, show u*(b-a) + -u*b = -u*a by ring] at aux
    rw [← mul_assoc]
    have el : -(2*u)*r ≤ -u*b := by linarith only [mul_le_mul_of_nonneg_left hb hu.le]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr el)
      (mul_nonneg hu.le (sub_nonneg.mpr hab))).trans (by linarith only [aux])

private lemma retained {n : ℕ} (a b r : Fin n → ℝ) {u : ℝ} (hu : 0 < u)
    (h : ∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i)
    (hav : ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) →
      (∑ i, r i * f (r i)) ≤ 8 * ∑ i, (b i - a i) * f (r i)) :
    (∑ i, Real.exp (-(2*u)*b i)) - (∑ i, Real.exp (-(4*u)*b i)) ≤
      32 * ((∑ i, Real.exp (-u*a i)) - ∑ i, Real.exp (-u*b i)) := by
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, 4*u * (r i * Real.exp (-(2*u)*r i)) :=
      sum_le_sum fun i _ => (middle_bounds hu (h i)).1
    _ ≤ 4*u * (8 * ∑ i, (b i - a i) * Real.exp (-(2*u)*r i)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hav (fun x => Real.exp (-(2*u)*x))
        (fun x => (Real.exp_pos _).le)) (by positivity)
    _ = 32 * ∑ i, u * ((b i - a i) * Real.exp (-(2*u)*r i)) := by
      rw [← mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => (middle_bounds hu (h i)).2) (by norm_num)

private lemma discarded {m : ℕ} (d : Fin m → ℝ) (j : ℕ) {u : ℝ} (hu : 0 < u)
    (h : ∀ i, (j : ℝ) ≤ d i) :
    (1 + u * j / 2) * ((∑ i, Real.exp (-(2*u)*d i)) + 32 * ∑ i, Real.exp (-u*d i))
      ≤ 33 * ∑ i, Real.exp (-(u/2)*d i) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hd : 0 ≤ d i := (Nat.cast_nonneg j).trans (h i)
  have e : Real.exp (-(2*u)*d i) ≤ Real.exp (-u*d i) :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonneg hu.le hd])
  have q : 1 + u*j/2 ≤ Real.exp (u*d i/2) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_left (h i) hu.le])
      (Real.add_one_le_exp _)
  have q' := mul_le_mul_of_nonneg_right q (Real.exp_pos (-u*d i)).le
  rw [← Real.exp_add, show u*d i/2 + -u*d i = -(u/2)*d i by ring] at q'
  linarith only [q', mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 1 + u*j/2 by positivity)]

private lemma no_decay (x : ℕ → ℝ) (M : ℝ) (hl : ∀ j, 1 ≤ x j)
    (hb : ∀ j, x j ≤ M) (N : ℕ)
    (hr : ∀ j, N ≤ j → 4*x (j+1) ≤ x j + 2*x (j+2)) : False := by
  have h (n : ℕ) : 2 - M + (n : ℝ) ≤ 2*x (N+n+1) - x (N+n) := by
    induction n with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero]
      linarith only [hl (N+1), hb N]
    | succ n ih =>
      rw [Nat.cast_succ]
      change 2 - M + ((n : ℝ) + 1) ≤ 2*x (N+n+2) - x (N+n+1)
      linarith only [ih, hr (N+n) (Nat.le_add_right N n), hl (N+n+1)]
  obtain ⟨n, hn⟩ := exists_nat_gt (3*M)
  linarith only [hn, h n, hb (N+n+1), hl (N+n)]

private lemma weighted_gap (A B : ℕ → ℝ → ℝ)
    (hmatch :
      ∀ j : ℕ, 2 ≤ j → ∃ (n m : ℕ) (a b r : Fin n → ℝ) (d : Fin m → ℝ) (w : ℝ),
        0 ≤ w ∧ (∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i) ∧
        (∀ i, (j : ℝ) ≤ d i) ∧
        (∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
          (∑ i, r i * h (r i)) ≤ 8 * ∑ i, (b i - a i) * h (r i)) ∧
        (∀ u : ℝ, 0 < u → w * (∑ i, Real.exp (-u * a i)) ≤ A j u) ∧
        (∀ u : ℝ, 0 < u → B j u =
          w * ((∑ i, Real.exp (-u * b i)) + ∑ i, Real.exp (-u * d i)))) (u M : ℝ) (hu : 0 < u)
    (hM : ∀ j, B j (u/2) ≤ M) (j : ℕ) (hj : 2 ≤ j) (hlarge : 66000*M ≤ u*j) :
    B j (2*u) - B j (4*u) ≤ 32 * (A j u - B j u) + 1/1000 := by
  obtain ⟨n,m,a,b,r,d,w,hw,h,hj',hav,ha,hb⟩ := hmatch j hj
  have hr := mul_le_mul_of_nonneg_left (retained a b r hu h hav) hw
  have hd := mul_le_mul_of_nonneg_left (discarded d j hu hj') hw
  have hb' := hM j
  rw [hb (u/2) (by positivity)] at hb'
  have pos : 0 ≤ w * (∑ i, Real.exp (-(u/2)*b i)) := by positivity
  have extra : w * ((∑ i, Real.exp (-(2*u)*d i)) + 32 * ∑ i, Real.exp (-u*d i))
      ≤ 1/1000 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1 + u*j/2 by positivity)
    linarith only [hd, hb', pos, hlarge]
  have drop : 0 ≤ w * (∑ i, Real.exp (-(4*u)*d i)) := by positivity
  rw [hb (2*u) (by positivity), hb (4*u) (by positivity), hb u hu]
  linarith only [hr, extra, drop, ha u hu]

private lemma ratio (j : ℕ) (hj : 3 ≤ j) (x : ℝ) (hx : 0 ≤ x) :
    5*x ≤ 2*((2 + 3 * (2:ℝ)^j)/(2 + 2^j)*x) ∧
    (2 + 3 * (2:ℝ)^j)/(2 + 2^j)*x ≤ 3*x := by
  have hi : (2:ℝ)^3 ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) hj
  have lo : (5:ℝ)/2 ≤ (2 + 3 * (2:ℝ)^j)/(2 + 2^j) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hi]
  have top : (2 + 3 * (2:ℝ)^j)/(2 + 2^j) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨by linarith only [mul_le_mul_of_nonneg_right lo hx], mul_le_mul_of_nonneg_right top hx⟩

private lemma shift (B : ℕ → ℝ → ℝ) (O : ℕ → ℝ)
    (j : ℕ) (hj : 3 ≤ j) (u : ℝ) (hpos : 1 ≤ B j (2*u))
    (h :
      let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
      9999 * B j (2*u) ≤ 10000 * (D j * O ⌊3*(2*u)*2^j⌋₊) ∧
      10000 * (D j * O ⌊3*(2*u)*2^j⌋₊) ≤ 10001 * B j (2*u))
    (g :
      let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
      9999 * B (j+1) u ≤ 10000 * (D (j+1) * O ⌊3*u*2^(j+1)⌋₊) ∧
      10000 * (D (j+1) * O ⌊3*u*2^(j+1)⌋₊) ≤ 10001 * B (j+1) u) :
    2 * B j (2*u) ≤ B (j+1) u ∧ B (j+1) u ≤ 4 * B j (2*u) := by
  let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
  let x := D j * O ⌊3*(2*u)*2^j⌋₊
  let y := (2 + 3 * (2:ℝ)^j)/(2 + 2^j) * x
  change 9999 * B j (2*u) ≤ 10000*x ∧ 10000*x ≤ 10001 * B j (2*u) at h
  have he : D (j+1) * O ⌊3*u*2^(j+1)⌋₊ = y := by
    change (∏ i ∈ range (j+1), ((2 + 3 * (2:ℝ)^i)/(2 + 2^i))) * _ = _
    rw [prod_range_succ, show 3*u*2^(j+1) = 3*(2*u)*2^j by ring]
    unfold y x D
    ring
  change 9999 * B (j+1) u ≤ 10000 * (D (j+1) * O ⌊3*u*2^(j+1)⌋₊) ∧
    10000 * (D (j+1) * O ⌊3*u*2^(j+1)⌋₊) ≤ 10001 * B (j+1) u at g
  rw [he] at g
  have z : 5*x ≤ 2*y ∧ y ≤ 3*x := ratio j hj x (by linarith only [h.1, hpos])
  constructor <;> linarith only [h.1,h.2,g.1,g.2,z.1,z.2,hpos]

-- A bounded positive sequence cannot obey the resulting three-term
-- inequality. In fact 2*x_(j+1) - x_j would increase by at least one.
private lemma incompatible (A B : ℕ → ℝ → ℝ) (O P : ℕ → ℝ) (same : O = P)
    (bound : ∀ u : ℝ, 0 < u → ∃ M : ℝ, ∀ j : ℕ, 1 ≤ B j u ∧ B j u ≤ M)
    (ta :
      let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ c → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        9999 * A j u ≤ 10000 * (D j * O ⌊3*u*2^j⌋₊) ∧
        10000 * (D j * O ⌊3*u*2^j⌋₊) ≤ 10001 * A j u)
    (tb :
      let D := (fun j : ℕ => ∏ i ∈ range j, ((2 + 3 * (2:ℝ)^i)/(2 + 2^i)))
      ∃ c : ℝ, 0 < c ∧ ∀ u : ℝ, 0 < u → u ≤ c → ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
        9999 * B j u ≤ 10000 * (D j * P ⌊3*u*2^j⌋₊) ∧
        10000 * (D j * P ⌊3*u*2^j⌋₊) ≤ 10001 * B j u)
    (hmatch :
      ∀ j : ℕ, 2 ≤ j → ∃ (n m : ℕ) (a b r : Fin n → ℝ) (d : Fin m → ℝ) (w : ℝ),
        0 ≤ w ∧ (∀ i, 0 ≤ r i ∧ r i ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2*r i) ∧
        (∀ i, (j : ℝ) ≤ d i) ∧
        (∀ h : ℝ → ℝ, (∀ x, 0 ≤ h x) →
          (∑ i, r i * h (r i)) ≤ 8 * ∑ i, (b i - a i) * h (r i)) ∧
        (∀ u : ℝ, 0 < u → w * (∑ i, Real.exp (-u * a i)) ≤ A j u) ∧
        (∀ u : ℝ, 0 < u → B j u =
          w * ((∑ i, Real.exp (-u * b i)) + ∑ i, Real.exp (-u * d i)))) : False := by
  subst P
  obtain ⟨c,hc,ha⟩ := ta
  obtain ⟨d,hd,hb⟩ := tb
  let u := min c d / 4
  have hu : 0 < u := by unfold u; positivity
  have uc : u ≤ c := by unfold u; linarith only [min_le_left c d,hc]
  have ud : 4*u ≤ d := by unfold u; linarith only [min_le_right c d]
  obtain ⟨N₁,h₁⟩ := ha u hu uc
  obtain ⟨N₂,h₂⟩ := hb u hu (by linarith)
  obtain ⟨N₃,h₃⟩ := hb (2*u) (by positivity) (by linarith)
  obtain ⟨N₄,h₄⟩ := hb (2*(2*u)) (by positivity) (by linarith)
  obtain ⟨M,hM⟩ := bound (2*u) (by positivity)
  obtain ⟨L,hL⟩ := bound (u/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (66000*L/u)
  refine no_decay (fun i => B i (2*u)) M (fun i => (hM i).1)
    (fun i => (hM i).2) (K + N₁ + N₂ + N₃ + N₄ + 3) ?_
  intro j hj
  have hj' : 3 ≤ j := by omega
  have hlarge : 66000*L ≤ u*((j+1:ℕ):ℝ) := by
    have hkj : (K:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (show K ≤ j+1 by omega)
    rw [mul_comm u]
    linarith only [(div_lt_iff₀ hu).mp hK, mul_le_mul_of_nonneg_right hkj hu.le]
  have hgap := weighted_gap A B hmatch u L hu (fun i => (hL i).2) (j+1) (by omega) hlarge
  have hclose : 9999 * A (j+1) u ≤ 10001 * B (j+1) u :=
    (h₁ (j+1) (by omega)).1.trans (h₂ (j+1) (by omega)).2
  have hl := (shift B O j hj' u (hM j).1
    (h₃ j (by omega)) (h₂ (j+1) (by omega))).2
  obtain ⟨_,h4⟩ := bound (2*(2*u)) (by positivity)
  have hr := (shift B O (j+1) (by omega) (2*u) (h4 (j+1)).1
    (h₄ (j+1) (by omega)) (h₃ (j+2) (by omega))).1
  rw [show 2*(2*u) = 4*u by ring] at hr
  change 4 * B (j+1) (2*u) ≤ B j (2*u) + 2 * B (j+2) (2*u)
  linarith only [hgap,hclose,hl,hr,(hM j).1]

private lemma exclude (h₁ : H1) (h₂ : H2) (h₃ : H3) :
  ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (e : V) (f : W),
    G.degree e = 4 → (∀ x, x ≠ e → G.degree x = 2 ∨ G.degree x = 3) →
    (∀ x, G.Adj e x → G.degree x = 3) →
    (∀ x, G.Adj e x → ∃ y, G.Adj x y ∧ G.degree y = 3) →
    J.degree f = 4 → (∀ x, x ≠ f → J.degree x = 2 ∨ J.degree x = 3) →
    (∀ x, J.Adj f x → J.degree x = 3) →
    (∀ x, J.Adj f x → ∃ y, J.Adj x y ∧ J.degree y = 3) →
    ((univ.filter (fun w : J.lineGraph.edgeSet => J.lineGraph.lineGraph.degree w = 7)).card : ℤ) <
    ((univ.filter (fun w : G.lineGraph.edgeSet => G.lineGraph.lineGraph.degree w = 7)).card : ℤ) →
    (∀ k, lineSeq ⟨V,G⟩ k = lineSeq ⟨W,J⟩ k) → False := by
  intro V W _ _ G J _ _ e f ge gx gn gc jf jx jn jc lt eqs
  let A := fun (j : ℕ) (u : ℝ) =>
    let X := (lineStep^[j+1]) ⟨V,G⟩
    (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
      (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
  let B := fun (j : ℕ) (u : ℝ) =>
    let X := (lineStep^[j+1]) ⟨W,J⟩
    (∑ᶠ x : X.1, Real.exp (-u * (2 + 3 * 2^j - (Nat.card (X.2.neighborSet x) : ℝ)))) /
      (∏ i ∈ range j, (1 + (2:ℝ)^i/2))
  let O := (fun n : ℕ =>
        (lineSeq ⟨V,G⟩ (n+1) : ℝ) / ∏ i ∈ range n, (1 + 3 * (2:ℝ)^i/2))
  let P := (fun n : ℕ =>
        (lineSeq ⟨W,J⟩ (n+1) : ℝ) / ∏ i ∈ range n, (1 + 3 * (2:ℝ)^i/2))
  have same : O = P := by
    funext n
    unfold O P
    rw [eqs (n+1)]
  exact incompatible A B O P same (h₁ W J f jf jx jn jc)
    (h₂ V G e ge gx gn gc) (h₂ W J f jf jx jn jc)
    (h₃ V W G J e f ge gx gn gc jf jx jn jc lt)

theorem main : H1 → H2 → H3 → OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro h₁ h₂ h₃ V W _ _ G J _ _ e f ge gx gn jf jx jn gc jc eqs
  exact le_antisymm
    (le_of_not_gt fun h => exclude h₁ h₂ h₃ V W G J e f ge gx gn gc jf jx jn jc h eqs)
    (le_of_not_gt fun h => exclude h₁ h₂ h₃ W V J G f e jf jx jn jc ge gx gn gc h
      (fun k => (eqs k).symm))

end

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R2_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
