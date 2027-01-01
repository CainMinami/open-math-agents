import OMAStatements.S_mo_281364_c2

/-!
# Two objects on a grid: the probability of not meeting decays exponentially

Proof sketch. Write M for the transition matrix, A = (0,0) and B = (n-1,n-1).

1. Facts on M. Every step changes the parity of row + column, and A and B have equal parity. Every
   entry of M is at most 1/2. A positive entry (x,y) has a positive entry (y,x). Between two cells
   of equal parity there is a walk of exactly 2n steps, so for some δ > 0 all entries of M^(2n)
   between cells of equal parity are at least δ (`doeblin`).

2. A lemma on sequences (`quasi`, `expForm`). If g(s+t) - g(s) - g(t) is bounded, then Fekete's
   lemma for g + K and K - g gives L with g(t) - t L bounded. Hence a positive sequence f with
   log f(s+t) - log f(s) - log f(t) bounded, and with arbitrarily small values, lies between two
   positive multiples of ρ^t with 0 < ρ < 1.

3. The asker's P. Let a(s) = u(s)·v(s). Then 0 ≤ a(s) ≤ 1/2 for s ≥ 1, and a(s) ≥ δ² for s ≥ 2n.
   By the lower bound δ, the matrix M^(2n) contracts by 1 - δ the l1 norm of signed vectors of
   total mass zero on one parity class. So |a(2t+s) - a(s)| ≤ 4 (1-δ)^⌊s/2n⌋, and these errors have
   a sum bounded in s, uniformly in t. Hence step 2 applies to t ↦ P(2t), and odd times follow from
   P(t)/2 ≤ P(t+1) ≤ P(t).

4. The true probability. Counting pairs of direction sequences by their first letters shows that
   it equals ∑_w Q^t((A,B), w), where Q is the matrix of the pair of objects, killed when they
   meet. Q has symmetric support, so all states that can be reached from (A,B) can also reach
   (A,B), and their survival probabilities are comparable up to a constant. This gives step 2's
   hypothesis. The survival probability tends to 0 since from any pair of cells of equal parity
   the objects are at a common cell after 2n steps with probability at least δ².

5. For n = 2, a(s) = 1/2 for all s ≥ 1, so P(t) = (1/2)^t. For n ≥ 3 the objects cannot meet at
   time 1, so P(1) = 1, and P(t) = c^t would force c = 1, against P(t) → 0.

The lemmas `printed_two` and `printed_three` check the transition matrix against the two matrices
printed in the question.

Prior work: in comments on the question, Mateusz Kwaśnicki predicted exponential decay, roughly
like (1 - 2/n^2)^k after k steps, because each position becomes almost uniform on the black or
white squares. He then stated, without proof, that the decay is of the form C λ^k, where λ is the
largest eigenvalue of the Markov chain of both objects, killed when they meet. That chain describes
the true probability of not meeting (`noMeet` in the statement); the comments do not treat the
asker's product P(t) separately. We found no written proof for either quantity. The tools are
standard: Fekete's subadditive lemma (from Mathlib) and Doeblin's contraction argument, see
D. Levin and Y. Peres, Markov Chains and Mixing Times.

@mjkang-estrella with Claude Opus 5.6
-/

namespace OMA_mo_281364_c2_aux

open OMA.S_mo_281364_c2 Matrix

lemma bdd_aux (g : ℕ → ℝ) (K : ℝ) (h : ∀ s t, |g (s+t) - g s - g t| ≤ K) :
    BddBelow (Set.range fun n : ℕ => (g n + K) / n) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (h 0 0)
  have h1 : ∀ n : ℕ, (n:ℝ) * (g 1 - K) ≤ g n + K := by
    intro n
    induction n with
    | zero => have := abs_le.1 (h 0 0); simp at this ⊢; linarith
    | succ n ih =>
      have := abs_le.1 (h n 1)
      push_cast; linarith
  refine ⟨min 0 (g 1 - K), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0:ℝ) < n := by exact_mod_cast hn
    refine (min_le_right _ _).trans ?_
    rw [le_div_iff₀ this]
    linarith [h1 n]

lemma quasi (g : ℕ → ℝ) (K : ℝ) (h : ∀ s t, |g (s+t) - g s - g t| ≤ K) :
    ∃ L : ℝ, ∀ t : ℕ, |g t - t * L| ≤ K := by
  have h' : ∀ s t, |(-g) (s+t) - (-g) s - (-g) t| ≤ K := by
    intro s t
    have := h s t
    rw [← abs_neg] at this
    simp only [Pi.neg_apply]
    convert this using 2; ring
  have b1 := bdd_aux g K h
  have b2 := bdd_aux (-g) K h'
  have s1 : Subadditive (fun n => g n + K) := by
    intro m n; have := abs_le.1 (h m n); simp only; linarith
  have s2 : Subadditive (fun n => (-g) n + K) := by
    intro m n; have := abs_le.1 (h' m n); simp only; linarith
  have t1 := s1.tendsto_lim b1
  have t2 := s2.tendsto_lim b2
  have e : s1.lim + s2.lim = 0 := by
    have t3 := t1.add t2
    have t4 : Filter.Tendsto (fun n : ℕ => (2 * K) / (n:ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine tendsto_nhds_unique t3 (t4.congr fun n => ?_)
    simp only [Pi.neg_apply]; ring
  refine ⟨s1.lim, fun t => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have := abs_le.1 (h 0 0); simp at this ⊢; rw [abs_le]; constructor <;> linarith
  · have l1 := s1.lim_le_div b1 ht.ne'
    have l2 := s2.lim_le_div b2 ht.ne'
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    rw [le_div_iff₀ ht'] at l1 l2
    simp only [Pi.neg_apply] at l2
    have : s2.lim = - s1.lim := by linarith
    rw [this] at l2
    rw [abs_le]; constructor <;> linarith

lemma expForm (f : ℕ → ℝ) (hp : ∀ t, 0 < f t) (K : ℝ)
    (h : ∀ s t, |Real.log (f (s+t)) - Real.log (f s) - Real.log (f t)| ≤ K)
    (h0 : ∀ ε > 0, ∃ t, f t < ε) : DecaysExponentially f := by
  obtain ⟨L, hL⟩ := quasi (fun t => Real.log (f t)) K h
  have key : ∀ t : ℕ, Real.exp (-K) * Real.exp L ^ t ≤ f t ∧ f t ≤ Real.exp K * Real.exp L ^ t := by
    intro t
    have := abs_le.1 (hL t)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    constructor
    · rw [← Real.le_log_iff_exp_le (hp t)]; linarith
    · rw [← Real.log_le_iff_le_exp (hp t)]; linarith
  refine ⟨Real.exp L, Real.exp (-K), Real.exp K, Real.exp_pos _, ?_, Real.exp_pos _,
    Real.exp_pos _, key⟩
  by_contra hc
  push Not at hc
  obtain ⟨t, ht⟩ := h0 (Real.exp (-K)) (Real.exp_pos _)
  have h1 := (key t).1
  have h2 : 1 ≤ Real.exp L ^ t := one_le_pow₀ hc
  nlinarith [Real.exp_pos (-K)]

/-- choose a uniform positive constant over a finite type -/
lemma unif {ι : Type*} [Fintype ι] (p : ι → ℝ → Prop)
    (hm : ∀ i a b, 0 < a → a ≤ b → p i b → p i a) (h : ∀ i, ∃ δ > 0, p i δ) :
    ∃ δ > 0, ∀ i, p i δ := by
  choose d hd hp using h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => hι.elim i⟩
  · obtain ⟨i0, hi0⟩ := Finite.exists_min d
    exact ⟨d i0, hd i0, fun i => hm i _ _ (hd i0) (hi0 i) (hp i)⟩

open Finset Matrix

section cells
variable {n : ℕ}

lemma univDir : (Finset.univ : Finset Dir) = {.up, .down, .left, .right} := rfl

lemma sumDir {M : Type*} [AddCommMonoid M] (f : Dir → M) :
    ∑ d, f d = f .up + f .down + f .left + f .right := by
  rw [univDir, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

lemma Mat_apply (x y : Cell n) : Mat n x y = ∑ d : Dir, if move d x = y then (1/4:ℝ) else 0 := by
  simp only [Mat, Matrix.of_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

lemma Mat_sum (x : Cell n) (f : Cell n → ℝ) : ∑ y, Mat n x y * f y = ∑ d : Dir, f (move d x) / 4 := by
  simp only [Mat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring

lemma Mat_nonneg (x y : Cell n) : 0 ≤ Mat n x y := by
  simp only [Mat, Matrix.of_apply]; positivity

lemma Mat_row (x : Cell n) : ∑ y, Mat n x y = 1 := by
  have := Mat_sum x (fun _ => 1)
  simp only [mul_one] at this
  rw [this, sumDir]; norm_num

lemma Mat_pos_iff (x y : Cell n) : 0 < Mat n x y ↔ ∃ d, move d x = y := by
  simp only [Mat, Matrix.of_apply]
  rw [div_pos_iff_of_pos_right (by norm_num)]
  simp [Finset.card_pos, Finset.Nonempty]

lemma Mat_move (d : Dir) (x : Cell n) : 0 < Mat n x (move d x) := (Mat_pos_iff _ _).2 ⟨d, rfl⟩

lemma fwd_val (a : Fin n) : (fwd a).val = if a.val + 1 < n then a.val + 1 else a.val - 1 := by
  unfold fwd; split_ifs <;> rfl
lemma bwd_val (a : Fin n) : (bwd a).val =
    if 0 < a.val then a.val - 1 else if a.val + 1 < n then a.val + 1 else a.val := by
  unfold bwd; split_ifs <;> rfl

lemma fwd_symm (h : 2 ≤ n) (a : Fin n) : fwd (fwd a) = a ∨ bwd (fwd a) = a := by
  simp only [Fin.ext_iff, fwd_val, bwd_val]
  have := a.2
  split_ifs <;> omega
lemma bwd_symm (h : 2 ≤ n) (a : Fin n) : fwd (bwd a) = a ∨ bwd (bwd a) = a := by
  simp only [Fin.ext_iff, fwd_val, bwd_val]
  have := a.2
  split_ifs <;> omega

lemma move_symm (h : 2 ≤ n) (d : Dir) (x : Cell n) : ∃ d', move d' (move d x) = x := by
  obtain ⟨a, b⟩ := x
  cases d
  · rcases bwd_symm h a with e | e
    · exact ⟨.down, by simp [move, e]⟩
    · exact ⟨.up, by simp [move, e]⟩
  · rcases fwd_symm h a with e | e
    · exact ⟨.down, by simp [move, e]⟩
    · exact ⟨.up, by simp [move, e]⟩
  · rcases bwd_symm h b with e | e
    · exact ⟨.right, by simp [move, e]⟩
    · exact ⟨.left, by simp [move, e]⟩
  · rcases fwd_symm h b with e | e
    · exact ⟨.right, by simp [move, e]⟩
    · exact ⟨.left, by simp [move, e]⟩

lemma Mat_symm (h : 2 ≤ n) (x y : Cell n) (hp : 0 < Mat n x y) : 0 < Mat n y x := by
  obtain ⟨d, rfl⟩ := (Mat_pos_iff _ _).1 hp
  exact (Mat_pos_iff _ _).2 (move_symm h d x)

/-- parity of a cell -/
def par (x : Cell n) : ℕ := (x.1.val + x.2.val) % 2

lemma par_move (h : 2 ≤ n) (d : Dir) (x : Cell n) : par (move d x) = (par x + 1) % 2 := by
  obtain ⟨a, b⟩ := x
  have := a.2; have := b.2
  cases d <;> simp only [par, move, fwd_val, bwd_val] <;> split_ifs <;> omega

lemma four_ite (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s]
    (h1 : ¬ (p ∧ r)) (h2 : ¬ (p ∧ s)) (h3 : ¬ (q ∧ r)) (h4 : ¬ (q ∧ s)) :
    (if p then (1/4:ℝ) else 0) + (if q then (1/4:ℝ) else 0) + (if r then (1/4:ℝ) else 0)
      + (if s then (1/4:ℝ) else 0) ≤ 1/2 := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp only [hp, hq, hr, hs, and_self, and_true, true_and, not_true_eq_false, if_true, if_false]
      at h1 h2 h3 h4 ⊢ <;> norm_num

lemma Mat_le_half (h : 2 ≤ n) (x y : Cell n) : Mat n x y ≤ 1/2 := by
  rw [Mat_apply, sumDir]
  obtain ⟨a, b⟩ := x
  obtain ⟨c, e⟩ := y
  have := a.2; have := b.2
  have h1 : ¬ ((bwd a, b) = (c, e) ∧ (a, bwd b) = (c, e)) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, bwd_val]; split_ifs <;> omega
  have h2 : ¬ ((bwd a, b) = (c, e) ∧ (a, fwd b) = (c, e)) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, bwd_val, fwd_val]; split_ifs <;> omega
  have h3 : ¬ ((fwd a, b) = (c, e) ∧ (a, bwd b) = (c, e)) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, bwd_val, fwd_val]; split_ifs <;> omega
  have h4 : ¬ ((fwd a, b) = (c, e) ∧ (a, fwd b) = (c, e)) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, fwd_val]; split_ifs <;> omega
  exact four_ite _ _ _ _ h1 h2 h3 h4

/-- powers -/
lemma pow_nonneg' (k : ℕ) (x y : Cell n) : 0 ≤ (Mat n ^ k) x y := by
  induction k generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih _ _) (Mat_nonneg _ _)

lemma pow_row (k : ℕ) (x : Cell n) : ∑ y, (Mat n ^ k) x y = 1 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Mat_row, mul_one, ih]

lemma pow_pos_step {k : ℕ} {x z y : Cell n} (h1 : 0 < Mat n x z) (h2 : 0 < (Mat n ^ k) z y) :
    0 < (Mat n ^ (k+1)) x y := by
  rw [pow_succ', Matrix.mul_apply]
  exact Finset.sum_pos' (fun w _ => mul_nonneg (Mat_nonneg _ _) (pow_nonneg' _ _ _))
    ⟨z, Finset.mem_univ _, mul_pos h1 h2⟩

lemma pow_par (h : 2 ≤ n) (k : ℕ) (x y : Cell n) (hne : (Mat n ^ k) x y ≠ 0) :
    par y = (par x + k) % 2 := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hne
    have : x = y := by by_contra hc; simp [hc] at hne
    subst this; simp [par]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at hne
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : 0 < Mat n x z := lt_of_le_of_ne (Mat_nonneg _ _) (Ne.symm (left_ne_zero_of_mul hz))
    obtain ⟨d, rfl⟩ := (Mat_pos_iff _ _).1 h1
    have := ih _ (right_ne_zero_of_mul hz)
    rw [this, par_move h]; omega

/-- Manhattan distance -/
def dst (x y : Cell n) : ℕ := (x.1.val - y.1.val) + (y.1.val - x.1.val)
  + ((x.2.val - y.2.val) + (y.2.val - x.2.val))

lemma pow_pos_of (h : 2 ≤ n) (k : ℕ) (x y : Cell n) (hd : dst x y ≤ k)
    (hp : (dst x y) % 2 = k % 2) : 0 < (Mat n ^ k) x y := by
  induction k generalizing x with
  | zero =>
    have : x = y := by
      simp only [dst] at hd
      ext <;> omega
    subst this; simp
  | succ k ih =>
    have hx1 := x.1.2; have hx2 := x.2.2; have hy1 := y.1.2; have hy2 := y.2.2
    rcases lt_trichotomy x.1.val y.1.val with h1 | h1 | h1
    · refine pow_pos_step (Mat_move .down x) (ih _ ?_ ?_) <;>
      · simp only [dst, move, fwd_val] at *; split_ifs <;> omega
    · rcases lt_trichotomy x.2.val y.2.val with h2 | h2 | h2
      · refine pow_pos_step (Mat_move .right x) (ih _ ?_ ?_) <;>
        · simp only [dst, move, fwd_val] at *; split_ifs <;> omega
      · refine pow_pos_step (Mat_move .right x) (ih _ ?_ ?_) <;>
        · simp only [dst, move, fwd_val] at *; split_ifs <;> omega
      · refine pow_pos_step (Mat_move .left x) (ih _ ?_ ?_) <;>
        · simp only [dst, move, bwd_val] at *; split_ifs <;> omega
    · refine pow_pos_step (Mat_move .up x) (ih _ ?_ ?_) <;>
      · simp only [dst, move, bwd_val] at *; split_ifs <;> omega

/-- uniform lower bound for the 2n-step matrix on a parity class -/
lemma doeblin (h : 2 ≤ n) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y := by
  obtain ⟨δ, hδ, H⟩ := unif (ι := Cell n × Cell n)
    (fun z d => par z.1 = par z.2 → d ≤ (Mat n ^ (2*n)) z.1 z.2)
    (fun i a b _ hab hb hp => hab.trans (hb hp))
    (fun z => by
      by_cases hp : par z.1 = par z.2
      · refine ⟨_, pow_pos_of h (2*n) z.1 z.2 ?_ ?_, fun _ => le_rfl⟩
        · have hx1 := z.1.1.2; have hx2 := z.1.2.2; have hy1 := z.2.1.2; have hy2 := z.2.2.2
          simp only [dst]; omega
        · simp only [dst, par] at *; omega
      · exact ⟨1, one_pos, fun h => absurd h hp⟩)
  exact ⟨min δ (1/2), lt_min hδ (by norm_num), min_le_right _ _,
    fun x y hp => (min_le_left _ _).trans (H (x, y) hp)⟩
end cells

section chain
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- A finite substochastic chain with symmetric support: the survival probability from a state
which has a live neighbour decays exponentially, as soon as some T-step survival is < 1. -/
lemma chain_decay (Q : Matrix Z Z ℝ) (hQ : ∀ z w, 0 ≤ Q z w) (hrow : ∀ z, ∑ w, Q z w ≤ 1)
    (hsym : ∀ z w, 0 < Q z w → 0 < Q w z) (x0 z1 : Z) (h01 : 0 < Q x0 z1)
    (T : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη : η < 1) (hT : ∀ z, ∑ w, (Q ^ T) z w ≤ η) :
    DecaysExponentially (fun t => ∑ w, (Q ^ t) x0 w) := by
  have pnn : ∀ k z w, 0 ≤ (Q ^ k) z w := by
    intro k
    induction k with
    | zero => intro z w; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro z w; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (ih _ _) (hQ _ _)
  set s : ℕ → Z → ℝ := fun t z => ∑ w, (Q ^ t) z w with hs
  have sadd : ∀ t k z, s (t + k) z = ∑ w, (Q ^ t) z w * s k w := by
    intro t k z
    simp only [hs, pow_add, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  have snn : ∀ t z, 0 ≤ s t z := fun t z => Finset.sum_nonneg fun w _ => pnn _ _ _
  have s1 : ∀ z, s 1 z ≤ 1 := by intro z; simpa [hs] using hrow z
  have santi : ∀ z, Antitone fun t => s t z := by
    intro z
    refine antitone_nat_of_succ_le fun t => ?_
    rw [sadd]
    refine Finset.sum_le_sum fun w _ => ?_
    nlinarith [pnn t z w, s1 w]
  have psym : ∀ k z w, 0 < (Q ^ k) z w → 0 < (Q ^ k) w z := by
    intro k
    induction k with
    | zero =>
      intro z w h
      rw [pow_zero, Matrix.one_apply] at h ⊢
      have : z = w := by by_contra hc; simp [hc] at h
      simp [this]
    | succ k ih =>
      intro z w h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      have a1 := lt_of_le_of_ne (pnn k z v) (Ne.symm (left_ne_zero_of_mul hv))
      have a2 := lt_of_le_of_ne (hQ v w) (Ne.symm (right_ne_zero_of_mul hv))
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun u _ => mul_nonneg (hQ _ _) (pnn _ _ _))
        ⟨v, Finset.mem_univ _, mul_pos (hsym _ _ a2) (ih _ _ a1)⟩
  have sge : ∀ k t z w, (Q ^ k) z w * s t w ≤ s t z := by
    intro k t z w
    have e1 : s (k + t) z ≤ s t z := santi z (Nat.le_add_left t k)
    rw [sadd] at e1
    exact (Finset.single_le_sum (f := fun w => (Q ^ k) z w * s t w)
      (fun v _ => mul_nonneg (pnn _ _ _) (snn _ _)) (Finset.mem_univ w)).trans e1
  obtain ⟨δ, hδ, H⟩ := unif (ι := Z)
    (fun w d => (∃ k, 0 < (Q ^ k) x0 w) → ∀ t, d * s t w ≤ s t x0 ∧ d * s t x0 ≤ s t w)
    (fun i a b _ hab hb hk t => ⟨(mul_le_mul_of_nonneg_right hab (snn _ _)).trans (hb hk t).1,
      (mul_le_mul_of_nonneg_right hab (snn _ _)).trans (hb hk t).2⟩)
    (fun w => by
      by_cases hk : ∃ k, 0 < (Q ^ k) x0 w
      · obtain ⟨k, hk⟩ := hk
        refine ⟨min ((Q ^ k) x0 w) ((Q ^ k) w x0), lt_min hk (psym _ _ _ hk), fun _ t => ⟨?_, ?_⟩⟩
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (snn _ _)).trans (sge k t x0 w)
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (snn _ _)).trans (sge k t w x0)
      · exact ⟨1, one_pos, fun h => absurd h hk⟩)
  have spos : ∀ t, 0 < s t x0 := by
    have q2 : ∀ k : ℕ, 0 < (Q ^ (2 * k)) x0 x0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : 0 < (Q ^ 2) x0 x0 := by
          rw [pow_two, Matrix.mul_apply]
          exact Finset.sum_pos' (fun u _ => mul_nonneg (hQ _ _) (hQ _ _))
            ⟨z1, Finset.mem_univ _, mul_pos h01 (hsym _ _ h01)⟩
        rw [mul_add, mul_one, pow_add, Matrix.mul_apply]
        exact Finset.sum_pos' (fun u _ => mul_nonneg (pnn _ _ _) (pnn _ _ _))
          ⟨x0, Finset.mem_univ _, mul_pos ih h2⟩
    intro t
    refine lt_of_lt_of_le ?_ (santi x0 (show t ≤ 2 * t by omega))
    exact Finset.sum_pos' (fun u _ => pnn _ _ _) ⟨x0, Finset.mem_univ _, q2 t⟩
  have up : ∀ t k, δ * s (t + k) x0 ≤ s t x0 * s k x0 := by
    intro t k
    rw [sadd, Finset.mul_sum]
    simp only [hs, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases (pnn t x0 w).eq_or_lt with h | h
    · rw [← h]; simp
    · have := (H w ⟨t, h⟩ k).1
      have := mul_le_mul_of_nonneg_left this h.le
      simp only [hs] at this
      linarith
  have dn : ∀ t k, δ * (s t x0 * s k x0) ≤ s (t + k) x0 := by
    intro t k
    rw [sadd]
    have : δ * (s t x0 * s k x0) = ∑ w, (Q ^ t) x0 w * (δ * s k x0) := by
      rw [← Finset.sum_mul]; simp only [hs]; ring
    rw [this]
    refine Finset.sum_le_sum fun w _ => ?_
    rcases (pnn t x0 w).eq_or_lt with h | h
    · rw [← h]; simp
    · exact mul_le_mul_of_nonneg_left (H w ⟨t, h⟩ k).2 h.le
  have spow : ∀ k z, s (T * k) z ≤ η ^ k := by
    intro k
    induction k with
    | zero => intro z; simp [hs, Matrix.one_apply]
    | succ k ih =>
      intro z
      rw [show T * (k+1) = T + T * k by ring, sadd]
      calc ∑ w, (Q ^ T) z w * s (T * k) w ≤ ∑ w, (Q ^ T) z w * η ^ k :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (pnn _ _ _)
        _ = (∑ w, (Q ^ T) z w) * η ^ k := by rw [Finset.sum_mul]
        _ ≤ η * η ^ k := mul_le_mul_of_nonneg_right (hT z) (by positivity)
        _ = η ^ (k+1) := by ring
  refine expForm _ spos (-Real.log δ) ?_ ?_
  · intro t k
    have a := Real.log_le_log (mul_pos hδ (spos (t+k))) (up t k)
    have b := Real.log_le_log (mul_pos hδ (mul_pos (spos t) (spos k))) (dn t k)
    rw [Real.log_mul hδ.ne' (spos _).ne', Real.log_mul (spos _).ne' (spos _).ne'] at a
    rw [Real.log_mul hδ.ne' (mul_pos (spos _) (spos _)).ne',
      Real.log_mul (spos _).ne' (spos _).ne'] at b
    rw [abs_le]
    constructor <;> linarith
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hη
    exact ⟨T * k, (spow k x0).trans_lt hk⟩
end chain

section avoid
variable {n : ℕ}

/-- joint state is live: same parity, different cells -/
def Live (z : Cell n × Cell n) : Prop := z.1 ≠ z.2 ∧ par z.1 = par z.2
instance (z : Cell n × Cell n) : Decidable (Live z) := by unfold Live; infer_instance

/-- killed two-walker matrix -/
noncomputable def QQ (n : ℕ) : Matrix (Cell n × Cell n) (Cell n × Cell n) ℝ :=
  Matrix.of fun z w => if Live z ∧ Live w then Mat n z.1 w.1 * Mat n z.2 w.2 else 0

lemma QQ_nonneg (z w : Cell n × Cell n) : 0 ≤ QQ n z w := by
  simp only [QQ, Matrix.of_apply]; split_ifs
  · exact mul_nonneg (Mat_nonneg _ _) (Mat_nonneg _ _)
  · exact le_rfl

lemma QQ_le (z w : Cell n × Cell n) : QQ n z w ≤ Mat n z.1 w.1 * Mat n z.2 w.2 := by
  simp only [QQ, Matrix.of_apply]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (Mat_nonneg _ _) (Mat_nonneg _ _)

lemma QQ_row (z : Cell n × Cell n) : ∑ w, QQ n z w ≤ 1 := by
  refine (Finset.sum_le_sum fun w _ => QQ_le z w).trans ?_
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [← Finset.mul_sum, Mat_row, mul_one]; exact le_rfl

lemma QQ_symm (h : 2 ≤ n) (z w : Cell n × Cell n) (hp : 0 < QQ n z w) : 0 < QQ n w z := by
  simp only [QQ, Matrix.of_apply] at hp ⊢
  by_cases hl : Live z ∧ Live w
  · rw [if_pos hl] at hp
    rw [if_pos hl.symm]
    have h1 : 0 < Mat n z.1 w.1 := lt_of_le_of_ne (Mat_nonneg _ _) (Ne.symm (left_ne_zero_of_mul hp.ne'))
    have h2 : 0 < Mat n z.2 w.2 := lt_of_le_of_ne (Mat_nonneg _ _) (Ne.symm (right_ne_zero_of_mul hp.ne'))
    exact mul_pos (Mat_symm h _ _ h1) (Mat_symm h _ _ h2)
  · rw [if_neg hl] at hp; exact absurd hp (lt_irrefl _)

lemma QQpow_nonneg (k : ℕ) (z w : Cell n × Cell n) : 0 ≤ (QQ n ^ k) z w := by
  induction k generalizing z w with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (ih _ _) (QQ_nonneg _ _)

lemma QQpow_le (k : ℕ) (z w : Cell n × Cell n) :
    (QQ n ^ k) z w ≤ (Mat n ^ k) z.1 w.1 * (Mat n ^ k) z.2 w.2 := by
  induction k generalizing w with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul_sum]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    calc (QQ n ^ k) z (a, b) * QQ n (a, b) w
        ≤ ((Mat n ^ k) z.1 a * (Mat n ^ k) z.2 b) * (Mat n a w.1 * Mat n b w.2) :=
          mul_le_mul (ih _) (QQ_le _ _) (QQ_nonneg _ _)
            (mul_nonneg (pow_nonneg' _ _ _) (pow_nonneg' _ _ _))
      _ = _ := by ring

lemma QQpow_dead (k : ℕ) (z w : Cell n × Cell n) (hd : ¬ (Live z ∧ Live w)) :
    (QQ n ^ (k+1)) z w = 0 := by
  by_cases hw : Live w
  · have hz : ¬ Live z := fun h => hd ⟨h, hw⟩
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [QQ, hz]
  · rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    simp [QQ, hw]

lemma QQ_T (h : 2 ≤ n) : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ z, ∑ w, (QQ n ^ (2*n)) z w ≤ η := by
  obtain ⟨δ, hδ, hδ2, H⟩ := doeblin h
  refine ⟨1 - δ * δ, by nlinarith, by nlinarith, fun z => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 1 := ⟨2*n-1, by omega⟩
  by_cases hz : Live z
  · have e1 : ∑ w : Cell n × Cell n, (Mat n ^ (2*n)) z.1 w.1 * (Mat n ^ (2*n)) z.2 w.2 = 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      simp only [← Finset.mul_sum, pow_row, mul_one]
    have e2 : ∑ w, (QQ n ^ (2*n)) z w ≤
        ∑ w : Cell n × Cell n, ((Mat n ^ (2*n)) z.1 w.1 * (Mat n ^ (2*n)) z.2 w.2
          - if w = (z.1, z.1) then δ * δ else 0) := by
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hw
      · rw [hm, QQpow_dead _ _ _ (fun hl => hl.2.1 (by rw [hw])), ← hm, hw]
        have a1 := H z.1 z.1 rfl
        have a2 := H z.2 z.1 hz.2.symm
        have := mul_le_mul a1 a2 hδ.le (hδ.le.trans a1)
        simpa using this
      · rw [sub_zero]; exact QQpow_le _ _ _
    rw [Finset.sum_sub_distrib, e1, Finset.sum_ite_eq' Finset.univ] at e2
    simpa using e2
  · have : ∑ w, (QQ n ^ (2*n)) z w = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [hm]; exact QQpow_dead _ _ _ (fun hl => hz hl.1)
    rw [this]; nlinarith

/-- the survival function by first-step recursion, in counting form -/
noncomputable def cnt (t : ℕ) (x y : Cell n) : ℝ :=
  ∑ ω : Fin t → Dir, ∑ ω' : Fin t → Dir, if ∀ k ≤ t, pos x ω k ≠ pos y ω' k then 1 else 0

lemma pos_zero {t : ℕ} (x : Cell n) (ω : Fin t → Dir) : pos x ω 0 = x := by simp [pos]
lemma pos_cons {t : ℕ} (x : Cell n) (d : Dir) (ω : Fin t → Dir) (k : ℕ) :
    pos x (Fin.cons d ω : Fin (t+1) → Dir) (k+1) = pos (move d x) ω k := by
  simp [pos, List.ofFn_succ]

lemma sum_cons {t : ℕ} (f : (Fin (t+1) → Dir) → ℝ) :
    ∑ ω, f ω = ∑ d, ∑ ω : Fin t → Dir, f (Fin.cons d ω) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Dir)).sum_comp, Fintype.sum_prod_type]
  rfl

lemma cnt_zero (x y : Cell n) : cnt 0 x y = if x ≠ y then 1 else 0 := by
  simp [cnt, pos_zero]

lemma cnt_succ (t : ℕ) (x y : Cell n) :
    cnt (t+1) x y = if x ≠ y then ∑ d, ∑ d', cnt t (move d x) (move d' y) else 0 := by
  have key : ∀ d d' (ω ω' : Fin t → Dir),
      (∀ k ≤ t+1, pos x (Fin.cons d ω : Fin (t+1) → Dir) k ≠ pos y (Fin.cons d' ω' : Fin (t+1) → Dir) k)
        ↔ x ≠ y ∧ ∀ k ≤ t, pos (move d x) ω k ≠ pos (move d' y) ω' k := by
    intro d d' ω ω'
    constructor
    · intro H
      refine ⟨by simpa [pos_zero] using H 0 (Nat.zero_le _), fun k hk => ?_⟩
      have := H (k+1) (by omega)
      rwa [pos_cons, pos_cons] at this
    · rintro ⟨h0, H⟩ k hk
      cases k with
      | zero => simpa [pos_zero] using h0
      | succ k => rw [pos_cons, pos_cons]; exact H k (by omega)
  simp only [cnt]
  rw [sum_cons]
  simp only [sum_cons (t := t), key]
  split_ifs with hxy
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    simp [hxy]
  · simp [hxy]

lemma cnt_eq (h : 2 ≤ n) (t : ℕ) (z : Cell n × Cell n) (hz : Live z) :
    cnt t z.1 z.2 / (4 ^ t * 4 ^ t) = ∑ w, (QQ n ^ t) z w := by
  induction t generalizing z with
  | zero => simp [cnt_zero, hz.1, Matrix.one_apply]
  | succ t ih =>
    have e1 : ∑ w, (QQ n ^ (t+1)) z w = ∑ v, QQ n z v * ∑ w, (QQ n ^ t) v w := by
      simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have e2 : ∀ v, QQ n z v * ∑ w, (QQ n ^ t) v w
        = (Mat n z.1 v.1 * Mat n z.2 v.2) * (cnt t v.1 v.2 / (4 ^ t * 4 ^ t)) := by
      intro v
      by_cases hv : Live v
      · rw [ih v hv]; simp [QQ, hz, hv]
      · have : QQ n z v = 0 := by simp [QQ, hv]
        rw [this, zero_mul]
        by_cases h1 : Mat n z.1 v.1 = 0
        · simp [h1]
        by_cases h2 : Mat n z.2 v.2 = 0
        · simp [h2]
        have p1 := pow_par h 1 z.1 v.1 (by simpa using h1)
        have p2 := pow_par h 1 z.2 v.2 (by simpa using h2)
        have hvv : v.1 = v.2 := by
          by_contra hc
          exact hv ⟨hc, by rw [p1, p2, hz.2]⟩
        have : cnt t v.1 v.2 = 0 := by
          rw [hvv]; cases t with
          | zero => simp [cnt_zero]
          | succ t => simp [cnt_succ]
        rw [this]; simp
    rw [e1, Finset.sum_congr rfl fun v _ => e2 v, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [mul_assoc, ← Finset.mul_sum, Mat_sum]
    rw [cnt_succ, if_pos hz.1, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [pow_succ]; field_simp

variable [NeZero n]
lemma noMeet_eq (t : ℕ) : noMeet n t = cnt t (startA n) (startB n) / (4 ^ t * 4 ^ t) := by
  unfold noMeet cnt
  congr 1
  rw [Finset.card_filter, ← Fintype.sum_prod_type']
  push_cast; rfl

lemma live_start (h : 2 ≤ n) : Live (startA n, startB n) := by
  constructor
  · simp only [startA, startB, ne_eq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]; omega
  · simp only [par, startA, startB, Fin.val_zero]; omega

lemma noMeet_decays (h : 2 ≤ n) : DecaysExponentially (noMeet n) := by
  obtain ⟨η, h0, h1, H⟩ := QQ_T h
  have hl := live_start h
  have hl1 : Live (move .down (startA n), move .up (startB n)) := by
    constructor
    · simp only [startA, startB, move, ne_eq, Prod.mk.injEq, Fin.ext_iff, fwd_val, bwd_val,
        Fin.val_zero]; split_ifs <;> omega
    · rw [par_move h, par_move h, hl.2]
  have := chain_decay (QQ n) QQ_nonneg QQ_row (QQ_symm h) (startA n, startB n)
    (move .down (startA n), move .up (startB n))
    (by simp only [QQ, Matrix.of_apply]; rw [if_pos ⟨hl, hl1⟩]
        exact mul_pos (Mat_move _ _) (Mat_move _ _)) (2*n) η h0 h1 H
  have e : noMeet n = fun t => ∑ w, (QQ n ^ t) (startA n, startB n) w := by
    funext t
    rw [noMeet_eq, ← cnt_eq h t _ hl]
  rw [e]; exact this
end avoid

section askerP
variable {n : ℕ}

lemma powMat_le_one (k : ℕ) (x y : Cell n) : (Mat n ^ k) x y ≤ 1 := by
  rw [← pow_row k x]
  exact Finset.single_le_sum (f := fun y => (Mat n ^ k) x y) (fun z _ => pow_nonneg' _ _ _)
    (Finset.mem_univ y)

/-- contraction of the l1 norm on signed vectors of total mass zero on one parity class -/
lemma contr {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y)
    (f : Cell n → ℝ) (c : ℕ) (hs : ∀ z, f z ≠ 0 → par z = c) (h0 : ∑ z, f z = 0) :
    ∑ j, |(f ᵥ* Mat n ^ (2*n)) j| ≤ (1 - δ) * ∑ z, |f z| := by
  set M := Mat n ^ (2*n) with hM
  let e : Cell n → ℝ := fun j => if par j = c then δ else 0
  have h1 : ∀ j, |(f ᵥ* M) j| ≤ ∑ i, |f i| * (M i j - e j) := by
    intro j
    have : (f ᵥ* M) j = ∑ i, f i * (M i j - e j) := by
      simp only [Matrix.vecMul, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0]
      ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    by_cases hi : f i = 0
    · simp [hi]
    · have hi' := hs i hi
      have : 0 ≤ M i j - e j := by
        simp only [e]; split_ifs with hj
        · linarith [H i j (by rw [hi', hj])]
        · rw [sub_zero]; exact pow_nonneg' _ _ _
      rw [abs_of_nonneg this]
  calc ∑ j, |(f ᵥ* M) j| ≤ ∑ j, ∑ i, |f i| * (M i j - e j) := Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ i, |f i| * (1 - ∑ j, e j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, hM, pow_row]
    _ ≤ ∑ i, |f i| * (1 - δ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : f i = 0
        · simp [hi]
        · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have : e i ≤ ∑ j, e j := Finset.single_le_sum (f := e)
            (fun j _ => by simp only [e]; split_ifs <;> linarith) (Finset.mem_univ i)
          have h2 : e i = δ := by simp [e, hs i hi]
          linarith
    _ = (1 - δ) * ∑ z, |f z| := by rw [← Finset.sum_mul]; ring

lemma nonexp (f : Cell n → ℝ) (r : ℕ) : ∑ j, |(f ᵥ* Mat n ^ r) j| ≤ ∑ z, |f z| := by
  calc ∑ j, |(f ᵥ* Mat n ^ r) j| ≤ ∑ j, ∑ i, |f i| * (Mat n ^ r) i j := by
        refine Finset.sum_le_sum fun j _ => ?_
        simp only [Matrix.vecMul, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg (pow_nonneg' _ _ _)]
    _ = ∑ z, |f z| := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, pow_row, mul_one]

lemma iter (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (r : ℕ) (k : ℕ)
    (f : Cell n → ℝ) (c : ℕ) (hc : c < 2) (hs : ∀ z, f z ≠ 0 → par z = c) (h0 : ∑ z, f z = 0) :
    ∑ j, |(f ᵥ* Mat n ^ (2*n*k + r)) j| ≤ (1 - δ)^k * ∑ z, |f z| := by
  induction k generalizing f with
  | zero => simpa using nonexp f r
  | succ k ih =>
    have e1 : f ᵥ* Mat n ^ (2*n*(k+1) + r) = (f ᵥ* Mat n ^ (2*n)) ᵥ* Mat n ^ (2*n*k + r) := by
      rw [Matrix.vecMul_vecMul, ← pow_add]; congr 2; ring
    rw [e1]
    refine (ih (f ᵥ* Mat n ^ (2*n)) ?_ ?_).trans ?_
    · intro z hz
      simp only [Matrix.vecMul, dotProduct] at hz
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have := pow_par h _ _ _ (right_ne_zero_of_mul hi)
      rw [this, hs i (left_ne_zero_of_mul hi)]; omega
    · simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, pow_row, mul_one, h0]
    · rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (contr hδ H f c hs h0) (pow_nonneg (by linarith) _)

/-- the law after 2t+s steps is close to the law after s steps -/
lemma close (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (x : Cell n) (t s : ℕ) :
    ∑ z, |(Mat n ^ (2*t+s)) x z - (Mat n ^ s) x z| ≤ 2 * (1 - δ)^(s/(2*n)) := by
  let f : Cell n → ℝ := fun z => (Mat n ^ (2*t)) x z - (1 : Matrix (Cell n) (Cell n) ℝ) x z
  have e1 : ∀ z, (Mat n ^ (2*t+s)) x z - (Mat n ^ s) x z
      = (f ᵥ* Mat n ^ (2*n*(s/(2*n)) + s % (2*n))) z := by
    intro z
    rw [Nat.div_add_mod]
    simp only [f, Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [pow_add, Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_apply, one_mul]
  simp only [e1]
  have hsum : ∑ z, |f z| ≤ 2 := by
    calc ∑ z, |f z| ≤ ∑ z, ((Mat n ^ (2*t)) x z + (Mat n ^ 0) x z) := by
          refine Finset.sum_le_sum fun z _ => ?_
          simp only [f]
          have a := pow_nonneg' (2*t) x z
          have b := pow_nonneg' 0 x z
          rw [pow_zero] at b ⊢
          rw [abs_le]; constructor <;> linarith
      _ = 2 := by rw [Finset.sum_add_distrib, pow_row, pow_row]; norm_num
  refine (iter h hδ hδ1 H _ _ f (par x) (Nat.mod_lt _ (by norm_num)) ?_ ?_).trans ?_
  · intro z hz
    by_cases hxz : x = z
    · rw [hxz]
    · have hz' : (Mat n ^ (2*t)) x z ≠ 0 := by simpa [f, Matrix.one_apply, hxz] using hz
      have := pow_par h _ _ _ hz'
      rw [this]; simp only [par]; omega
  · simp only [f, Finset.sum_sub_distrib]
    have := pow_row 0 x
    rw [pow_zero] at this
    rw [pow_row, this, sub_self]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hsum (pow_nonneg (by linarith) _)

lemma pow_half (h : 2 ≤ n) (k : ℕ) (x y : Cell n) : (Mat n ^ (k+1)) x y ≤ 1/2 := by
  rw [pow_succ, Matrix.mul_apply]
  calc ∑ z, (Mat n ^ k) x z * Mat n z y ≤ ∑ z, (Mat n ^ k) x z * (1/2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (Mat_le_half h _ _) (pow_nonneg' _ _ _)
    _ = 1/2 := by rw [← Finset.sum_mul, pow_row, one_mul]

lemma log_diff {p q : ℝ} (hp1 : p ≤ 1/2) (hq1 : q ≤ 1/2) :
    |Real.log (1 - p) - Real.log (1 - q)| ≤ 2 * |p - q| := by
  have key : ∀ a b : ℝ, a ≤ 1/2 → b ≤ 1/2 → Real.log (1 - a) - Real.log (1 - b) ≤ 2 * |a - b| := by
    intro a b ha hb
    have ha' : 0 < 1 - a := by linarith
    have hb' : 0 < 1 - b := by linarith
    rw [← Real.log_div ha'.ne' hb'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans ?_
    rw [div_sub_one hb'.ne', div_le_iff₀ hb']
    have := neg_abs_le (a - b)
    have := abs_nonneg (a - b)
    nlinarith
  rw [abs_le]
  constructor
  · have := key q p hq1 hp1; rw [abs_sub_comm] at this; linarith
  · exact key p q hp1 hq1

lemma geo_bound (T : ℕ) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 - δ)^((i+1)/T) ≤ T / δ := by
  have hθ : 0 ≤ 1 - δ := by linarith
  have h1 : ∀ k : ℕ, ∑ j ∈ Finset.range (T*k), (1-δ)^(j/T) = T * ∑ j ∈ Finset.range k, (1-δ)^j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have : ∀ r ∈ Finset.range T, (1-δ)^((T*k+r)/T) = (1-δ)^k := by
        intro r hr
        rw [Nat.mul_add_div hT, Nat.div_eq_of_lt (Finset.mem_range.1 hr), add_zero]
      rw [Finset.sum_congr rfl this]; simp
  have h2 : ∀ k : ℕ, ∑ j ∈ Finset.range k, (1-δ)^j ≤ 1/δ := by
    intro k
    rw [le_div_iff₀ hδ]
    have := geom_sum_mul (1-δ) k
    have h3 : 0 ≤ (1-δ)^k := pow_nonneg hθ _
    nlinarith
  calc ∑ i ∈ Finset.range m, (1 - δ)^((i+1)/T) ≤ ∑ j ∈ Finset.range (m+1), (1-δ)^(j/T) := by
        rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_right (pow_nonneg hθ _)
    _ ≤ ∑ j ∈ Finset.range (T*(m+1)), (1-δ)^(j/T) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hθ _
        exact Finset.range_mono (Nat.le_mul_of_pos_left _ hT)
    _ = T * ∑ j ∈ Finset.range (m+1), (1-δ)^j := h1 _
    _ ≤ T * (1/δ) := mul_le_mul_of_nonneg_left (h2 _) (Nat.cast_nonneg _)
    _ = T / δ := by ring

variable [NeZero n]

lemma u_apply (t : ℕ) (z : Cell n) : u n t z = (Mat n ^ t) (startA n) z := by
  simp [u]
lemma v_apply (t : ℕ) (z : Cell n) : v n t z = (Mat n ^ t) (startB n) z := by
  simp [v]

/-- u·v at time t -/
noncomputable def aa (n : ℕ) [NeZero n] (t : ℕ) : ℝ :=
  ∑ z, (Mat n ^ t) (startA n) z * (Mat n ^ t) (startB n) z

lemma P_succ (t : ℕ) : P n (t+1) = (1 - aa n (t+1)) * P n t := by
  simp only [P, aa, dotProduct, u_apply, v_apply]

lemma aa_nonneg (t : ℕ) : 0 ≤ aa n t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg' _ _ _) (pow_nonneg' _ _ _)

lemma aa_half (h : 2 ≤ n) (t : ℕ) : aa n (t+1) ≤ 1/2 := by
  calc aa n (t+1) ≤ ∑ z, (Mat n ^ (t+1)) (startA n) z * (1/2) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (pow_half h _ _ _) (pow_nonneg' _ _ _)
    _ = 1/2 := by rw [← Finset.sum_mul, pow_row, one_mul]

lemma aa_close (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (t s : ℕ) :
    |aa n (2*t+s) - aa n s| ≤ 4 * (1 - δ)^(s/(2*n)) := by
  have h1 := close h hδ hδ1 H (startA n) t s
  have h2 := close h hδ hδ1 H (startB n) t s
  simp only [aa]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ z, (|(Mat n ^ (2*t+s)) (startA n) z - (Mat n ^ s) (startA n) z|
            + |(Mat n ^ (2*t+s)) (startB n) z - (Mat n ^ s) (startB n) z|) := by
        refine Finset.sum_le_sum fun z _ => ?_
        set a := (Mat n ^ (2*t+s)) (startA n) z
        set b := (Mat n ^ s) (startA n) z
        set c := (Mat n ^ (2*t+s)) (startB n) z
        set d := (Mat n ^ s) (startB n) z
        have hb0 : 0 ≤ b := pow_nonneg' _ _ _
        have hb1 : b ≤ 1 := powMat_le_one _ _ _
        have hc0 : 0 ≤ c := pow_nonneg' _ _ _
        have hc1 : c ≤ 1 := powMat_le_one _ _ _
        have e : a * c - b * d = (a - b) * c + b * (c - d) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg hb0]
        nlinarith [abs_nonneg (a - b), abs_nonneg (c - d)]
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

lemma P_pos (h : 2 ≤ n) (t : ℕ) : 0 < P n t := by
  induction t with
  | zero => simp [P]
  | succ t ih => rw [P_succ]; exact mul_pos (by linarith [aa_half h t]) ih

lemma P_step (h : 2 ≤ n) (t : ℕ) : 1/2 * P n t ≤ P n (t+1) ∧ P n (t+1) ≤ P n t := by
  rw [P_succ]
  have := P_pos h t
  have := aa_half h t
  have := aa_nonneg (n := n) (t+1)
  constructor <;> nlinarith

lemma P_anti (h : 2 ≤ n) : Antitone (P n) := antitone_nat_of_succ_le fun t => (P_step h t).2

lemma logP (h : 2 ≤ n) (t : ℕ) :
    Real.log (P n t) = ∑ i ∈ Finset.range t, Real.log (1 - aa n (i+1)) := by
  induction t with
  | zero => simp [P]
  | succ t ih =>
    rw [P_succ, Real.log_mul (by linarith [aa_half h t]) (P_pos h t).ne', ih, Finset.sum_range_succ]
    ring

lemma logP_quasi (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (s t : ℕ) :
    |Real.log (P n (2*(s+t))) - Real.log (P n (2*s)) - Real.log (P n (2*t))|
      ≤ 8 * (((2*n : ℕ):ℝ) / δ) := by
  rw [logP h, logP h, logP h, mul_add, Finset.sum_range_add, add_sub_cancel_left,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (2*t), 8 * (1 - δ)^((i+1)/(2*n)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have e : 2*s + i + 1 = 2*s + (i+1) := by ring
        refine (log_diff (aa_half h _) (aa_half h _)).trans ?_
        rw [e]
        linarith [aa_close h hδ hδ1 H s (i+1)]
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geo_bound (2*n) (by omega) hδ hδ1 _) (by norm_num)

lemma par_startB : par (startB n) = par (startA n) := by
  simp only [par, startA, startB, Fin.val_zero]; omega

lemma aa_lower (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (k : ℕ) :
    δ * δ ≤ aa n (k + 2*n) := by
  have low : ∀ x z : Cell n, par z = (par x + k) % 2 → δ ≤ (Mat n ^ (k+2*n)) x z := by
    intro x z hz
    rw [pow_add, Matrix.mul_apply]
    calc δ = ∑ i, (Mat n ^ k) x i * δ := by rw [← Finset.sum_mul, pow_row, one_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (Mat n ^ k) x i = 0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (H i z (by rw [pow_par h _ _ _ hi, hz])) (pow_nonneg' _ _ _)
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun z => (Mat n ^ k) (startA n) z) (by rw [pow_row]; norm_num)
  have hz' := pow_par h _ _ _ hz
  have a1 := low (startA n) z hz'
  have a2 := low (startB n) z (by rw [hz', par_startB])
  calc δ * δ ≤ (Mat n ^ (k+2*n)) (startA n) z * (Mat n ^ (k+2*n)) (startB n) z :=
        mul_le_mul a1 a2 hδ.le (hδ.le.trans a1)
    _ ≤ _ := Finset.single_le_sum
        (f := fun z => (Mat n ^ (k+2*n)) (startA n) z * (Mat n ^ (k+2*n)) (startB n) z)
        (fun z _ => mul_nonneg (pow_nonneg' _ _ _) (pow_nonneg' _ _ _)) (Finset.mem_univ z)

lemma P_upper (h : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/2)
    (H : ∀ x y : Cell n, par x = par y → δ ≤ (Mat n ^ (2*n)) x y) (k : ℕ) :
    P n (k + 2*n) ≤ (1 - δ * δ)^k := by
  induction k with
  | zero =>
    have := P_anti h (Nat.zero_le (0 + 2*n))
    simpa [P] using this
  | succ k ih =>
    rw [show k + 1 + 2*n = (k + 2*n) + 1 by ring, P_succ, pow_succ']
    have a := aa_lower h hδ H (k+1)
    rw [show k + 1 + 2*n = (k + 2*n) + 1 by ring] at a
    exact mul_le_mul (by linarith) ih (P_pos h _).le (by nlinarith)

lemma P_small (h : 2 ≤ n) : ∀ ε > 0, ∃ t, P n (2*t) < ε := by
  obtain ⟨δ, hδ, hδ1, H⟩ := doeblin h
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show 1 - δ * δ < 1 by nlinarith)
  refine ⟨k + n, lt_of_le_of_lt ?_ hk⟩
  exact (P_anti h (by omega)).trans (P_upper h hδ hδ1 H k)

lemma P_decays (h : 2 ≤ n) : DecaysExponentially (P n) := by
  obtain ⟨δ, hδ, hδ1, H⟩ := doeblin h
  obtain ⟨r, A, B, hr0, hr1, hA, hB, key⟩ := expForm (fun t => P n (2*t)) (fun t => P_pos h _) _
    (logP_quasi h hδ hδ1 H) (P_small h)
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hs1 : Real.sqrt r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
  have hsq : ∀ k : ℕ, Real.sqrt r ^ (2*k) = r ^ k := by
    intro k; rw [pow_mul, Real.sq_sqrt hr0.le]
  refine ⟨Real.sqrt r, A/2, B / Real.sqrt r, hs0, hs1, by positivity, by positivity, fun t => ?_⟩
  have hBle : B ≤ B / Real.sqrt r := by
    rw [le_div_iff₀ hs0]; nlinarith
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [hsq]
    have hk := key k
    have : 0 < r ^ k := by positivity
    constructor
    · refine le_trans ?_ hk.1
      nlinarith
    · exact hk.2.trans (mul_le_mul_of_nonneg_right hBle this.le)
  · rw [pow_succ, hsq]
    have hk := key k
    have hst := P_step h (2*k)
    have : 0 < r ^ k := by positivity
    constructor
    · refine le_trans ?_ hst.1
      have : A * r^k * Real.sqrt r ≤ A * r ^ k * 1 :=
        mul_le_mul_of_nonneg_left hs1.le (by positivity)
      have h1 := hk.1
      simp only at h1
      nlinarith
    · refine hst.2.trans (hk.2.trans (le_of_eq ?_))
      field_simp

lemma P_not_pow (h : 3 ≤ n) : ¬ ∃ c : ℝ, ∀ t : ℕ, P n t = c ^ t := by
  rintro ⟨c, hc⟩
  have h2 : 2 ≤ n := by omega
  have a1 : aa n 1 = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [pow_one]
    by_contra hne
    have p1 := (Mat_pos_iff _ _).1
      (lt_of_le_of_ne (Mat_nonneg _ _) (Ne.symm (left_ne_zero_of_mul hne)))
    have p2 := (Mat_pos_iff _ _).1
      (lt_of_le_of_ne (Mat_nonneg _ _) (Ne.symm (right_ne_zero_of_mul hne)))
    obtain ⟨d, rfl⟩ := p1
    obtain ⟨d', e⟩ := p2
    have F1 : (fwd (0 : Fin n)).val = 1 := by
      have h0 : (0 : Fin n).val = 0 := Fin.val_zero n
      rw [fwd_val]; split_ifs <;> omega
    have F2 : (bwd (0 : Fin n)).val = 1 := by
      have h0 : (0 : Fin n).val = 0 := Fin.val_zero n
      rw [bwd_val]; split_ifs <;> omega
    cases d <;> cases d' <;>
      simp only [startA, startB, move, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at e <;> omega
  have hP1 : P n 1 = 1 := by rw [P_succ 0, zero_add, a1]; simp [P]
  have c1 : c = 1 := by have := hc 1; rw [hP1, pow_one] at this; exact this.symm
  obtain ⟨t, ht⟩ := P_small h2 (1/2) (by norm_num)
  rw [hc, c1, one_pow] at ht
  norm_num at ht
end askerP

section two
/-- Check against the matrix printed in the question for grid size two (entries times 4, cells
listed row by row). -/
lemma printed_two : ∀ x y : Cell 2, (Finset.univ.filter fun d : Dir => move d x = y).card
    = (!![0, 2, 2, 0; 2, 0, 0, 2; 2, 0, 0, 2; 0, 2, 2, 0] : Matrix (Fin (2*2)) (Fin (2*2)) ℕ)
      (finProdFinEquiv x) (finProdFinEquiv y) := by
  decide

/-- Check against the matrix printed in the question for grid size three (entries times 4, cells
listed row by row). -/
lemma printed_three : ∀ x y : Cell 3, (Finset.univ.filter fun d : Dir => move d x = y).card
    = (!![0, 2, 0, 2, 0, 0, 0, 0, 0;
          1, 0, 1, 0, 2, 0, 0, 0, 0;
          0, 2, 0, 0, 0, 2, 0, 0, 0;
          1, 0, 0, 0, 2, 0, 1, 0, 0;
          0, 1, 0, 1, 0, 1, 0, 1, 0;
          0, 0, 1, 0, 2, 0, 0, 0, 1;
          0, 0, 0, 2, 0, 0, 0, 2, 0;
          0, 0, 0, 0, 2, 0, 1, 0, 1;
          0, 0, 0, 0, 0, 2, 0, 2, 0] : Matrix (Fin (3*3)) (Fin (3*3)) ℕ)
      (finProdFinEquiv x) (finProdFinEquiv y) := by
  decide +kernel

lemma card_two : ∀ x z : Cell 2, (Finset.univ.filter fun d : Dir => move d x = z).card
    = if par z = (par x + 1) % 2 then 2 else 0 := by decide

lemma Mat_two (x z : Cell 2) : Mat 2 x z = if par z = (par x + 1) % 2 then 1/2 else 0 := by
  simp only [Mat, Matrix.of_apply, card_two]
  split_ifs <;> norm_num

lemma pow_two' (t : ℕ) (x z : Cell 2) :
    (Mat 2 ^ (t+1)) x z = if par z = (par x + (t+1)) % 2 then 1/2 else 0 := by
  induction t generalizing x with
  | zero => simpa using Mat_two x z
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Mat_sum x (fun y => (Mat 2 ^ (t+1)) y z)]
    have : ∀ d : Dir, (Mat 2 ^ (t+1)) (move d x) z / 4
        = (if par z = (par x + (t+1+1)) % 2 then 1/2 else 0) / 4 := by
      intro d
      rw [ih, par_move (le_refl 2)]
      have : ((par x + 1) % 2 + (t+1)) % 2 = (par x + (t+1+1)) % 2 := by omega
      rw [this]
    rw [Finset.sum_congr rfl fun d _ => this d, sumDir]
    ring

lemma aa_two (t : ℕ) : aa 2 (t+1) = 1/2 := by
  simp only [aa, pow_two', par_startB]
  have hA : par (startA 2) = 0 := rfl
  rw [hA, zero_add, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have p1 : par ((0, 0) : Cell 2) = 0 := rfl
  have p2 : par ((0, 1) : Cell 2) = 1 := rfl
  have p3 : par ((1, 0) : Cell 2) = 1 := rfl
  have p4 : par ((1, 1) : Cell 2) = 0 := rfl
  rw [p1, p2, p3, p4]
  rcases Nat.mod_two_eq_zero_or_one (t+1) with e | e <;> rw [e] <;> norm_num

lemma P_two (t : ℕ) : P 2 t = (1/2)^t := by
  induction t with
  | zero => simp [P]
  | succ t ih => rw [P_succ, aa_two, ih, pow_succ]; ring
end two

end OMA_mo_281364_c2_aux

open OMA_mo_281364_c2_aux in
theorem OMA.solution : type_of% @OMA.S_mo_281364_c2.main :=
  ⟨fun _ _ h => ⟨P_decays h, noMeet_decays h⟩, P_two, fun _ _ h => P_not_pow h⟩
