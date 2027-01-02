import OMAStatements.S_oeis_a082449

-- Reduction oeis-a082449.R2 of A082449: Let f(p) = greatest prime divisor of p-1. Sequence gives smallest prime which takes at least n steps to reach 2 when f is iterated
-- Credit: @MonMothma1ABY

/-!
In an increasing prime chain each prime divides the next prime minus one.
An optimal chain minimizes the endpoint for a fixed start and number of steps.
Choose a longest path down from a record, breaking ties in favor of the largest
factor. A failure of the greedy rule along it would put two odd prime factors
q < r under one prime x, with q the deeper one. Thus 2 * q * r ≤ x - 1 and q ≥ 7.

Look back two steps from q. A competing three - step chain ending at m and a
bound on the size of x relative to m yield
  (m - 2) ^ 2 ≤ q ^ 2 * (q + 2),   (x - 1) ^ 2 ≤ 4 * (q + 2) * (m - 2) ^ 2.
Together these force r = q + 2 and (m - 2) ^ 2 = q ^ 2 * r, impossible for a prime r.
The non - strict inequalities matter for the chain 2, 3, 7, 127 and the
competing chain 2, 5, 11, 23.

The first inequality is a short existence question. The second only needs the
third step from 2 and the fourth step from a variable starting prime, since
every suffix of an optimal chain is optimal from its own starting point.
The extra preceding step in the latter comparison retains a constraint that
would be lost by always cutting the chain immediately before the three steps.
-/

namespace OMA.R_oeis_a082449_R2

open OMA.S_oeis_a082449

/-- If an immediate small multiplier fails, allow the first two steps to change.
The proof below covers small starting primes and extensions with a small multiplier. -/
def H1 : Prop :=
  ∀ s u q : ℕ, s.Prime → 41 < s → u.Prime → s ∣ u - 1 → q.Prime → u ∣ q - 1 →
    (∀ k : ℕ, k ^ 2 ≤ q + 2 → ¬ (k * q + 1).Prime) →
    ∃ a b m : ℕ, a.Prime ∧ s ∣ a - 1 ∧ b.Prime ∧ a ∣ b - 1 ∧ m.Prime ∧ b ∣ m - 1 ∧
      (m - 2) ^ 2 ≤ q ^ 2 * (q + 2)

/-- Bound the third prime after 2 in an optimal chain by comparison with
the three steps through 5 and 11 to 23. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : ℕ → ℕ), 8 < n → v 0 = 2 →
    (∀ i < n, (v (i + 1)).Prime ∧ v i ∣ v (i + 1) - 1) →
    (∀ w : ℕ → ℕ, w 0 = 2 →
      (∀ i < n, (w (i + 1)).Prime ∧ w i ∣ w (i + 1) - 1) → v n ≤ w n) →
    (v 3 - 1) ^ 2 ≤ 4 * (v 2 + 2) * (23 - 2) ^ 2

/-- In an optimal chain from any prime, compare the fourth step with
any three-step competitor from the first successor. -/
def H3 : Prop :=
  ∀ (n : ℕ) (v : ℕ → ℕ), 4 < n → (v 0).Prime →
    (∀ i < n, (v (i + 1)).Prime ∧ v i ∣ v (i + 1) - 1) →
    (∀ w : ℕ → ℕ, w 0 = v 0 →
      (∀ i < n, (w (i + 1)).Prime ∧ w i ∣ w (i + 1) - 1) → v n ≤ w n) →
    ∀ a b m : ℕ, a.Prime → v 1 ∣ a - 1 → b.Prime → a ∣ b - 1 → m.Prime → b ∣ m - 1 →
      (v 4 - 1) ^ 2 ≤ 4 * (v 3 + 2) * (m - 2) ^ 2

-- The comparison of the two depths uses the method of
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a082449.R1.H1.lean#L103
-- The existence argument uses the prime progression idea of
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a082449.R1.H2.R1.H1.lean#L79

lemma top_mem {p : ℕ} (hp : 2 < p) : gpf (p - 1) ∈ (p - 1).primeFactors := by
  obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup (p - 1).primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  change gpf (p - 1) = r at he
  exact he.symm ▸ hr

lemma top_le {p q : ℕ} (hq : q ∈ (p - 1).primeFactors) : q ≤ gpf (p - 1) :=
  Finset.le_sup (f := id) hq

lemma child_lt {p q : ℕ} (hq : q ∈ (p - 1).primeFactors) : q < p := by
  have := Nat.le_of_mem_primeFactors hq
  have := (Nat.prime_of_mem_primeFactors hq).two_le
  omega

/-- A recursion budget at least as large as the input never truncates a branch. -/
lemma stable (p : ℕ) : ∀ a b : ℕ, p ≤ a → p ≤ b →
    iterStepsAux a p = iterStepsAux b p ∧ treeDepthAux a p = treeDepthAux b p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro a b ha hb
    by_cases hs : p ≤ 2
    · cases a <;> cases b <;> simp [iterStepsAux, treeDepthAux, hs]
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have eq : ∀ q ∈ (p - 1).primeFactors,
            iterStepsAux a q = iterStepsAux b q ∧ treeDepthAux a q = treeDepthAux b q := by
          intro q hq
          have h := child_lt hq
          exact ih q h a b (by omega) (by omega)
        simp only [iterStepsAux, treeDepthAux, if_neg hs]
        rw [(eq _ (top_mem (by omega : 2 < p))).1,
            Finset.sup_congr rfl (fun q hq => (eq q hq).2)]
        exact ⟨rfl, rfl⟩

lemma recurse {p : ℕ} (h : 2 < p) :
    iterSteps p = 1 + iterSteps (gpf (p - 1)) ∧
    treeDepth p = 1 + (p - 1).primeFactors.sup treeDepth := by
  unfold iterSteps treeDepth
  rw [(stable p p (p + 1) le_rfl (by omega)).1,
      (stable p p (p + 1) le_rfl (by omega)).2]
  rw [iterStepsAux, treeDepthAux, if_neg (by omega : ¬p ≤ 2), if_neg (by omega : ¬p ≤ 2)]
  constructor
  · exact congrArg (1 + ·) (stable _ p _ (child_lt (top_mem h)).le le_rfl).1
  · exact congrArg (1 + ·) (Finset.sup_congr rfl
      (fun q hq => (stable q p q (child_lt hq).le le_rfl).2))

lemma at_two : treeDepth 2 = 0 ∧ iterSteps 2 = 0 := by decide

lemma max_child {p : ℕ} (h : 2 < p) :
    ∃ q ∈ (p - 1).primeFactors, treeDepth p = 1 + treeDepth q := by
  obtain ⟨q, hq, he⟩ := Finset.exists_mem_eq_sup (p - 1).primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) treeDepth
  exact ⟨q, hq, by rw [(recurse h).2, he]⟩

lemma depth_edge {p q : ℕ} (hq : q ∈ (p - 1).primeFactors) :
    1 + treeDepth q ≤ treeDepth p := by
  have h := child_lt hq
  have h2 := (Nat.prime_of_mem_primeFactors hq).two_le
  rw [(recurse (show 2 < p by omega)).2]
  exact Nat.add_le_add_left (Finset.le_sup (f := treeDepth) hq) _

lemma compare_depth (p : ℕ) (hp : p.Prime) : iterSteps p ≤ treeDepth p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases hp.two_le.eq_or_lt with e | h
    · subst p
      exact le_of_eq (at_two.2.trans at_two.1.symm)
    have hm := top_mem h
    rw [(recurse h).1]
    exact (Nat.add_le_add_left (ih _ (child_lt hm) (Nat.prime_of_mem_primeFactors hm)) 1).trans
      (depth_edge hm)

lemma deep (n : ℕ) : ∃ p : ℕ, p.Prime ∧ n ≤ treeDepth p := by
  induction n with
  | zero => exact ⟨2, Nat.prime_two, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨q, hq, hd⟩ := ih
    obtain ⟨p, hp, h, he⟩ := Nat.exists_prime_gt_modEq_one 2 hq.ne_zero
    have hm : q ∈ (p - 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp he.symm, by omega⟩
    have := depth_edge hm
    exact ⟨p, hp, by omega⟩

lemma lower_level (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : k < treeDepth p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ treeDepth q = k := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases hp.two_le.eq_or_lt with he | h
    · subst p
      rw [at_two.1] at hk
      omega
    obtain ⟨q, hm, he⟩ := max_child h
    have hq := Nat.prime_of_mem_primeFactors hm
    have hl := child_lt hm
    by_cases hh : treeDepth q = k
    · exact ⟨q, hq, hl, hh⟩
    obtain ⟨r, hr, hrq, hd⟩ := ih q hl hq (by omega)
    exact ⟨r, hr, hrq.trans hl, hd⟩

lemma record_exists (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ treeDepth p = n ∧
      ∀ q : ℕ, q.Prime → n ≤ treeDepth q → p ≤ q := by
  have hn : {p : ℕ | p.Prime ∧ n ≤ treeDepth p}.Nonempty := deep n
  let p := sInf {p : ℕ | p.Prime ∧ n ≤ treeDepth p}
  have hp : p.Prime ∧ n ≤ treeDepth p := Nat.sInf_mem hn
  have hmin : ∀ q : ℕ, q.Prime → n ≤ treeDepth q → p ≤ q :=
    fun _ hq hd => Nat.sInf_le ⟨hq, hd⟩
  refine ⟨p, hp.1, ?_, hmin⟩
  by_contra h
  obtain ⟨q, hq, hlt, hd⟩ := lower_level p hp.1 n (by omega)
  exact (hmin q hq hd.ge).not_gt hlt

lemma from_record (n p : ℕ) (hp : p.Prime) (hd : treeDepth p = n)
    (hmin : ∀ q : ℕ, q.Prime → n ≤ treeDepth q → p ≤ q) (hg : n ≤ iterSteps p) :
    sInf {q : ℕ | q.Prime ∧ n ≤ iterSteps q} = sInf {q : ℕ | q.Prime ∧ treeDepth q = n} := by
  have ha : {q : ℕ | q.Prime ∧ n ≤ iterSteps q}.Nonempty := ⟨p, hp, hg⟩
  have hb : {q : ℕ | q.Prime ∧ treeDepth q = n}.Nonempty := ⟨p, hp, hd⟩
  have a := Nat.sInf_mem ha
  have b := Nat.sInf_mem hb
  exact (le_antisymm (Nat.sInf_le (s := {q : ℕ | q.Prime ∧ n ≤ iterSteps q}) ⟨hp, hg⟩)
    (hmin _ a.1 (a.2.trans (compare_depth _ a.1)))).trans
    (le_antisymm (hmin _ b.1 b.2.ge) (Nat.sInf_le ⟨hp, hd⟩))

lemma even_pred {p : ℕ} (hp : p.Prime) (h : 2 < p) : 2 ∣ p - 1 := by
  have hmod := hp.eq_two_or_odd
  omega

lemma gap_edge {p q : ℕ} (hp : p.Prime) (hm : q ∈ (p - 1).primeFactors) (h : 2 < q) :
    2 * q + 1 ≤ p := by
  have ht := child_lt hm
  have hd := ((Nat.coprime_primes Nat.prime_two
    (Nat.prime_of_mem_primeFactors hm)).mpr h.ne).mul_dvd_of_dvd_of_dvd
      (even_pred hp (by omega)) (Nat.dvd_of_mem_primeFactors hm)
  have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
  omega

lemma fork_bound {p q r : ℕ} (hp : p.Prime)
    (hq : q ∈ (p - 1).primeFactors) (hr : r ∈ (p - 1).primeFactors) (h : q < r)
    (hd : treeDepth r < treeDepth q) :
    2 ≤ treeDepth q ∧ 7 ≤ q ∧ q + 2 ≤ r ∧ 2 * q * r + 1 ≤ p := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hrp := Nat.prime_of_mem_primeFactors hr
  have h2 := hqp.two_le
  have h3 : 2 < r := by omega
  have hq3 : 2 < q := by
    by_contra! hc
    have : q = 2 := by omega
    rw [this, at_two.1] at hd
    omega
  have ht := (recurse h3).2
  have hqd : 2 ≤ treeDepth q := by omega
  obtain ⟨s, hs, hse⟩ := max_child hq3
  have hsp := Nat.prime_of_mem_primeFactors hs
  have hs3 : 2 < s := by
    rcases hsp.two_le.eq_or_lt with e|e
    · subst s
      rw [at_two.1] at hse
      omega
    exact e
  have hsq := gap_edge hqp hs hs3
  have hqr : q + 2 ≤ r := by
    have := hqp.eq_two_or_odd
    have := hrp.eq_two_or_odd
    omega
  have hl := child_lt hr
  have hc := (Nat.coprime_primes Nat.prime_two hqp).mpr hq3.ne
  have hc' := ((Nat.coprime_primes Nat.prime_two hrp).mpr h3.ne).mul_left
    ((Nat.coprime_primes hqp hrp).mpr h.ne)
  have hdv := hc'.mul_dvd_of_dvd_of_dvd
    (hc.mul_dvd_of_dvd_of_dvd (even_pred hp (by omega))
      (Nat.dvd_of_mem_primeFactors hq)) (Nat.dvd_of_mem_primeFactors hr)
  have := Nat.le_of_dvd (by omega : 0 < p - 1) hdv
  exact ⟨hqd, by omega, hqr, by omega⟩

lemma climb {p : ℕ} {v : ℕ → ℕ} (n : ℕ) (h0 : v 0 = p) (hp : p.Prime)
    (hc : ∀ i < n, (v (i + 1)).Prime ∧ v i ∣ v (i + 1) - 1) :
    (v n).Prime ∧ treeDepth p + n ≤ treeDepth (v n) := by
  induction n with
  | zero => exact h0.symm ▸ (show p.Prime ∧ treeDepth p + 0 ≤ treeDepth p from ⟨hp, le_rfl⟩)
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih (fun i hi => hc i (by omega))
    obtain ⟨hp', hd⟩ := hc n (by omega)
    have := hp'.two_le
    have h := depth_edge (p := v (n + 1)) (q := v n)
      (Nat.mem_primeFactors.mpr ⟨ha, hd, by omega⟩)
    exact ⟨hp', by omega⟩

lemma critical_edge (p : ℕ) (hp : p.Prime) (h : 2 < p) :
    ∃ q ∈ (p - 1).primeFactors, treeDepth p = 1 + treeDepth q ∧
      (q = gpf (p - 1) ∨ (2 ≤ treeDepth q ∧ 7 ≤ q ∧ ∃ r : ℕ, r.Prime ∧ q + 2 ≤ r ∧ 2 * q * r + 1 ≤ p)) := by
  have hr := top_mem h
  by_cases he : treeDepth p = 1 + treeDepth (gpf (p - 1))
  · exact ⟨_, hr, he, Or.inl rfl⟩
  obtain ⟨q, hq, hd⟩ := max_child h
  have hqr : q < gpf (p - 1) :=
    (top_le hq).lt_of_ne (fun eq => he (by rw [← eq, hd]))
  have hl := depth_edge hr
  have hh : treeDepth (gpf (p - 1)) < treeDepth q := by omega
  obtain ⟨hqd, hq7, hrs, hsize⟩ := fork_bound hp hq hr hqr hh
  exact ⟨q, hq, hd, Or.inr ⟨hqd, hq7, _, Nat.prime_of_mem_primeFactors hr, hrs, hsize⟩⟩

/-- Resolve ties by following the largest prime factor, so a different choice
certifies a strict depth loss and supplies a larger prime factor. -/
lemma longest (p : ℕ) (hp : p.Prime) (n : ℕ) (hd : treeDepth p = n) :
    ∃ v : ℕ → ℕ, v 0 = 2 ∧ v n = p ∧
      (∀ i ≤ n, (v i).Prime ∧ treeDepth (v i) = i) ∧
      (∀ i < n, v i ∣ v (i + 1) - 1 ∧
        (v i = gpf (v (i + 1) - 1) ∨
          (2 ≤ treeDepth (v i) ∧ 7 ≤ v i ∧ ∃ r : ℕ, r.Prime ∧ v i + 2 ≤ r ∧ 2 * v i * r + 1 ≤ v (i + 1)))) := by
  induction n generalizing p with
  | zero =>
    have he : 2 = p := by
      rcases hp.two_le.eq_or_lt with he | h
      · exact he
      have := (recurse h).2
      omega
    subst p
    exact ⟨fun _ => 2, rfl, rfl, fun i hi => ⟨Nat.prime_two, by
      change treeDepth 2 = i
      rw [at_two.1]
      omega⟩, fun _ hi => absurd hi (by omega)⟩
  | succ n ih =>
    have h : 2 < p := by
      rcases hp.two_le.eq_or_lt with he | h
      · subst p
        rw [at_two.1] at hd
        omega
      exact h
    obtain ⟨q, hq, hqd, hstep⟩ := critical_edge p hp h
    obtain ⟨v, h0, hn, ha, hb⟩ := ih q (Nat.prime_of_mem_primeFactors hq) (by omega)
    let w : ℕ → ℕ := fun i => if i ≤ n then v i else p
    refine ⟨w, by simp [w, h0], by simp [w], ?_, ?_⟩
    · intro i hi
      by_cases hi' : i ≤ n
      · simpa only [w, if_pos hi'] using ha i hi'
      have he : i = n + 1 := by omega
      subst i
      simp [w, hp, hd]
    · intro i hi
      by_cases hi' : i < n
      · have h1 : i + 1 ≤ n := hi'
        simpa only [w, if_pos hi'.le, if_pos h1] using hb i hi'
      have he : i = n := by omega
      subst i
      simp only [w, le_refl, if_true, hn, Nat.not_succ_le_self, if_false]
      exact ⟨Nat.dvd_of_mem_primeFactors hq, hstep⟩

lemma no_square {q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (hlt : q < r)
    (he : a ^ 2 = q ^ 2 * r) : False := by
  have hd : r ∣ a ^ 2 := he.symm ▸ (dvd_mul_left r (q ^ 2))
  have ha : r ∣ a := hr.dvd_of_dvd_pow hd
  obtain ⟨b, hb⟩ := ha
  have hi : q ^ 2 = r * b ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hr.pos
    rw [← he, hb]
    ring
  have hq' := hr.dvd_of_dvd_pow (show r ∣ q ^ 2 by rw [hi]; exact dvd_mul_right _ _)
  exact hlt.not_ge (Nat.le_of_dvd hq.pos hq')

lemma exclude_large {q x r m : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqr : q + 2 ≤ r) (hx : 2 * q * r + 1 ≤ x)
    (hm : (m - 2) ^ 2 ≤ q ^ 2 * (q + 2)) (hb : (x - 1) ^ 2 ≤ 4 * (q + 2) * (m - 2) ^ 2) : False := by
  have ht := hq.two_le
  have h1 : 2 * q * (q + 2) ≤ 2 * q * r := Nat.mul_le_mul_left (2 * q) hqr
  have h2 : 2 * q * r ≤ x - 1 := by omega
  have ha : (2 * q * (q + 2)) ^ 2 ≤ 4 * (q + 2) * (m - 2) ^ 2 :=
    (Nat.pow_le_pow_left (h1.trans h2) 2).trans hb
  have hp : (2 * q * (q + 2)) ^ 2 = 4 * (q + 2) * (q ^ 2 * (q + 2)) := by ring
  have he : (m - 2) ^ 2 = q ^ 2 * (q + 2) := by
    rw [hp] at ha
    exact le_antisymm hm (Nat.le_of_mul_le_mul_left ha (by omega))
  have h3 : 2 * q * r ≤ 2 * q * (q + 2) := by
    rw [he, ← hp] at hb
    by_contra! h
    have hu : 2 * q * (q + 2) < x - 1 := h.trans_le h2
    nlinarith
  have h4 : r ≤ q + 2 := Nat.le_of_mul_le_mul_left h3 (by omega)
  have heq : r = q + 2 := by omega
  apply no_square (a := m - 2) hq hr (by omega)
  rw [heq]
  exact he

lemma edge_lift {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q - 1) :
    1 + treeDepth p ≤ treeDepth q := by
  have := hq.two_le
  exact depth_edge (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩)

lemma certificate {s q : ℕ} (l a b m : ℕ)
    (pa : a.Prime) (da : s ∣ a - 1) (pb : b.Prime) (db : a ∣ b - 1)
    (pm : m.Prime) (dm : b ∣ m - 1) (h : (m - 2) ^ 2 ≤ l ^ 2 * (l + 2)) (hl : l ≤ q) :
    ∃ i j y : ℕ, i.Prime ∧ s ∣ i - 1 ∧ j.Prime ∧ i ∣ j - 1 ∧ y.Prime ∧ j ∣ y - 1 ∧
      (y - 2) ^ 2 ≤ q ^ 2 * (q + 2) := by
  exact ⟨a, b, m, pa, da, pb, db, pm, dm, h.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) (Nat.add_le_add_right hl 2))⟩

lemma small_starts {s : ℕ} (hs : s.Prime) (ht : 2 < s) (hl : s ≤ 41) :
    s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 17 ∨ s = 19 ∨
    s = 23 ∨ s = 29 ∨ s = 31 ∨ s = 37 ∨ s = 41 := by
  interval_cases s <;> norm_num at hs <;> norm_num

set_option maxHeartbeats 1800000 in
lemma short_chain (h1 : H1) {s u q : ℕ} (hs : s.Prime) (hu : u.Prime)
    (hsu : s ∣ u - 1) (hq : q.Prime) (huq : u ∣ q - 1) (hl : 7 ≤ q) :
    ∃ a b m : ℕ, a.Prime ∧ s ∣ a - 1 ∧ b.Prime ∧ a ∣ b - 1 ∧ m.Prime ∧ b ∣ m - 1 ∧
      (m - 2) ^ 2 ≤ q ^ 2 * (q + 2) := by
  rcases hs.two_le.eq_or_lt with he | ht
  · subst s
    refine ⟨5, 11, 23, by norm_num, by decide, by norm_num, by decide, by norm_num, by decide, ?_⟩
    calc
      (23 - 2) ^ 2 = 7 ^ 2 * (7 + 2) := by decide
      _ ≤ q ^ 2 * (q + 2) := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) (Nat.add_le_add_right hl 2)
  have hu' := gap_edge hu (q := s)
    (Nat.mem_primeFactors.mpr ⟨hs, hsu, by have := hu.two_le; omega⟩) ht
  have hq' := gap_edge hq (q := u)
    (Nat.mem_primeFactors.mpr ⟨hu, huq, by have := hq.two_le; omega⟩) (by omega)
  by_cases small : s ≤ 41
  · have hpar := hu.eq_two_or_odd
    have hqpar := hq.eq_two_or_odd
    rcases small_starts hs ht small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply certificate (s := 3) (q := q) 15 7 29 59 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      omega
    · apply certificate (s := 5) (q := q) 23 11 23 47 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      omega
    · apply certificate (s := 7) (q := q) 59 43 173 347 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 15 := by omega
      rcases hcases with rfl
      · exact (by norm_num : ¬Nat.Prime 15) hu
    · apply certificate (s := 11) (q := q) 47 23 47 283 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      omega
    · apply certificate (s := 13) (q := q) 107 53 107 643 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 27 := by omega
      rcases hcases with rfl
      · exact (by norm_num : ¬Nat.Prime 27) hu
    · apply certificate (s := 17) (q := q) 207 103 619 2477 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 35 ∨ u = 69 := by omega
      rcases hcases with rfl | rfl
      · exact (by norm_num : ¬Nat.Prime 35) hu
      · exact (by norm_num : ¬Nat.Prime 69) hu
    · apply certificate (s := 19) (q := q) 383 191 383 4597 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 39 ∨ u = 77 ∨ u = 115 ∨ u = 153 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact (by norm_num : ¬Nat.Prime 39) hu
      · exact (by norm_num : ¬Nat.Prime 77) hu
      · exact (by norm_num : ¬Nat.Prime 115) hu
      · exact (by norm_num : ¬Nat.Prime 153) hu
    · apply certificate (s := 23) (q := q) 283 47 283 1699 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 47 ∨ u = 93 ∨ u = 139 := by omega
      rcases hcases with rfl | rfl | rfl
      · have he : q = 95 ∨ q = 189 := by omega
        rcases he with rfl | rfl <;> norm_num at hq
      · exact (by norm_num : ¬Nat.Prime 93) hu
      · have he : q = 279 := by omega
        rcases he with rfl
        norm_num at hq
    · apply certificate (s := 29) (q := q) 467 59 709 2837 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 59 ∨ u = 117 ∨ u = 175 := by omega
      rcases hcases with rfl | rfl | rfl
      · have he : q = 119 ∨ q = 237 ∨ q = 355 := by omega
        rcases he with rfl | rfl | rfl <;> norm_num at hq
      · exact (by norm_num : ¬Nat.Prime 117) hu
      · exact (by norm_num : ¬Nat.Prime 175) hu
    · apply certificate (s := 31) (q := q) 623 683 1367 10937 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 63 ∨ u = 125 ∨ u = 187 ∨ u = 249 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact (by norm_num : ¬Nat.Prime 63) hu
      · exact (by norm_num : ¬Nat.Prime 125) hu
      · exact (by norm_num : ¬Nat.Prime 187) hu
      · exact (by norm_num : ¬Nat.Prime 249) hu
    · apply certificate (s := 37) (q := q) 1187 149 1193 7159 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      by_contra! low
      have hcases : u = 75 ∨ u = 149 ∨ u = 223 ∨ u = 297 ∨ u = 371 ∨ u = 445 ∨ u = 519 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : ¬Nat.Prime 75) hu
      · have he : q = 299 ∨ q = 597 ∨ q = 895 := by omega
        rcases he with rfl | rfl | rfl <;> norm_num at hq
      · have he : q = 447 ∨ q = 893 := by omega
        rcases he with rfl | rfl <;> norm_num at hq
      · exact (by norm_num : ¬Nat.Prime 297) hu
      · exact (by norm_num : ¬Nat.Prime 371) hu
      · exact (by norm_num : ¬Nat.Prime 445) hu
      · exact (by norm_num : ¬Nat.Prime 519) hu
    · apply certificate (s := 41) (q := q) 167 83 499 1997 (by norm_num) (by decide)
        (by norm_num) (by decide) (by norm_num) (by decide) (by decide)
      omega
  by_cases cheap : ∃ k : ℕ, k ^ 2 ≤ q + 2 ∧ (k * q + 1).Prime
  · obtain ⟨k, hk, hp⟩ := cheap
    refine ⟨u, q, k * q + 1, hu, hsu, hq, huq, hp, by simp, ?_⟩
    calc
      (k * q + 1 - 2) ^ 2 ≤ (k * q) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = q ^ 2 * k ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  exact h1 s u q hs (by omega) hu hsu hq huq (fun k hk hp => cheap ⟨k, hk, hp⟩)

lemma terminal_bound {x m q : ℕ} (hm : 3 ≤ m) (hx : x ≤ m) :
    (x - 1) ^ 2 ≤ 4 * (q + 2) * (m - 2) ^ 2 := by
  have h : x - 1 ≤ 2 * (m - 2) := by omega
  calc
    _ ≤ (2 * (m - 2)) ^ 2 := Nat.pow_le_pow_left h _
    _ = 4 * (m - 2) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma path_growth {n : ℕ} (v : ℕ → ℕ)
    (ha : ∀ i ≤ n, (v i).Prime ∧ treeDepth (v i) = i)
    (hb : ∀ i < n, v i ∣ v (i + 1) - 1) {i : ℕ} (hi : 1 ≤ i)
    (d : ℕ) (hd : i + d ≤ n) : 2 ^ d * (v i + 1) ≤ v (i + d) + 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    obtain ⟨hp, ht⟩ := ha (i + d) (by omega)
    have hu := (ha (i + d + 1) hd).1
    have h3 : 2 < v (i + d) := by
      rcases hp.two_le.eq_or_lt with e|h
      · rw [← e, at_two.1] at ht
        omega
      exact h
    have hg := gap_edge hu (q := v (i + d))
      (Nat.mem_primeFactors.mpr ⟨hp, hb (i + d) hd, by have := hu.two_le; omega⟩) h3
    have hh := ih (by omega)
    change 2 ^ (d + 1) * (v i + 1) ≤ v (i + d + 1) + 1
    rw [pow_succ', Nat.mul_assoc]
    omega

/-- A fork at height i imposes a cost even after any number of further steps. -/
lemma fork_cost {n i : ℕ} (v : ℕ → ℕ)
    (ha : ∀ j ≤ n, (v j).Prime ∧ treeDepth (v j) = j)
    (hb : ∀ j < n, v j ∣ v (j + 1) - 1) (hi : i < n) (hi2 : 2 ≤ i)
    {r : ℕ} (hr : v i + 2 ≤ r) (hx : 2 * v i * r + 1 ≤ v (i + 1)) :
    2 ^ (n + i + 2) ≤ v n + 1 := by
  obtain ⟨hp, hd⟩ := ha 1 (by omega)
  have h4 : 4 ≤ v 1 + 1 := by
    rcases hp.two_le.eq_or_lt with e|h
    · rw [← e, at_two.1] at hd
      omega
    omega
  have h := path_growth v ha hb (i := 1) le_rfl (i - 1) (by omega)
  rw [show 1 + (i - 1) = i by omega] at h
  have hq : 2 ^ (i + 1) ≤ v i + 1 := by
    rw [show i + 1 = i - 1 + 2 by omega, pow_add]
    exact (Nat.mul_le_mul_left _ h4).trans h
  have hl : 2 * (v i + 1) ^ 2 ≤ v (i + 1) + 1 := by
    have hu := Nat.mul_le_mul_left (2 * v i) hr
    nlinarith
  have hf : 2 ^ (2 * i + 3) ≤ v (i + 1) + 1 := by
    rw [show 2 * i + 3 = 1 + (i + 1) * 2 by omega, pow_add, pow_one, pow_mul]
    exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq 2)).trans hl
  have htop := path_growth v ha hb (i := i + 1) (by omega) (n - (i + 1)) (by omega)
  rw [show i + 1 + (n - (i + 1)) = n by omega] at htop
  rw [show n + i + 2 = n - (i + 1) + (2 * i + 3) by omega, pow_add]
  exact (Nat.mul_le_mul_left _ hf).trans htop

set_option maxHeartbeats 800000 in
lemma short_record {n : ℕ} (hn : n ≤ 8) (p : ℕ)
    (hmin : ∀ y : ℕ, y.Prime → n ≤ treeDepth y → p ≤ y) :
    p + 1 < 2 ^ (n + 4) := by
  let w : ℕ → ℕ := fun i =>
    if i = 0 then 2 else if i = 1 then 5 else if i = 2 then 11 else
    if i = 3 then 89 else if i = 4 then 179 else if i = 5 then 359 else
    if i = 6 then 719 else if i = 7 then 1439 else 2879
  have hw : ∀ i < n, (w (i + 1)).Prime ∧ w i ∣ w (i + 1) - 1 := by
    intro i hi
    have hi8 : i < 8 := by omega
    interval_cases i <;> norm_num [w]
  obtain ⟨hp, hd⟩ := climb (p := 2) (v := w) n rfl Nat.prime_two hw
  have hu := hmin _ hp (by omega)
  have h : w n + 1 < 2 ^ (n + 4) := by interval_cases n <;> norm_num [w]
  omega

lemma three_min {a b m : ℕ} (pa : a.Prime) (da : 2 ∣ a - 1)
    (pb : b.Prime) (db : a ∣ b - 1) (pm : m.Prime) (dm : b ∣ m - 1) : 23 ≤ m := by
  have ha := pa.two_le
  have hb := pb.two_le
  have hm := pm.two_le
  have hba := gap_edge pb (q := a) (Nat.mem_primeFactors.mpr ⟨pa, db, by omega⟩) (by omega)
  have hmb := gap_edge pm (q := b) (Nat.mem_primeFactors.mpr ⟨pb, dm, by omega⟩) (by omega)
  have hb' := pb.eq_two_or_odd
  have hm' := pm.eq_two_or_odd
  have h9 : b ≠ 9 := by
    intro e
    subst b
    exact (by decide : ¬Nat.Prime 9) pb
  have h15 : m ≠ 15 := by
    intro e
    subst m
    exact (by decide : ¬Nat.Prime 15) pm
  by_contra! h
  have he : b = 7 := by omega
  subst b
  omega

/-- If the comparison is inside the chain, a cheaper suffix would improve the
whole endpoint. At the last position minimality gives the comparison directly. -/
lemma bound_at (h2 : H2) (h3 : H3) {n j : ℕ} (v : ℕ → ℕ) (h0 : v 0 = 2) (hn : 8 < n) (hj : j + 3 ≤ n)
    (ha : ∀ i ≤ n, (v i).Prime ∧ treeDepth (v i) = i)
    (hb : ∀ i < n, v i ∣ v (i + 1) - 1)
    (hmin : ∀ y : ℕ, y.Prime → n ≤ treeDepth y → v n ≤ y)
    {a b m : ℕ} (pa : a.Prime) (da : v j ∣ a - 1) (pb : b.Prime)
    (db : a ∣ b - 1) (pm : m.Prime) (dm : b ∣ m - 1) :
    (v (j + 3) - 1) ^ 2 ≤ 4 * (v (j + 2) + 2) * (m - 2) ^ 2 := by
  obtain ⟨pj, dj⟩ := ha j (by omega)
  rcases hj.eq_or_lt with he | ht
  · have hA := edge_lift pj pa da
    have hB := edge_lift pa pb db
    have hC := edge_lift pb pm dm
    have hM : v n ≤ m := hmin m pm (by omega)
    have hm : 3 ≤ m := by
      rcases pm.two_le.eq_or_lt with h | h
      · subst m
        rw [at_two.1] at hC
        omega
      exact h
    exact terminal_bound hm (by rw [he]; exact hM)
  cases j with
  | zero =>
    have hm : 23 ≤ m := three_min pa (by rw [h0] at da; exact da) pb db pm dm
    have hopt : ∀ w : ℕ → ℕ, w 0 = 2 →
        (∀ i < n, (w (i + 1)).Prime ∧ w i ∣ w (i + 1) - 1) → v n ≤ w n := by
      intro w hw hc
      obtain ⟨pw, dw⟩ := climb n hw Nat.prime_two hc
      exact hmin _ pw (by omega)
    have h := h2 n v hn h0 (fun i hi => ⟨(ha _ hi).1, hb i hi⟩) hopt
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  | succ j =>
    let u : ℕ → ℕ := fun i => v (j + i)
    obtain ⟨pt, dt⟩ := ha j (by omega)
    have hu : ∀ i < n - j, (u (i + 1)).Prime ∧ u i ∣ u (i + 1) - 1 :=
      fun i hi => ⟨(ha (j + i + 1) (by omega)).1, hb (j + i) (by omega)⟩
    have hu' : ∀ w : ℕ → ℕ, w 0 = u 0 →
        (∀ i < n - j, (w (i + 1)).Prime ∧ w i ∣ w (i + 1) - 1) → u (n - j) ≤ w (n - j) := by
      intro w hw hc
      obtain ⟨pw, dw⟩ := climb (p := v j) (n - j) hw pt hc
      unfold u
      rw [Nat.add_sub_of_le (by omega : j ≤ n)]
      exact hmin _ pw (by omega)
    exact h3 (n - j) u (by omega) pt hu hu' a b m pa da pb db pm dm

lemma path_greedy {n : ℕ} (hy : 8 < n → H1 ∧ H2 ∧ H3) (v : ℕ → ℕ)
    (ha : ∀ i ≤ n, (v i).Prime ∧ treeDepth (v i) = i)
    (hb : ∀ i < n, v i ∣ v (i + 1) - 1 ∧
        (v i = gpf (v (i + 1) - 1) ∨
          (2 ≤ treeDepth (v i) ∧ 7 ≤ v i ∧ ∃ r : ℕ, r.Prime ∧ v i + 2 ≤ r ∧ 2 * v i * r + 1 ≤ v (i + 1))))
    (hmin : ∀ y : ℕ, y.Prime → n ≤ treeDepth y → v n ≤ y)
    (h0 : v 0 = 2) (i : ℕ) (hi : i < n) : v i = gpf (v (i + 1) - 1) := by
  rcases (hb i hi).2 with hg | ⟨hd2, hl, r, hr, hrq, hx⟩
  · exact hg
  have hi2 : 2 ≤ i := by
    have hd := (ha i hi.le).2
    omega
  have hn : 8 < n := by
    by_contra! hsmall
    have hh := fork_cost v ha (fun k hk => (hb k hk).1) hi hi2 hrq hx
    have hu := short_record hsmall (v n) hmin
    have he : (2 : ℕ) ^ (n + 4) ≤ 2 ^ (n + i + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (he.trans hh).not_gt hu
  obtain ⟨h1, h2, h3⟩ := hy hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 2 := ⟨i - 2, by omega⟩
  obtain ⟨a, b, m, pa, da, pb, db, pm, dm, hbd⟩ :=
    short_chain h1 (ha j (by omega)).1 (ha (j + 1) (by omega)).1 (hb j (by omega)).1
      (ha (j + 2) (by omega)).1 (hb (j + 1) (by omega)).1 hl
  have hx' := bound_at h2 h3 v h0 hn (j := j) (by omega) ha (fun k hk => (hb k hk).1)
    hmin pa da pb db pm dm
  exact False.elim (exclude_large (ha (j + 2) (by omega)).1 hr hrq hx hbd hx')

lemma close_level (n : ℕ) (hy : 8 < n → H1 ∧ H2 ∧ H3) :
    sInf {p : ℕ | Nat.Prime p ∧ n ≤ iterSteps p} =
      sInf {p : ℕ | Nat.Prime p ∧ treeDepth p = n} := by
  obtain ⟨p, hp, hd, hmin⟩ := record_exists n
  apply from_record n p hp hd hmin
  obtain ⟨v, h0, hn, ha, hb⟩ := longest p hp n hd
  have hm : ∀ y : ℕ, y.Prime → n ≤ treeDepth y → v n ≤ y := by rw [hn]; exact hmin
  have hstep := path_greedy hy v ha hb hm h0
  have hg : ∀ i ≤ n, iterSteps (v i) = i := by
    intro i hi
    induction i with
    | zero => rw [h0, at_two.2]
    | succ i ih =>
      obtain ⟨hvp, hvd⟩ := ha (i + 1) hi
      have hv : 2 < v (i + 1) := by
        rcases hvp.two_le.eq_or_lt with he | he
        · rw [← he, at_two.1] at hvd
          omega
        exact he
      rw [(recurse hv).1, ← hstep i hi, ih (by omega), Nat.add_comm]
  rw [← hn, hg n le_rfl]

/-- The cost of a fork alone settles the first nine terms, including index zero. -/
lemma through_eight (n : ℕ) (hn : n ≤ 8) :
    sInf {p : ℕ | Nat.Prime p ∧ n ≤ iterSteps p} =
      sInf {p : ℕ | Nat.Prime p ∧ treeDepth p = n} :=
  close_level n (fun h => False.elim (hn.not_gt h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a082449.main := by
  intro h1 h2 h3 n
  rcases le_or_gt n 8 with hn | hn
  · exact through_eight n hn
  exact close_level n (fun _ => ⟨h1, h2, h3⟩)

end OMA.R_oeis_a082449_R2
