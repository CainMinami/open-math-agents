import OMAStatements.S_oeis_a329181

/-!
# Block complexity of the smaller middle divisors in A329181

Source: https://oeis.org/A329181
Credit: @winsid96

In any infinite composite trajectory, every length L occurs with at
least L+1 distinct words of smaller middle divisors. In particular
these divisors cannot be eventually periodic. No bound on them or
periodicity assumption on the digit counts is needed.

Write n = d e with d the smaller middle divisor. Take two different
starts x, y at which the number of digits of e never decreases below
its starting value. Let r be the excess of the second starting length
over the first and multiply the first trajectory by 10^r to compare.
While the d words match, the aligned suffixes have equal integer parts
in units of the second starting power of ten. This holds initially
since both parts are zero. It aligns the digit lengths, so both
concatenations add the same multiple of that power. Taking a quotient
by the common next d preserves equality of integer parts.

Thus the distance between aligned iterates is divided by d at each
step. The initial distance is positive since a nontrivial decimal
rescaling makes 2d a divisor below the root. It is less than 10y.
This bounds the product along any matching block. A finite
Morse–Hedlund argument turns this into a lower bound on the number
of distinct blocks, using L+1 starting positions as above.

H1 asks to rule out infinitely many visits to n ≤ d³ on a composite
trajectory. Outside this range e must be a prime greater than d².
H2 asks for low block complexity at some length in the resulting
prime chain. Both hypotheses remain open.

The counting argument adapts our earlier reduction of MO 239057.
The central divisor comparison builds on a desk argument by @vavo.
-/

namespace OMA.R_oeis_a329181_R1

open OMA.S_oeis_a329181

section

lemma belowMid {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) (hs : m * m ≤ n) :
    m ≤ midDiv n := by
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, hs⟩ :
      m ∈ n.divisors.filter (fun d => d * d ≤ n))

lemma midSpec {n : ℕ} (hn : 0 < n) :
    0 < midDiv n ∧ midDiv n ∣ n ∧ midDiv n * midDiv n ≤ n := by
  have pos := belowMid (m := 1) hn (one_dvd _) (by omega)
  have mem : 1 ∈ n.divisors.filter (fun d => d * d ≤ n) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hn.ne'⟩, by omega⟩
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup _ ⟨1, mem⟩ id
  change midDiv n = d at heq
  obtain ⟨hd1, hd2⟩ := Finset.mem_filter.mp hd
  exact ⟨pos, heq.symm ▸ (Nat.mem_divisors.mp hd1).1, heq.symm ▸ hd2⟩

lemma two_le_mid {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) : 2 ≤ midDiv n := by
  rw [Nat.prime_def_le_sqrt] at hc
  push Not at hc
  obtain ⟨m, hm, hs, hd⟩ := hc hn
  exact hm.trans (belowMid (by omega) hd (Nat.le_sqrt.mp hs))

lemma step_gt {n : ℕ} (hn : 0 < n) : n < step n := by
  obtain ⟨hd, hdv, -⟩ := midSpec hn
  have lt : n / midDiv n < 10 ^ (Nat.digits 10 (n / midDiv n)).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have ht := Nat.mul_lt_mul_of_pos_left lt hd
  rw [Nat.mul_div_cancel' hdv] at ht
  exact lt_of_lt_of_le ht (Nat.le_add_right _ _)

/-- Decimal rescaling by a positive number of places changes the central
divisor. Doubling the old one now gives another divisor below the root. -/
lemma noScale {n m r : ℕ} (hn : 0 < n) (hne : n ≠ m) (hd : midDiv n = midDiv m) :
    m ≠ 10 ^ r * n := by
  intro eq
  cases r with
  | zero => simp only [pow_zero, one_mul] at eq; exact hne eq.symm
  | succ r =>
    obtain ⟨hp, hv, hs⟩ := midSpec hn
    rw [pow_succ] at eq
    have hx : 1 ≤ 10 ^ r := Nat.one_le_pow _ _ (by decide)
    have hv' : 2 * midDiv n ∣ m := by
      rw [eq]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _) hv
    have hs' : 2 * midDiv n * (2 * midDiv n) ≤ m := by
      rw [eq]
      nlinarith [Nat.mul_le_mul_right n hx]
    have := belowMid (m := 2 * midDiv n) (by rw [eq]; positivity) hv' hs'
    omega

end

section

/-- A common left block and a fixed difference in the two suffix lengths
give an exact one-step distance identity. -/
lemma scaledStep {x y r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hd : midDiv x = midDiv y)
    (he : (Nat.digits 10 (y / midDiv y)).length =
      (Nat.digits 10 (x / midDiv x)).length + r) :
    Nat.dist y (10 ^ r * x) =
      midDiv x * Nat.dist (step y) (10 ^ r * step x) := by
  have ax := Nat.mul_div_cancel' (midSpec hx).2.1
  have ay := Nat.mul_div_cancel' (midSpec hy).2.1
  rw [← hd] at he ay
  unfold step
  rw [← hd, he, pow_add, mul_add,
    show midDiv x * (10 ^ (Nat.digits 10 (x / midDiv x)).length * 10 ^ r) =
      10 ^ r * (midDiv x * 10 ^ (Nat.digits 10 (x / midDiv x)).length) by ring,
    Nat.dist_add_add_left, ← Nat.dist_mul_left, ay, mul_left_comm (midDiv x) (10^r), ax]

/-- Products are taken only over the matching block. Even the last step
can be prime-valued, since no condition is required at the endpoint. -/
lemma blockDistance {x y : ℕ → ℕ} {L r : ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (tx : ∀ i, x (i+1) = step (x i)) (ty : ∀ i, y (i+1) = step (y i))
    (matchD : ∀ i < L, midDiv (x i) = midDiv (y i))
    (matchE : ∀ i < L, (Nat.digits 10 (y i / midDiv (y i))).length =
      (Nat.digits 10 (x i / midDiv (x i))).length + r) :
    Nat.dist (y 0) (10 ^ r * x 0) =
      (∏ i ∈ Finset.range L, midDiv (x i)) * Nat.dist (y L) (10 ^ r * x L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [ih (fun i hi => matchD i (by omega)) (fun i hi => matchE i (by omega)),
      scaledStep (hx L) (hy L) (matchD L (by omega)) (matchE L (by omega)),
      Finset.prod_range_succ, tx L, ty L, mul_assoc]

end

section

/-- Equal quotients by a decimal power put both integers on the same
side of every multiple of that power. -/
lemma sameCut {a b s k : ℕ} (h : a / 10 ^ s = b / 10 ^ s) (hs : s ≤ k) :
    a < 10 ^ k ↔ b < 10 ^ k := by
  obtain ⟨w, hw⟩ := Nat.pow_dvd_pow 10 hs
  have hp : 0 < (10:ℕ)^s := by positivity
  rw [hw, mul_comm, ← Nat.div_lt_iff_lt_mul hp, ← Nat.div_lt_iff_lt_mul hp, h]

/-- If neither suffix has lost digits since the start, knowing the
aligned integer parts suffices to align their digit counts. -/
lemma sameDigits {a b s r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (lx : s ≤ (Nat.digits 10 a).length + r)
    (ly : s ≤ (Nat.digits 10 b).length)
    (h : b / 10 ^ s = 10 ^ r * a / 10 ^ s) :
    (Nat.digits 10 b).length = (Nat.digits 10 a).length + r := by
  have ua : a < 10 ^ (Nat.digits 10 a).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have ub : b < 10 ^ (Nat.digits 10 b).length :=
    Nat.lt_base_pow_length_digits (by decide)
  have va : 10 ^ ((Nat.digits 10 a).length + r) ≤ 10 * (10 ^ r * a) := by
    rw [add_comm, pow_add, mul_left_comm 10 (10 ^ r)]
    exact Nat.mul_le_mul_left _ (Nat.base_pow_length_digits_le 10 a (by decide) ha.ne')
  have vb := Nat.base_pow_length_digits_le 10 b (by decide) hb.ne'
  rcases lt_trichotomy (Nat.digits 10 b).length ((Nat.digits 10 a).length + r) with lt|eq|gt
  · have bound := (sameCut h ly).mp ub
    have p := Nat.pow_le_pow_right (by decide : 0 < 10) lt
    rw [pow_succ] at p
    omega
  · exact eq
  · have bound := (sameCut h lx).mpr (by
      rw [add_comm, pow_add]
      exact Nat.mul_lt_mul_of_pos_left ua (by positivity))
    have p := Nat.pow_le_pow_right (by decide : 0 < 10) gt
    rw [pow_succ] at p
    omega

lemma passCell {x y r s : ℕ} (hd : midDiv x = midDiv y)
    (he : (Nat.digits 10 (y / midDiv y)).length =
      (Nat.digits 10 (x / midDiv x)).length + r)
    (hs : s ≤ (Nat.digits 10 (y / midDiv y)).length)
    (hq : y / midDiv y / 10 ^ s = 10 ^ r * (x / midDiv x) / 10 ^ s) :
    step y / 10 ^ s = 10 ^ r * step x / 10 ^ s := by
  have eq : 10 ^ r * (midDiv x * 10 ^ (Nat.digits 10 (x / midDiv x)).length) =
      midDiv y * 10 ^ (Nat.digits 10 (y / midDiv y)).length := by
    rw [he, pow_add, ← hd]
    ring
  obtain ⟨c, hc⟩ := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 10 hs) (midDiv y)
  have hp : 0 < (10:ℕ)^s := by positivity
  unfold step
  rw [mul_add (10 ^ r), eq, hc, Nat.mul_add_div hp, Nat.mul_add_div hp, hq]

lemma passDiv {a b d r M : ℕ} (hd : d ∣ a)
    (h : b / M = 10 ^ r * a / M) :
    b / d / M = 10 ^ r * (a / d) / M := by
  rw [← Nat.mul_div_assoc _ hd, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    mul_comm d M, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

end

section

lemma cofactor_pos {x : ℕ} (hx : 0 < x) : 0 < x / midDiv x := by
  have h := Nat.mul_div_cancel' (midSpec hx).2.1
  exact Nat.pos_of_mul_pos_left (h.symm ▸ hx : 0 < midDiv x * (x / midDiv x))

/-- At two starts where neither suffix length will drop below its initial
level, the word of smaller central divisors determines all relative
decimal shifts. The invariant is equality of the integer parts of the
two aligned suffixes in units of the larger initial decimal power. -/
theorem align {x y : ℕ → ℕ} {L r : ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (tx : ∀ i, x (i+1) = step (x i)) (ty : ∀ i, y (i+1) = step (y i))
    (kx ky : ℕ → ℕ)
    (ex : ∀ i, kx i = (Nat.digits 10 (x i / midDiv (x i))).length)
    (ey : ∀ i, ky i = (Nat.digits 10 (y i / midDiv (y i))).length)
    (base : ky 0 = kx 0 + r)
    (mx : ∀ i < L, kx 0 ≤ kx i) (my : ∀ i < L, ky 0 ≤ ky i)
    (matchD : ∀ i < L, midDiv (x i) = midDiv (y i)) :
    ∀ i < L, ky i = kx i + r := by
  let M := 10 ^ ky 0
  have cell (i : ℕ) (hi : i < L) (q : y i / midDiv (y i) / M =
      10 ^ r * (x i / midDiv (x i)) / M) : ky i = kx i + r := by
    have h1 := mx i hi
    have h2 := my i hi
    rw [ey i, ex i]
    apply sameDigits (s := ky 0) (cofactor_pos (hx i)) (cofactor_pos (hy i)) _ _ q
    · rw [← ex i]; omega
    · rw [← ey i]; exact h2
  have inv (i : ℕ) (hi : i < L) :
      y i / midDiv (y i) / M = 10 ^ r * (x i / midDiv (x i)) / M := by
    induction i with
    | zero =>
      have a : y 0 / midDiv (y 0) < M := by
        unfold M
        rw [ey 0]
        exact Nat.lt_base_pow_length_digits (by decide)
      have b : 10 ^ r * (x 0 / midDiv (x 0)) < M := by
        unfold M
        rw [base, add_comm, pow_add, ex 0]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_base_pow_length_digits (by decide))
          (by positivity)
      rw [Nat.div_eq_of_lt a, Nat.div_eq_of_lt b]
    | succ i ih =>
      have hl : i < L := by omega
      have q := ih hl
      have he := cell i hl q
      have hs := my i hl
      rw [ey i] at hs
      rw [ey i, ex i] at he
      rw [← matchD _ hi]
      apply passDiv (midSpec (hx (i+1))).2.1
      rw [tx i, ty i]
      exact passCell (matchD _ hl) he hs q
  exact fun i hi => cell i hi (inv i hi)

end

section

lemma blockBound {x y : ℕ → ℕ} {L r : ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (tx : ∀ i, x (i+1) = step (x i)) (ty : ∀ i, y (i+1) = step (y i))
    (hne : x 0 ≠ y 0) (hl : 0 < L)
    (matchD : ∀ i < L, midDiv (x i) = midDiv (y i))
    (matchE : ∀ i < L, (Nat.digits 10 (y i / midDiv (y i))).length =
      (Nat.digits 10 (x i / midDiv (x i))).length + r) :
    (∏ i ∈ Finset.range L, midDiv (x i)) < 10 * y 0 := by
  have hd := matchD 0 hl
  have ne := noScale (r := r) (hx 0) hne hd
  have h := blockDistance hx hy tx ty matchD matchE
  have hb : 10 ^ r * x 0 < 10 * y 0 := by
    have p := Nat.lt_base_pow_length_digits (m := x 0 / midDiv (x 0)) (by decide : 1 < 10)
    have q := Nat.base_pow_length_digits_le 10 _ (by decide) (cofactor_pos (hy 0)).ne'
    rw [matchE 0 hl, add_comm, pow_add] at q
    have t := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left p
      (by positivity : 0 < (10:ℕ)^r)) q
    have f := Nat.mul_lt_mul_of_pos_left t (midSpec (hx 0)).1
    rw [mul_left_comm (midDiv (x 0)) (10 ^ r), Nat.mul_div_cancel' (midSpec (hx 0)).2.1,
      mul_left_comm (midDiv (x 0)) 10, hd, Nat.mul_div_cancel' (midSpec (hy 0)).2.1] at f
    exact f
  have dz : 0 < Nat.dist (y L) (10 ^ r * x L) := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero] at h
    exact ne (Nat.eq_of_dist_eq_zero h)
  apply lt_of_le_of_lt (Nat.le_mul_of_pos_right _ dz)
  rw [← h]
  have := hy 0
  unfold Nat.dist
  omega

theorem wordBound {x y : ℕ → ℕ} {L : ℕ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (tx : ∀ i, x (i+1) = step (x i)) (ty : ∀ i, y (i+1) = step (y i))
    (kx ky : ℕ → ℕ)
    (ex : ∀ i, kx i = (Nat.digits 10 (x i / midDiv (x i))).length)
    (ey : ∀ i, ky i = (Nat.digits 10 (y i / midDiv (y i))).length)
    (base : kx 0 ≤ ky 0) (hne : x 0 ≠ y 0) (hl : 0 < L)
    (mx : ∀ i < L, kx 0 ≤ kx i) (my : ∀ i < L, ky 0 ≤ ky i)
    (matchD : ∀ i < L, midDiv (x i) = midDiv (y i)) :
    (∏ i ∈ Finset.range L, midDiv (x i)) < 10 * y 0 := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le base
  apply blockBound (r := r) hx hy tx ty hne hl matchD
  intro i hi
  rw [← ex i, ← ey i]
  exact align hx hy tx ty kx ky ex ey hr mx my matchD i hi

lemma exponential {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i) (L : ℕ) :
    2 ^ L ≤ ∏ i ∈ Finset.range L, d i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, Finset.prod_range_succ]
    exact Nat.mul_le_mul ih (hd L)

end

section

open scoped Classical

-- Source: reductions/mo-239057.R2.lean, blockRule (MathOverflow 239057)
-- Credit: @winsid96

/-- A finite sample of at most n different n-blocks has a deterministic
extension rule at some shorter length. All lengths use the same starts. -/
lemma blockRule {α : Type} [DecidableEq α] (a : ℕ → α) (n T : ℕ)
    (h : ((Finset.range (T+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n) :
    ∃ r < n, ∀ i ≤ T, ∀ j ≤ T,
      (∀ u < r, a (i+u) = a (j+u)) → a (i+r) = a (j+r) := by
  let B := fun k => (Finset.range (T+1)).image (fun i (j : Fin k) => a (i+j.val))
  have plateau : ∃ r < n, (B (r+1)).card ≤ (B r).card := by
    by_contra! grows
    have lower : ∀ k ≤ n, k+1 ≤ (B k).card := by
      intro k
      induction k with
      | zero =>
        intro _
        exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
          (show 0 < T+1 by omega))⟩
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (grows k hk))
    exact (Nat.not_succ_le_self n) ((lower n le_rfl).trans h)
  obtain ⟨r, hr, flat⟩ := plateau
  let cut : (Fin (r+1) → α) → (Fin r → α) := fun w j => w j.castSucc
  have projection : (B (r+1)).image cut = B r := by
    unfold B
    rw [Finset.image_image]
    rfl
  have inj : Set.InjOn cut (B (r+1)) := by
    apply Finset.card_image_iff.mp
    exact le_antisymm Finset.card_image_le (by rw [projection]; exact flat)
  refine ⟨r, hr, ?_⟩
  intro i hi j hj short
  have mem : ∀ x ≤ T, (fun u : Fin (r+1) => a (x+u.val)) ∈ B (r+1) :=
    fun x hx => Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : x < T+1))
  have eq := inj (mem i hi) (mem j hj) (funext fun u => short u.val u.isLt)
  exact congrFun eq ⟨r, by omega⟩

lemma repeatFrom {a : ℕ → ℕ} {n T : ℕ} {s : Finset ℕ}
    (hs : n < s.card) (bound : ∀ i ∈ s, i ≤ T)
    (h : ((Finset.range (T+1)).image (fun i (j : Fin n) => a (i+j.val))).card ≤ n) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ ∀ t : ℕ, j+t ≤ T → a (i+t) = a (j+t) := by
  let b := fun i (j : Fin n) => a (i+j.val)
  have sub : s ⊆ Finset.range (T+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i hi))
  have hc : (s.image b).card < s.card :=
    lt_of_le_of_lt ((Finset.card_le_card (Finset.image_subset_image sub)).trans h) hs
  obtain ⟨x, hx, y, hy, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_image_lt hc
  obtain ⟨i,hi,j,hj,ij,same⟩ : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ b i = b j := by
    rcases lt_or_gt_of_ne ne with hl | hl
    · exact ⟨x,hx,y,hy,hl,eq⟩
    · exact ⟨y,hy,x,hx,hl,eq.symm⟩
  obtain ⟨r, hr, rule⟩ := blockRule a n T h
  refine ⟨i, hi, j, hj, ij, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases small : t < r
    · exact congrFun same ⟨t, by omega⟩
    have tail : ∀ u < r, a (i+(t-r)+u) = a (j+(t-r)+u) := by
      intro u hu
      rw [Nat.add_assoc, Nat.add_assoc j]
      exact ih (t-r+u) (by omega) (by omega)
    have ext := rule (i+(t-r)) (by omega) (j+(t-r)) (by omega) tail
    rwa [show i+(t-r)+r = i+t by omega, show j+(t-r)+r = j+t by omega] at ext

/-- An arbitrary natural-valued sequence has as many suffix minima as needed. -/
lemma manyMinima (k : ℕ → ℕ) (n : ℕ) :
    ∃ s : Finset ℕ, s.card = n ∧ ∀ i ∈ s, ∀ j, i ≤ j → k i ≤ k j := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs, pick⟩ := ih
    let b := s.sup id
    have ex : ∃ v, ∃ i : ℕ, b < i ∧ k i = v := ⟨_, b+1, Nat.lt_succ_self b, rfl⟩
    obtain ⟨i, hi, eq⟩ := Nat.find_spec ex
    have fresh : i ∉ s := fun m => (not_le.mpr hi) (Finset.le_sup (f := id) m)
    refine ⟨insert i s, by rw [Finset.card_insert_of_notMem fresh, hs], ?_⟩
    intro a ha j hj
    rcases Finset.mem_insert.mp ha with rfl | h
    · rw [eq]
      exact Nat.find_min' ex ⟨j, by omega, rfl⟩
    · exact pick a h j hj

end

section

/-- The bound uses only L+1 starts where suffix lengths are minimal
among all subsequent lengths and a logarithmic number of extra steps
after each of these starts. -/
theorem complexityAt {x : ℕ → ℕ} (hx : ∀ i, 0 < x i)
    (tx : ∀ i, x (i+1) = step (x i)) (hd : ∀ i, 2 ≤ midDiv (x i))
    (L : ℕ) (s : Finset ℕ) (hs : L < s.card)
    (k : ℕ → ℕ) (ek : ∀ i, k i = (Nat.digits 10 (x i / midDiv (x i))).length)
    (mins : ∀ i ∈ s, ∀ j, i ≤ j → k i ≤ k j)
    (T : ℕ) (ht : ∀ j ∈ s, j + (Nat.log 2 (10 * x j) + 1) ≤ T) :
    L < ((Finset.range (T+1)).image (fun i (j : Fin L) => midDiv (x (i+j.val)))).card := by
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [tx i]
    exact step_gt (hx i)
  by_contra! few
  have small : ∀ i ∈ s, i ≤ T := fun i hi => by have := ht i hi; omega
  obtain ⟨i, hi, j, hj, ij, same⟩ := repeatFrom (a := fun i => midDiv (x i)) hs small few
  let len := Nat.log 2 (10 * x j) + 1
  have long : j + len ≤ T := ht j hj
  have bound := wordBound (x := fun t => x (i+t)) (y := fun t => x (j+t))
    (L := len) (fun t => hx _) (fun t => hx _)
    (fun t => by rw [← Nat.add_assoc]; exact tx _)
    (fun t => by rw [← Nat.add_assoc]; exact tx _)
    (fun t => k (i+t)) (fun t => k (j+t)) (fun t => ek _) (fun t => ek _)
    (mins i hi j ij.le) (inc ij).ne (Nat.succ_pos _)
    (fun t _ => mins i hi _ (Nat.le_add_right _ _))
    (fun t _ => mins j hj _ (Nat.le_add_right _ _))
    (fun t h => same t (by omega))
  have lo := exponential (d := fun t => midDiv (x (i+t))) (fun t => hd _) len
  exact (Nat.not_lt_of_ge (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (10 * x j)).le)
    (lo.trans_lt bound)

/-- Every infinite all-composite orbit has at least L+1 different
length-L blocks of smaller middle divisors for every L. -/
theorem complexity {x : ℕ → ℕ} (hx : ∀ i, 0 < x i)
    (tx : ∀ i, x (i+1) = step (x i)) (hd : ∀ i, 2 ≤ midDiv (x i)) (L : ℕ) :
    ∃ T : ℕ, L < ((Finset.range (T+1)).image
      (fun i (j : Fin L) => midDiv (x (i+j.val)))).card := by
  let k := fun i => (Nat.digits 10 (x i / midDiv (x i))).length
  obtain ⟨s, hs, mins⟩ := manyMinima k (L+1)
  refine ⟨s.sup (fun j => j + (Nat.log 2 (10 * x j) + 1)), ?_⟩
  exact complexityAt hx tx hd L s (by omega) k (fun _ => rfl) mins _
    (fun j hj => Finset.le_sup (f := fun j => j + (Nat.log 2 (10 * x j) + 1)) hj)

end

section

/-- If both factors in another decomposition exceed d, the smaller
one would contradict maximality. Compare @vavo's exchange argument. -/
lemma centralPair {n u v : ℕ} (hn : 0 < n) (eq : n = u * v) (hu : midDiv n < u) :
    v ≤ midDiv n := by
  rcases Nat.le_sqrt_of_eq_mul eq with h|h
  · exact False.elim ((not_le.mpr hu) (belowMid hn ⟨v, eq⟩ (Nat.le_sqrt.mp h)))
  · exact belowMid hn ⟨u, eq.trans (mul_comm _ _)⟩ (Nat.le_sqrt.mp h)

/-- If e = n/d is composite, both factors of every proper factorization
of e are at most d. Thus e ≤ d². The boundary is attained on prime cubes. -/
theorem primeBeyondCube {n : ℕ} (hd : 2 ≤ midDiv n) (skew : midDiv n ^ 3 < n) :
    midDiv n ^ 2 < n / midDiv n ∧ (n / midDiv n).Prime := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) skew
  have prod := (Nat.mul_div_cancel' (midSpec hn).2.1).symm
  have big : midDiv n ^ 2 < n / midDiv n := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (midDiv n) h
    rw [← prod, ← pow_succ'] at h'
    exact (not_le.mpr skew) h'
  refine ⟨big, ?_⟩
  have he : 2 ≤ n / midDiv n := by nlinarith
  by_contra bad
  obtain ⟨u, hu, hlo, hhi⟩ := Nat.exists_dvd_of_not_prime2 he bad
  obtain ⟨v, hv⟩ := hu
  have hv2 : 2 ≤ v := by
    by_contra! hv1
    have := Nat.mul_le_mul_left u (show v ≤ 1 by omega)
    omega
  have decomp : n = midDiv n * (u * v) := by rw [← hv]; exact prod
  have low : v ≤ midDiv n := centralPair hn
    (decomp.trans (mul_assoc _ _ _).symm)
    (by nlinarith)
  have low' : u ≤ midDiv n := centralPair hn
    (show n = midDiv n * v * u from decomp.trans (by ring))
    (by nlinarith)
  rw [hv, pow_two] at big
  exact (not_le.mpr big) (Nat.mul_le_mul low' low)

end

section

lemma midPrime {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) (lt : d < p) :
    midDiv (d*p) = d := by
  have pos : 0 < d*p := Nat.mul_pos (by omega) hp.pos
  obtain ⟨hu, hv, hs⟩ := midSpec pos
  have h : ¬ p ∣ midDiv (d*p) := by
    intro hdiv
    have le := Nat.le_of_dvd hu hdiv
    have ge := (Nat.mul_le_mul le le).trans hs
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right lt hp.pos)) ge
  have gcd := (hp.coprime_iff_not_dvd.mpr h).symm
  exact le_antisymm (Nat.le_of_dvd (by omega) (gcd.dvd_of_dvd_mul_right hv))
    (belowMid pos (Nat.dvd_mul_right d p) (Nat.mul_le_mul_left d lt.le))

/-- Conversely the equation alone makes any chain of prime suffixes
with d < p a genuine all-composite orbit. Its factors cannot have low
block complexity, even without square separation. -/
theorem chainComplexity {d p : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i) (hp : ∀ i, (p i).Prime)
    (lt : ∀ i, d i < p i)
    (recw : ∀ i, d (i+1) * p (i+1) = d i * 10 ^ (Nat.digits 10 (p i)).length + p i)
    (L : ℕ) :
    ∃ T : ℕ, L < ((Finset.range (T+1)).image (fun i (j : Fin L) => d (i+j.val))).card := by
  let x := fun i => d i * p i
  have he (i : ℕ) : midDiv (x i) = d i := midPrime (hd i) (hp i) (lt i)
  have pos (i : ℕ) : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have ht (i : ℕ) : x (i+1) = step (x i) := by
    unfold step
    rw [he]
    unfold x
    rw [Nat.mul_div_cancel_left _ (pos i)]
    exact recw i
  have h := complexity (x := x) (fun i => Nat.mul_pos (pos i) (hp i).pos)
    ht (fun i => (he i).symm ▸ hd i) L
  simpa only [he] using h

end

/-- H1 excludes infinitely many visits to the balanced range on a
trajectory that avoids primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∀ k : ℕ, ¬ (step^[k] n).Prime) →
    ∃ N : ℕ, ∀ j ≥ N, midDiv (step^[j] n) ^ 3 < step^[j] n

/-- H2 is an arithmetic question with no middle-divisor operation. On
any chain of square-separated prime suffixes, is the number of distinct
length-L blocks of smaller factors at most L for some positive L? -/
def H2 : Prop :=
  ∀ d p : ℕ → ℕ, (∀ i, 2 ≤ d i) → (∀ i, (p i).Prime) → (∀ i, d i ^ 2 < p i) →
    (∀ i, d (i+1) * p (i+1) = d i * 10 ^ (Nat.digits 10 (p i)).length + p i) →
    ∃ L : ℕ, 0 < L ∧ ∀ T : ℕ,
      ((Finset.range (T+1)).image (fun i (j : Fin L) => d (i+j.val))).card ≤ L

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329181.main := by
  intro escape few n hn
  by_contra! bad
  obtain ⟨N, cut⟩ := escape n hn bad
  have ge (j : ℕ) : 2 ≤ step^[j] n := by
    induction j with
    | zero => exact hn
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (step_gt (by omega)).le
  let x := fun i => step^[N+i] n
  let d := fun i => midDiv (x i)
  let p := fun i => x i / d i
  have hd (i : ℕ) : 2 ≤ d i := two_le_mid (ge (N+i)) (bad (N+i))
  have hs (i : ℕ) : d i ^ 2 < p i ∧ (p i).Prime :=
    primeBeyondCube (hd i) (cut (N+i) (Nat.le_add_right _ _))
  have hp (i : ℕ) := (hs i).2
  have recw (i : ℕ) : d (i+1) * p (i+1) = d i * 10 ^ (Nat.digits 10 (p i)).length + p i := by
    have pos : 0 < x (i+1) := lt_of_lt_of_le (by decide) (ge _)
    change midDiv (x (i+1)) * (x (i+1) / midDiv (x (i+1))) = step (x i)
    rw [Nat.mul_div_cancel' (midSpec pos).2.1]
    exact Function.iterate_succ_apply' step (N+i) n
  obtain ⟨L, -, small⟩ := few d p hd hp (fun i => (hs i).1) recw
  have lt (i : ℕ) : d i < p i := by nlinarith [(hs i).1, hd i]
  obtain ⟨T, large⟩ := chainComplexity hd hp lt recw L
  exact (not_le.mpr large) (small T)

end OMA.R_oeis_a329181_R1
