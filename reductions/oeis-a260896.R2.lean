import OMAStatements.S_oeis_a260896
import Mathlib

/-!
# A260896. A necessary disk bound and a centered residue test

Source: https://oeis.org/A260896
Credit: @para1lel

At each critical interval let N = 2n+1. The unit k+h√2 parametrizes the
interval. For a putative pair K,H write K+H√2=(u+v+v√2)(k+h√2).
Every witness must satisfy u²+v²<N. Hence the disk has only O(n) points.
We also determine the multiplier m uniquely from a centered residue.

For S = u²+v², P = K²+2H², q = |K²−2H²| and J = 4NS−P we prove
q ≥ 3 and −3q < 2q²m−J < 2q. In the region q ≤ S the absolute error
is strictly below q. Both imply uniqueness of m by nearest rounding.
In the complementary region S < q, error at most q is already sufficient.
We remove that central window from both residual existence claims.

The starter coordinates and sufficient residue tests occur in
A. Meyerowitz and J. Selfridge, The 392 Problem, Integers 12A (2012),
and the desk notes on A260896, including note 2922079. The interval
cover below is from R1 with the two premises written out explicitly.
-/

namespace OMA.R_oeis_a260896_R2

open OMA.S_oeis_a260896

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L20-L49 (via LTS Wiki)
lemma pos_of_witness (n m h k : ℕ) (h1 : 2 * n ^ 2 < m * k ^ 2) (h2 : m * k ^ 2 < 2 * (n + 1) ^ 2)
    (h3 : 2 * n ^ 2 < 2 * m * h ^ 2) (h4 : 2 * m * h ^ 2 < 2 * (n + 1) ^ 2) : 0 < a n := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at h1
    · exact h0
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at h1
    · exact h0
  unfold a
  refine Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
    ⟨k, Finset.mem_range.mpr ?_, h1, h2⟩, ⟨h, Finset.mem_range.mpr ?_, h3, h4⟩⟩⟩
  · have hk2 : 0 < k ^ 2 := by positivity
    have : m ≤ m * k ^ 2 := Nat.le_mul_of_pos_right m hk2
    omega
  · by_contra hc
    have hc' : 2 * (n + 1) ≤ k := by omega
    have h5 : (2 * (n + 1)) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hc' 2
    have h6 : k ^ 2 ≤ m * k ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h7 : (2 * (n + 1)) ^ 2 = 4 * (n + 1) ^ 2 := by ring
    have h8 : 0 < (n + 1) ^ 2 := by positivity
    omega
  · by_contra hc
    have hc' : n + 2 ≤ h := by omega
    have h5 : (n + 2) ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hc' 2
    have h6 : h ^ 2 ≤ m * h ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h7 : (n + 2) ^ 2 = (n + 1) ^ 2 + 2 * n + 3 := by ring
    have h8 : 2 * m * h ^ 2 = 2 * (m * h ^ 2) := by ring
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L52-L75 (via LTS Wiki)
lemma plus_aux (h k n m : ℕ) (hh : 0 < h) (hk : k ^ 2 = 2 * h ^ 2 + 1)
    (h1 : 2 * h ^ 2 < n + h * k) (h2 : n < 2 * h ^ 2 + h * k)
    (e1 : n ^ 2 < m * h ^ 2) (e2 : m * h ^ 2 ≤ n ^ 2 + h ^ 2) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  have key : (n ^ 2 + h ^ 2) * k ^ 2 < 2 * (n + 1) ^ 2 * h ^ 2 := by
    zify at hk h1 h2 ⊢
    have d1 : (0 : ℤ) < (h : ℤ) * k - ((n : ℤ) - 2 * (h : ℤ) ^ 2) := by linarith
    have d2 : (0 : ℤ) < (h : ℤ) * k + ((n : ℤ) - 2 * (h : ℤ) ^ 2) := by linarith
    have d3 := mul_pos d1 d2
    have d4 : (h : ℤ) ^ 2 * (k : ℤ) ^ 2 = (h : ℤ) ^ 2 * (2 * (h : ℤ) ^ 2 + 1) := by rw [hk]
    rw [hk]
    nlinarith [d3, d4]
  have e3 : m * k ^ 2 < 2 * (n + 1) ^ 2 := by
    have hlt : m * k ^ 2 * h ^ 2 < 2 * (n + 1) ^ 2 * h ^ 2 := by
      calc m * k ^ 2 * h ^ 2 = (m * h ^ 2) * k ^ 2 := by ring
        _ ≤ (n ^ 2 + h ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ e2
        _ < 2 * (n + 1) ^ 2 * h ^ 2 := key
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e4 : m * k ^ 2 = 2 * (m * h ^ 2) + m := by rw [hk]; ring
  have e5 : 2 * m * h ^ 2 = 2 * (m * h ^ 2) := by ring
  refine pos_of_witness n m h k ?_ e3 ?_ ?_
  · rw [e4]; omega
  · rw [e5]; omega
  · rw [e5]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L77-L84 (via LTS Wiki)
lemma plus_int (h k n : ℕ) (hh : 0 < h) (hk : k ^ 2 = 2 * h ^ 2 + 1)
    (h1 : 2 * h ^ 2 < n + h * k) (h2 : n < 2 * h ^ 2 + h * k) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  refine plus_aux h k n (n ^ 2 / h ^ 2 + 1) hh hk h1 h2 ?_ ?_
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add hh2
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L87-L113 (via LTS Wiki)
lemma minus_aux (h k n m : ℕ) (hh : 0 < h) (hk : k ^ 2 + 1 = 2 * h ^ 2)
    (h1 : k ^ 2 < n + h * k) (h2 : n < k ^ 2 + h * k)
    (e1 : 2 * n ^ 2 < m * k ^ 2) (e2 : m * k ^ 2 ≤ 2 * n ^ 2 + k ^ 2) : 0 < a n := by
  have hh2 : 0 < h ^ 2 := by positivity
  have hk2 : 0 < k ^ 2 := by omega
  have key : (2 * n ^ 2 + k ^ 2) * (k ^ 2 + 1) < 2 * (n + 1) ^ 2 * k ^ 2 := by
    zify at hk h1 h2 ⊢
    have d1 : (0 : ℤ) < (h : ℤ) * k - ((n : ℤ) - (k : ℤ) ^ 2) := by linarith
    have d2 : (0 : ℤ) < (h : ℤ) * k + ((n : ℤ) - (k : ℤ) ^ 2) := by linarith
    have d3 := mul_pos d1 d2
    have d4 : (k : ℤ) ^ 2 * ((k : ℤ) ^ 2 + 1) = (k : ℤ) ^ 2 * (2 * (h : ℤ) ^ 2) := by rw [hk]
    nlinarith [d3, d4]
  have e3 : m * (k ^ 2 + 1) < 2 * (n + 1) ^ 2 := by
    have hlt : m * (k ^ 2 + 1) * k ^ 2 < 2 * (n + 1) ^ 2 * k ^ 2 := by
      calc m * (k ^ 2 + 1) * k ^ 2 = (m * k ^ 2) * (k ^ 2 + 1) := by ring
        _ ≤ (2 * n ^ 2 + k ^ 2) * (k ^ 2 + 1) := Nat.mul_le_mul_right _ e2
        _ < 2 * (n + 1) ^ 2 * k ^ 2 := key
    exact Nat.lt_of_mul_lt_mul_right hlt
  have e4 : m * (k ^ 2 + 1) = m * k ^ 2 + m := by ring
  have e5 : 2 * m * h ^ 2 = m * k ^ 2 + m := by
    have : 2 * m * h ^ 2 = m * (2 * h ^ 2) := by ring
    rw [this, ← hk]; ring
  rw [e4] at e3
  refine pos_of_witness n m h k e1 ?_ ?_ ?_
  · omega
  · rw [e5]; omega
  · rw [e5]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L115-L122 (via LTS Wiki)
lemma minus_int (h k n : ℕ) (hh : 0 < h) (hk : k ^ 2 + 1 = 2 * h ^ 2)
    (h1 : k ^ 2 < n + h * k) (h2 : n < k ^ 2 + h * k) : 0 < a n := by
  have hk2 : 0 < k ^ 2 := by omega
  refine minus_aux h k n (2 * n ^ 2 / k ^ 2 + 1) hh hk h1 h2 ?_ ?_
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add hk2
  · rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63b2f6bdf8487ca046dd2d9c7dd6fb72ce177ca4/reductions/oeis-a260896.R1.lean#L124-L166 (via LTS Wiki)
lemma cover :
    (∀ h k n : ℕ, k ^ 2 = 2 * h ^ 2 + 1 → n = 2 * h ^ 2 + h * k → 14 < n → 0 < a n) →
    (∀ h k n : ℕ, k ^ 2 + 1 = 2 * h ^ 2 → n = k ^ 2 + h * k → 14 < n → 0 < a n) →
    ∀ n : ℕ, 14 < n → 0 < a n := by
  intro hp hm
  have inv : ∀ N : ℕ, ∃ h k U : ℕ, 0 < h ∧
      ((k ^ 2 = 2 * h ^ 2 + 1 ∧ U = 2 * h ^ 2 + h * k) ∨
        (k ^ 2 + 1 = 2 * h ^ 2 ∧ U = k ^ 2 + h * k)) ∧
      N ≤ U ∧ ∀ n : ℕ, 14 < n → n ≤ U → 0 < a n := by
    intro N
    induction N with
    | zero =>
      exact ⟨2, 3, 14, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩, by norm_num,
        fun n h1 h2 => by omega⟩
    | succ N ih =>
      obtain ⟨h, k, U, hh, htype, hNU, hcov⟩ := ih
      by_cases hle : N + 1 ≤ U
      · exact ⟨h, k, U, hh, htype, hle, hcov⟩
      · have ha : 0 < h ^ 2 := by positivity
        have x1 : (2 * h + k) ^ 2 = 4 * h ^ 2 + 4 * (h * k) + k ^ 2 := by ring
        have x2 : (h + k) ^ 2 = h ^ 2 + 2 * (h * k) + k ^ 2 := by ring
        have x3 : (h + k) * (2 * h + k) = 2 * h ^ 2 + 3 * (h * k) + k ^ 2 := by ring
        rcases htype with ⟨hk, hU⟩ | ⟨hk, hU⟩
        · -- the next pair `(h + k, 2 h + k)` solves `k^2 + 1 = 2 h^2`
          have heq : (2 * h + k) ^ 2 + 1 = 2 * (h + k) ^ 2 := by omega
          refine ⟨h + k, 2 * h + k, (2 * h + k) ^ 2 + (h + k) * (2 * h + k), by omega,
            Or.inr ⟨heq, rfl⟩, by omega, ?_⟩
          intro n hn hnU
          rcases Nat.lt_or_ge U n with hlt | hge
          · rcases Nat.lt_or_ge n ((2 * h + k) ^ 2 + (h + k) * (2 * h + k)) with hlt2 | hge2
            · exact minus_int (h + k) (2 * h + k) n (by omega) heq (by omega) hlt2
            · exact hm (h + k) (2 * h + k) n heq (by omega) hn
          · exact hcov n hn hge
        · -- the next pair `(h + k, 2 h + k)` solves `k^2 = 2 h^2 + 1`
          have heq : (2 * h + k) ^ 2 = 2 * (h + k) ^ 2 + 1 := by omega
          refine ⟨h + k, 2 * h + k, 2 * (h + k) ^ 2 + (h + k) * (2 * h + k), by omega,
            Or.inl ⟨heq, rfl⟩, by omega, ?_⟩
          intro n hn hnU
          rcases Nat.lt_or_ge U n with hlt | hge
          · rcases Nat.lt_or_ge n (2 * (h + k) ^ 2 + (h + k) * (2 * h + k)) with hlt2 | hge2
            · exact plus_int (h + k) (2 * h + k) n (by omega) heq (by omega) hlt2
            · exact hp (h + k) (2 * h + k) n heq (by omega) hn
          · exact hcov n hn hge
  intro n hn
  obtain ⟨h, k, U, -, -, hnU, hcov⟩ := inv n
  exact hcov n hn hnU

lemma disk_margin {N m : ℤ} (hN : 29 ≤ N) (hm : 3 ≤ m) :
    (N+1)^4 + 8*N^4 + 4*m*N^3 < 4*m*(N-1)^2*N^2 := by
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le hN
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hm
  apply sub_pos.mp
  ring_nf
  positivity

set_option maxHeartbeats 900000 in
/-- Bounding mP and mq in the interval gives the strict radius bound.
Here P = K² + 2H² and q is the absolute gap. -/
lemma disk_bound {N m P q S : ℤ} (hN : 29 ≤ N) (hm : 3 ≤ m) (hq : 1 ≤ q)
    (lo : (N-1)^2 < m * (P-q)) (hi : m * (P+q) < (N+1)^2)
    (smax : S ≤ N*P)
    (id : P * (4*N*S-P) = 2*q^2*N^2 + 2*S^2 - q^2) :
    S < N := by
  have np : 0 < N := by omega
  have mp : 0 < m := by omega
  have qp : 0 < q := by omega
  have mq : m*q < 2*N := by linarith only [lo,hi]
  have ml : m < 2*N := lt_of_le_of_lt (by nlinarith only [hq,mp]) mq
  have p₁ : (N-1)^2 < m*P := by linarith only [lo,mul_pos mp qp]
  have p₂ : m*P < (N+1)^2 := by linarith only [hi,mul_pos mp qp]
  by_contra! bad
  have b : 4*P*N^2 ≤ P^2 + 2*q^2*N^2 + 2*N^2 := by
    have h : 0 ≤ (S-N)*(2*N*P-S-N) :=
      mul_nonneg (by omega) (by linarith only [smax,bad])
    linarith only [h,id,sq_nonneg q]
  have ml₂ := mul_le_mul_of_nonneg_right ml.le mp.le
  have nn : 0 ≤ N^2 := sq_nonneg N
  have c₁ := (sq_lt_sq₀ ((sq_nonneg _).trans p₁.le) (by positivity)).mpr p₂
  have c₂ := (sq_lt_sq₀ (mul_pos mp qp).le (by positivity)).mpr mq
  have c₃ := mul_le_mul_of_nonneg_left b (sq_nonneg m)
  have c₄ := mul_lt_mul_of_pos_right p₁ (show 0 < m*N^2 by positivity)
  linarith only [disk_margin hN hm,c₁,c₃,c₄,
    mul_le_mul_of_nonneg_right ml₂ nn, mul_le_mul_of_nonneg_right c₂.le nn]

lemma needed_gap {K H : ℕ} (hh : 0 < H) : K^2 ≠ 2*H^2 := by
  intro e
  have f := congrArg (fun n : ℕ => n.factorization 2) e
  rw [Nat.factorization_mul (by decide) (by positivity), Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.Prime.factorization_self Nat.prime_two, smul_eq_mul, smul_eq_mul] at f
  omega

lemma no_square {n k : ℕ} (lo : n^2 < k^2) (hi : k^2 < (n+1)^2) : False := by
  have : n < k := by_contra fun a => lo.not_ge (Nat.pow_le_pow_left (le_of_not_gt a) _)
  exact hi.not_ge (Nat.pow_le_pow_left this _)

set_option maxHeartbeats 850000 in
/-- The upper and lower endpoints control the *necessary* residue window.
The region S ≥ q has a narrower window. -/
lemma residue_bound {N m P q S J δ : ℤ} (hN : 29 ≤ N) (hm : 3 ≤ m)
    (hq : 1 ≤ q) (hs : 0 < S) (hd : S < N)
    (lo : (N-1)^2 < m * (P-q)) (hi : m * (P+q) < (N+1)^2)
    (j : J = 4*N*S-P) (r : δ = 2*q^2*m-J)
    (id : P*J = 2*q^2*N^2 + 2*S^2 - q^2) (d : 0 ≤ 2*S^2-q^2) :
    -3*q < δ ∧ δ < 2*q ∧ (q ≤ S → -q < δ ∧ δ < q) := by
  have np : 0 < N := by omega
  have mp : 0 < m := by omega
  have qp : 0 < q := by omega
  have mq : m*q < 2*N := by linarith only [lo,hi]
  have pq : 2*q < P := by
    by_contra! bad
    linarith only [lo, mq, mul_le_mul_of_nonneg_left bad mp.le,
      show 2*N ≤ (N-1)^2 by nlinarith]
  have pp : 0 < P := by omega
  have ge : 0 ≤ 2*P + J - 4*q*N := by
    apply nonneg_of_mul_nonneg_right _ pp
    linarith only [id,d,sq_nonneg (P-q*N)]
  subst δ
  have l := mul_lt_mul_of_pos_left lo (show 0 < 2*q^2 by positivity)
  have u := mul_lt_mul_of_pos_left hi (show 0 < 2*q^2 by positivity)
  have tight (sq : q ≤ S) : -q < 2*q^2*m-J ∧ 2*q^2*m-J < q := by
    have L : S+q < 2*q*N := by nlinarith only [hd,sq,np,hq]
    constructor
    · by_contra! bad
      linarith only [mul_le_mul_of_nonneg_right bad (show 0 ≤ P-q by omega),
        mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr L.le),
        congrArg (q * ·) j,id,l]
    · by_contra! bad
      linarith only [mul_le_mul_of_nonneg_right bad (show 0 ≤ P+q by omega),
        mul_nonneg (sub_nonneg.mpr sq) (show 0 ≤ S+q+2*q*N by positivity),
        congrArg (q * ·) j,id,u]
  refine ⟨?_,?_,tight⟩
  · rcases le_or_gt q S with sq | sq
    · linarith only [(tight sq).1,qp]
    by_contra! bad
    have s₂ : S^2 < q^2 := (sq_lt_sq₀ hs.le qp.le).mpr sq
    linarith only [mul_le_mul_of_nonneg_right bad (show 0 ≤ P-q by omega),
      mul_nonneg qp.le ge, mul_lt_mul_of_pos_left pq qp, id,l,s₂]
  · by_contra! bad
    linarith only [mul_le_mul_of_nonneg_right bad (show 0 ≤ P+q by omega),
      mul_nonneg qp.le ge,id,u,d]

lemma nearest_multiplier {N m P q S J : ℤ} (hN : 29 ≤ N) (hm : 3 ≤ m)
    (hq : 1 ≤ q) (hs : 0 < S) (hd : S < N)
    (lo : (N-1)^2 < m * (P-q)) (hi : m * (P+q) < (N+1)^2)
    (j : J = 4*N*S-P) (id : P*J = 2*q^2*N^2 + 2*S^2 - q^2)
    (d : 0 ≤ 2*S^2-q^2) (par : ∃ r : ℤ, P-q = 4*r ∨ P+q = 4*r) :
    3 ≤ q ∧ (J+q^2)/(2*q^2) = m := by
  obtain ⟨l,u,t⟩ := residue_bound hN hm hq hs hd lo hi j rfl id d
  have q₃ : 3 ≤ q := by
    by_contra! b
    have sq : q ≤ S := by
      by_contra! bad
      have e : S = 1 ∧ q = 2 := by omega
      rw [e.1,e.2] at d
      norm_num at d
    obtain ⟨r,hr⟩ := par
    obtain ⟨a,b⟩ := t sq
    rw [mul_assoc] at j
    rcases (show q = 1 ∨ q = 2 by omega) with e | e <;> subst q <;> norm_num at * <;> omega
  have den : 0 < 2*q^2 := by positivity
  refine ⟨q₃,le_antisymm ?_ ((Int.le_ediv_iff_mul_le den).mpr ?_)⟩
  · have w : (J+q^2)/(2*q^2) < m+1 :=
      (Int.ediv_lt_iff_lt_mul den).mpr (by nlinarith only [l,q₃])
    omega
  · nlinarith only [u,q₃]

set_option maxHeartbeats 800000 in
lemma key_identity {N R K H q P S : ℤ} (r : R^2 + 1 = 2*N^2)
    (g : q = |K^2-2*H^2|) (p : P = K^2+2*H^2)
    (s : S = N*P-2*R*K*H) :
    P*(4*N*S-P) = 2*q^2*N^2 + 2*S^2 - q^2 ∧ 0 ≤ 2*S^2-q^2 := by
  rw [g, sq_abs, s, p]
  constructor
  · linear_combination -8*K^2*H^2*r
  · have e : 2 * (N*(K^2+2*H^2)-2*R*K*H)^2 - (K^2-2*H^2)^2 =
        (4*N*K*H-R*(K^2+2*H^2))^2 := by
      linear_combination -(K^2-2*H^2)^2*r
    rw [e]
    exact sq_nonneg _

lemma multiplier_three {n m K H : ℕ}
    (l₁ : 2*n^2 < m*K^2) (u₁ : m*K^2 < 2*(n+1)^2)
    (l₂ : 2*n^2 < 2*m*H^2) (u₂ : 2*m*H^2 < 2*(n+1)^2) : 3 ≤ m := by
  by_contra! bad
  interval_cases m
  · simp at l₁
  · exact no_square (n:=n) (k:=H) (by linarith) (by linarith)
  · exact no_square (n:=n) (k:=K) (by linarith) (by linarith)

lemma interval_signed {n m K H : ℕ}
    (l₁ : 2*n^2 < m*K^2) (u₁ : m*K^2 < 2*(n+1)^2)
    (l₂ : 2*n^2 < 2*m*H^2) (u₂ : 2*m*H^2 < 2*(n+1)^2) :
    let P : ℤ := K^2+2*(H:ℤ)^2
    let q : ℤ := |(K:ℤ)^2-2*(H:ℤ)^2|
    let N : ℤ := 2*n+1
    (N-1)^2 < m * (P-q) ∧ m * (P+q) < (N+1)^2 ∧ 1 ≤ q ∧
      ∃ r : ℤ, P-q = 4*r ∨ P+q = 4*r := by
  have hh : 0 < H := Nat.pos_of_ne_zero (by rintro rfl; simp at l₂)
  have g : (K:ℤ)^2 ≠ 2*(H:ℤ)^2 := by exact_mod_cast (needed_gap (K:=K) hh)
  have a : 2*(n:ℤ)^2 < m*(K:ℤ)^2 := by exact_mod_cast l₁
  have b : (m:ℤ)*K^2 < 2*((n:ℤ)+1)^2 := by exact_mod_cast u₁
  have c : 2*(n:ℤ)^2 < 2*m*(H:ℤ)^2 := by exact_mod_cast l₂
  have d : 2*(m:ℤ)*H^2 < 2*((n:ℤ)+1)^2 := by exact_mod_cast u₂
  dsimp only
  rcases lt_or_gt_of_ne g with e|e
  · rw [abs_of_neg (sub_neg.mpr e)]
    refine ⟨by linarith only [a],by linarith only [d],by omega, (H:ℤ)^2,Or.inr ?_⟩
    ring
  · rw [abs_of_pos (sub_pos.mpr e)]
    refine ⟨by linarith only [c],by linarith only [b],by omega, (H:ℤ)^2,Or.inl ?_⟩
    ring

lemma signed_witness {n : ℕ} {K H m : ℤ}
    (lo : (2*(n:ℤ)+1-1)^2 < m*(K^2+2*H^2-|K^2-2*H^2|))
    (hi : m*(K^2+2*H^2+|K^2-2*H^2|) < (2*(n:ℤ)+1+1)^2) : 0 < a n := by
  have nonneg : 0 ≤ K^2+2*H^2-|K^2-2*H^2| := by
    apply sub_nonneg.mpr
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg K, sq_nonneg H]
  have mp : 0 < m := by
    by_contra! bad
    exact lo.not_ge ((mul_nonpos_of_nonpos_of_nonneg bad nonneg).trans (sq_nonneg _))
  have e₁ := mul_le_mul_of_nonneg_left (le_abs_self (K^2-2*H^2)) mp.le
  have e₂ := mul_le_mul_of_nonneg_left (neg_le_abs (K^2-2*H^2)) mp.le
  apply pos_of_witness n m.toNat H.natAbs K.natAbs
  · zify
    rw [sq_abs, Int.toNat_of_nonneg mp.le]
    linarith only [lo,e₂]
  · zify
    rw [sq_abs, Int.toNat_of_nonneg mp.le]
    linarith only [hi,e₁]
  · zify
    rw [sq_abs, Int.toNat_of_nonneg mp.le]
    linarith only [lo,e₁]
  · zify
    rw [sq_abs, Int.toNat_of_nonneg mp.le]
    linarith only [hi,e₂]

set_option maxHeartbeats 1300000 in
/-- A signed lattice point determines K,H up to their common sign. -/
lemma disk_point {h k K H N : ℤ} (hn : N = k^2 + 2*k*h + 2*h^2)
    (det : (k^2 - 2*h^2)^2 = 1) :
    let u := (k+h)*K - (k+2*h)*H
    let v := k*H - h*K
    let P := K^2+2*H^2
    let R := k^2+4*k*h+2*h^2
    (k*u+(k+2*h)*v)^2 = K^2 ∧ (h*u+(h+k)*v)^2 = H^2 ∧
      u^2+v^2 = N*P-2*R*K*H ∧ R^2+1 = 2*N^2 := by
  subst N
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination K^2*det
  · linear_combination H^2*det
  · ring
  · linear_combination -det

set_option maxHeartbeats 1200000 in
lemma exact_test (n h k : ℕ) (hn : 14 < n)
    (center : 2*(n:ℤ)+1 = (k:ℤ)^2 + 2*k*h + 2*(h:ℤ)^2)
    (det : ((k:ℤ)^2 - 2*(h:ℤ)^2)^2 = 1) :
    0 < a n ↔
      let N : ℤ := 2*n+1
      ∃ u v : ℤ, u^2+v^2 < N ∧
        let K := (k:ℤ)*u+(k+2*(h:ℤ))*v
        let H := (h:ℤ)*u+(h+(k:ℤ))*v
        let P := K^2+2*H^2
        let q := |K^2-2*H^2|
        let m := (4*N*(u^2+v^2)-P+q^2)/(2*q^2)
        3 ≤ q ∧ (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2 := by
  constructor
  · intro ha
    obtain ⟨m,hm⟩ := Finset.card_pos.mp ha
    obtain ⟨_,⟨K,_,l₁,u₁⟩,⟨H,_,l₂,u₂⟩⟩ := Finset.mem_filter.mp hm
    let u := ((k:ℤ)+h)*K - (k+2*(h:ℤ))*H
    let v := (k:ℤ)*H - h*(K:ℤ)
    let S := u^2+v^2
    let N := 2*(n:ℤ)+1
    let P := (K:ℤ)^2+2*(H:ℤ)^2
    let q := |(K:ℤ)^2-2*(H:ℤ)^2|
    let R := (k:ℤ)^2+4*k*h+2*(h:ℤ)^2
    obtain ⟨a₁,a₂,s,r⟩ := disk_point (K:=(K:ℤ)) (H:=(H:ℤ)) center det
    change S = N*P-2*R*K*H at s
    change ((k:ℤ)*u+(k+2*(h:ℤ))*v)^2 = (K:ℤ)^2 at a₁
    change ((h:ℤ)*u+(h+(k:ℤ))*v)^2 = (H:ℤ)^2 at a₂
    have sn : S ≤ N*P := by rw [s]; exact sub_le_self _ (by dsimp [R]; positivity)
    have nn : 29 ≤ N := by dsimp [N]; omega
    have mm : 3 ≤ (m:ℤ) := by exact_mod_cast multiplier_three l₁ u₁ l₂ u₂
    obtain ⟨lo,hi,g,par⟩ := interval_signed l₁ u₁ l₂ u₂
    obtain ⟨id,d⟩ := key_identity r (show q = |(K:ℤ)^2-2*(H:ℤ)^2| from rfl) rfl s
    have b := disk_bound nn mm g lo hi sn id
    have hs : 0 < S := by
      have ng : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
      by_contra! bad
      have qp : 1 ≤ q := g
      nlinarith only [ng,bad,qp,d]
    obtain ⟨q₃,w⟩ := nearest_multiplier nn mm g hs b lo hi rfl id d par
    refine ⟨u,v,b,?_⟩
    dsimp only
    rw [a₁,a₂,w]
    exact ⟨q₃,lo,hi⟩
  · rintro ⟨u,v,_,_,lo,hi⟩
    exact signed_witness lo hi

set_option maxHeartbeats 900000 in
/-- No endpoint estimate is required in the central window S < q.
Subtract the equations at residue q and at residue -q from the two
endpoint tests. The differences factor through q-S. -/
lemma central_window {N m S q P : ℤ} (n : 29 ≤ N)
    (s : 0 ≤ S) (sq : S < q) (p : q ≤ P)
    (i : P*(4*N*S-P) = 2*q^2*N^2 + 2*S^2-q^2)
    (d : |2*q^2*m-(4*N*S-P)| ≤ q) :
    (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2 := by
  have qp : 0 < q := by omega
  have np : 0 < N := by omega
  have f : S+q < 2*q*N := by nlinarith only [sq,qp,n]
  have den : 0 < 2*q^2 := by positivity
  obtain ⟨l,r⟩ := abs_le.mp d
  constructor
  · apply (mul_lt_mul_iff_right₀ den).mp
    linarith only [i, mul_le_mul_of_nonneg_right l (sub_nonneg.mpr p),
      mul_pos (sub_pos.mpr sq) (sub_pos.mpr f)]
  · apply (mul_lt_mul_iff_right₀ den).mp
    linarith only [i, mul_le_mul_of_nonneg_right r (show 0 ≤ P+q by omega),
      mul_pos (sub_pos.mpr sq) (show 0 < S+q+2*q*N by positivity)]

set_option maxHeartbeats 1300000 in
lemma easy_point (n h k : ℕ) (hn : 14 < n)
    (center : 2*(n:ℤ)+1 = (k:ℤ)^2 + 2*k*h + 2*(h:ℤ)^2)
    (det : ((k:ℤ)^2 - 2*(h:ℤ)^2)^2 = 1) (u v m : ℤ)
    (sq : u^2+v^2 < |u^2+2*u*v-v^2|)
    (w : |2*|u^2+2*u*v-v^2|^2*m -
      (2*(2*(n:ℤ)+1)*(u^2+v^2) -
        ((k:ℤ)^2+4*k*h+2*(h:ℤ)^2)*(2*u*v+v^2-u^2))| ≤ |u^2+2*u*v-v^2|) :
    0 < a n := by
  let K := (k:ℤ)*u+(k+2*(h:ℤ))*v
  let H := (h:ℤ)*u+(h+(k:ℤ))*v
  let P := K^2+2*H^2
  let N := 2*(n:ℤ)+1
  let R := (k:ℤ)^2+4*k*h+2*(h:ℤ)^2
  let S := u^2+v^2
  let q := |u^2+2*u*v-v^2|
  have g : q = |K^2-2*H^2| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    dsimp [K,H]
    rw [sq_abs,sq_abs]
    linear_combination -(u^2+2*u*v-v^2)^2*det
  have p : q ≤ P := by
    rw [g,abs_le]
    dsimp [P]
    constructor <;> linarith only [sq_nonneg K,sq_nonneg H]
  have r : R^2+1 = 2*N^2 := by
    dsimp [R,N]
    rw [center]
    linear_combination -det
  have t : S = N*P-2*R*K*H := by
    dsimp [S,N,P,K,H,R]
    rw [center]
    linear_combination -(u^2+v^2)*det
  have j : 4*N*S-P = 2*N*S-R*(2*u*v+v^2-u^2) := by
    dsimp [S,N,P,K,H,R]
    rw [center]
    ring
  have d : |2*q^2*m-(4*N*S-P)| ≤ q := by rw [j]; exact w
  have z := central_window (show 29 ≤ N by dsimp [N]; omega)
    (show 0 ≤ S by dsimp [S]; positivity) sq p (key_identity r g rfl t).1 d
  change (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2 at z
  rw [g] at z
  exact signed_witness z.1 z.2

lemma residual (n h k : ℕ) (hn : 14 < n)
    (kind : (k^2 = 2*h^2+1 ∧ n = 2*h^2+h*k) ∨
            (k^2+1 = 2*h^2 ∧ n = k^2+h*k)) :
    0 < a n ↔
  let N : ℤ := 2*n+1
  let R : ℤ := (k:ℤ)^2 + 4*k*h + 2*(h:ℤ)^2
  (∀ u v : ℤ, u^2+v^2 < N →
    let S := u^2+v^2
    let q := |u^2+2*u*v-v^2|
    let J := 2*N*S - R*(2*u*v+v^2-u^2)
    S < q → ∀ m : ℤ, q < |2*q^2*m-J|) →
  ∃ u v : ℤ, u^2+v^2 < N ∧
    let K := (k:ℤ)*u+(k+2*(h:ℤ))*v
    let H := (h:ℤ)*u+(h+(k:ℤ))*v
    let P := K^2+2*H^2
    let q := |K^2-2*H^2|
    let m := (4*N*(u^2+v^2)-P+q^2)/(2*q^2)
    3 ≤ q ∧ (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2 := by
  have center : 2*(n:ℤ)+1 = (k:ℤ)^2 + 2*k*h + 2*(h:ℤ)^2 := by
    rcases kind with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> zify at e <;> push_cast <;> linarith only [e]
  have det : ((k:ℤ)^2 - 2*(h:ℤ)^2)^2 = 1 := by
    rcases kind with ⟨e,_⟩ | ⟨e,_⟩
    · zify at e
      rw [show (k:ℤ)^2 - 2*(h:ℤ)^2 = 1 by linarith only [e]]
      norm_num
    · zify at e
      rw [show (k:ℤ)^2 - 2*(h:ℤ)^2 = -1 by linarith only [e]]
      norm_num
  have test := exact_test n h k hn center det
  constructor
  · exact fun ha _ => test.mp ha
  · intro search
    by_contra bad
    apply bad
    apply test.mpr
    apply search
    intro u v _
    dsimp only
    intro s m
    exact lt_of_not_ge fun w => bad (easy_point n h k hn center det u v m s w)

/-- The positive Pell branch, after removing the central windows. -/
def H1 : Prop := ∀ h k n : ℕ, k^2 = 2*h^2+1 → n = 2*h^2+h*k → 14 < n →
  let N : ℤ := 2*n+1
  let R : ℤ := (k:ℤ)^2 + 4*k*h + 2*(h:ℤ)^2
  (∀ u v : ℤ, u^2+v^2 < N →
    let S := u^2+v^2
    let q := |u^2+2*u*v-v^2|
    let J := 2*N*S - R*(2*u*v+v^2-u^2)
    S < q → ∀ m : ℤ, q < |2*q^2*m-J|) →
  ∃ u v : ℤ, u^2+v^2 < N ∧
    let K := (k:ℤ)*u+(k+2*(h:ℤ))*v
    let H := (h:ℤ)*u+(h+(k:ℤ))*v
    let P := K^2+2*H^2
    let q := |K^2-2*H^2|
    let m := (4*N*(u^2+v^2)-P+q^2)/(2*q^2)
    3 ≤ q ∧ (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2

/-- The negative Pell branch has the same disk and residue test. -/
def H2 : Prop := ∀ h k n : ℕ, k^2+1 = 2*h^2 → n = k^2+h*k → 14 < n →
  let N : ℤ := 2*n+1
  let R : ℤ := (k:ℤ)^2 + 4*k*h + 2*(h:ℤ)^2
  (∀ u v : ℤ, u^2+v^2 < N →
    let S := u^2+v^2
    let q := |u^2+2*u*v-v^2|
    let J := 2*N*S - R*(2*u*v+v^2-u^2)
    S < q → ∀ m : ℤ, q < |2*q^2*m-J|) →
  ∃ u v : ℤ, u^2+v^2 < N ∧
    let K := (k:ℤ)*u+(k+2*(h:ℤ))*v
    let H := (h:ℤ)*u+(h+(k:ℤ))*v
    let P := K^2+2*H^2
    let q := |K^2-2*H^2|
    let m := (4*N*(u^2+v^2)-P+q^2)/(2*q^2)
    3 ≤ q ∧ (N-1)^2 < m*(P-q) ∧ m*(P+q) < (N+1)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260896.main := by
  intro plus minus
  apply cover
  · intro h k n e f hn
    exact (residual n h k hn (.inl ⟨e,f⟩)).mpr (plus h k n e f hn)
  · intro h k n e f hn
    exact (residual n h k hn (.inr ⟨e,f⟩)).mpr (minus h k n e f hn)

/-- No solutions are lost by confining the pair to the disk and
fixing the multiplier by rounding. -/
theorem converse (ha : ∀ n : ℕ, 14 < n → 0 < a n) : H1 ∧ H2 := by
  constructor
  · intro h k n e f hn
    exact (residual n h k hn (.inl ⟨e,f⟩)).mp (ha n hn)
  · intro h k n e f hn
    exact (residual n h k hn (.inr ⟨e,f⟩)).mp (ha n hn)

end OMA.R_oeis_a260896_R2
