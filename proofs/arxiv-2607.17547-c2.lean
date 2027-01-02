import OMAStatements.S_arxiv_2607_17547_c2

/-!
# Latin squares of every even order `n ≥ 28` whose transversals pairwise meet without a pinned entry

Problem: arxiv-2607.17547-c2, the conjecture in the introduction of A. Ghafari and I. M. Wanless,
Latin squares whose transversals intersect in unusual ways, arXiv:2607.17547.

## Credit and earlier work

What is said here about the paper and about LainNL is taken from the documentation of the statement.

* The conjecture, the Delta-Lemma argument (the excess symbol - row - column of a transversal of a
  square of even order `n` indexed by `ℤ/n` sums to `n/2`) and the idea of three special entries of
  larger excess, two of which every transversal must use, are due to Ghafari and Wanless, who also
  settled 28 ≤ n ≤ 10000 by computer. They credit the underlying question to Nick Wormald.
* The formal statement is by @pankajarm. Its documentation outlines a proof for all even n ≥ 28:
  keep a bounded number of changed rows, exchange one more pair of far apart rows in the even
  columns, and stretch fixed transversals by inserting runs of the form column = row + constant.
  The proof below follows that outline.
* LainNL had already announced a proof of the conjecture, for n ≥ 14 (acknowledgements of the
  paper). So this file does not claim the first proof of the conjecture.

Neither the Lean proof of @pankajarm nor the proof of LainNL was seen or used. The block of seven
changed rows, the six base transversals and the formal proof in this file are new as far as we know.

## The proof

The square is the addition table of `ℤ/n` with two changes. In rows 0 to 6 the symbols are permuted
within each column by a fixed table (`table`), which depends only on the parity of the column from
column 8 on. Rows `a < b` are exchanged in the even columns, where `b - a` is `n/2 - 12` or
`n/2 - 11`. The cells (0, 0), (1, 1) and (2, 3) are special: they have excess 4, 5 and 4.

* `two_special`: outside the special cells the excesses in rows 0 to 6 add up to at most 7, each
  special cell adds 3, and the total is at least -10. Rows `a` and `b` contribute at most `b - a` in
  absolute value. So a transversal with at most one special cell has total excess strictly between
  `-n/2` and `n/2`, but the total is congruent to `n/2` modulo `n`. Hence every transversal uses two
  of the three special cells, and any two transversals share one.
* `ext_inj`, `ext_sinj`: a transversal of order `n₀` that satisfies the finite conditions `Good` can
  be stretched to order `n₀ + 2 * J` for every even `J`.
* For each of the orders 28 and 30 there are three such transversals, found with a constraint solver
  and checked here by the kernel. Their stretched versions never have a cell common to all three.

Prepared with Claude Code (model claude-opus-5-6) for @Kqmano.
-/

namespace LatinExcess

open Finset OMA.S_arxiv_2607_17547_c2

/-- Images of the first seven rows: entry `c < 8` is used in column `c`, entries 8 and 9 in all later
even and odd columns. Every column of this table is a permutation of `0, …, 6`. -/
def table : List (List ℕ) :=
  [[4, 0, 0, 0, 1, 1, 1, 1, 1, 1],
   [2, 6, 1, 2, 0, 3, 0, 2, 2, 2],
   [3, 3, 3, 6, 2, 2, 2, 3, 3, 3],
   [1, 2, 2, 3, 4, 0, 4, 0, 4, 0],
   [5, 5, 5, 5, 5, 5, 5, 5, 5, 5],
   [0, 1, 4, 1, 3, 6, 3, 6, 0, 6],
   [6, 4, 6, 4, 6, 4, 6, 4, 6, 4]]

/-- Column index into `table`: columns from 8 on only matter through their parity. -/
def idx (c : ℕ) : ℕ := if c < 8 then c else 8 + c % 2

def tb (r c : ℕ) : ℕ := (table.getD r []).getD (idx c) 0

/-- Effective row: the symbol in cell `(r, c)` is `rho a b r c + c` modulo `n`. -/
def rho (a b r c : ℕ) : ℕ :=
  if r < 7 then tb r c
  else if r = a then (if c % 2 = 0 then b else a)
  else if r = b then (if c % 2 = 0 then a else b)
  else r

def wrap (n x : ℕ) : ℕ := if x < n then x else x - n

def sym (n a b r c : ℕ) : ℕ := wrap n (rho a b r c + c)

/-! ### Finite facts about the table -/

lemma tb_lt' : ∀ r < 7, ∀ c < 10, tb r c < 7 := by decide
lemma tb_col' : ∀ c < 10, ∀ r < 7, ∀ r' < 7, tb r c = tb r' c → r = r' := by decide
lemma tb_near' : ∀ r < 7, ∀ c < 10, ∀ d < 7, 0 < d → tb r c + c ≠ tb r (c + d) + (c + d) := by
  decide
lemma tb_wrap' : ∀ r < 7, ∀ c < 7, ∀ e < 7, 0 < e → tb r c + c + e ≠ tb r (8 + e % 2) := by
  decide

/-- Largest increase of the row index outside the three special cells. -/
def up (r : ℕ) : ℕ := [1, 2, 1, 1, 1, 1, 0].getD r 0
/-- One more than the largest decrease of the row index (row 4 always increases by 1). -/
def dn (r : ℕ) : ℕ := [1, 2, 1, 4, 0, 6, 3].getD r 0
/-- The column of the special cell in row 0, 1, 2. -/
def spc (r : ℕ) : ℕ := [0, 1, 3].getD r 1000

lemma tb_up' : ∀ r < 7, ∀ c < 10, tb r c ≤ r + up r + (if r < 3 ∧ c = spc r then 3 else 0) := by
  decide
lemma tb_dn' : ∀ r < 7, ∀ c < 10, r + 1 ≤ tb r c + dn r := by decide

lemma tb_red (r : ℕ) {c : ℕ} (hc : 8 ≤ c) : tb r c = tb r (8 + c % 2) := by
  have : idx c = idx (8 + c % 2) := by unfold idx; split_ifs <;> omega
  unfold tb; rw [this]

lemma tb_par (r : ℕ) {c c' : ℕ} (hc : 8 ≤ c) (hc' : 8 ≤ c') (h : c % 2 = c' % 2) :
    tb r c = tb r c' := by rw [tb_red r hc, tb_red r hc', h]

lemma tb_lt {r : ℕ} (hr : r < 7) (c : ℕ) : tb r c < 7 := by
  by_cases hc : c < 8
  · exact tb_lt' r hr c (by omega)
  · rw [tb_red r (by omega)]; exact tb_lt' r hr _ (by omega)

lemma tb_col {r r' : ℕ} (hr : r < 7) (hr' : r' < 7) (c : ℕ) (h : tb r c = tb r' c) : r = r' := by
  by_cases hc : c < 8
  · exact tb_col' c (by omega) r hr r' hr' h
  · rw [tb_red r (by omega), tb_red r' (by omega)] at h
    exact tb_col' _ (by omega) r hr r' hr' h

lemma tb_near {r : ℕ} (hr : r < 7) (c : ℕ) {d : ℕ} (hd : d < 7) (h0 : 0 < d) :
    tb r c + c ≠ tb r (c + d) + (c + d) := by
  by_cases hc : c < 8
  · exact tb_near' r hr c (by omega) d hd h0
  · have h := tb_near' r hr (8 + c % 2) (by omega) d hd h0
    rw [tb_par r (c := c) (c' := 8 + c % 2) (by omega) (by omega) (by omega),
      tb_par r (c := c + d) (c' := 8 + c % 2 + d) (by omega) (by omega) (by omega)]
    omega

lemma tb_up {r : ℕ} (hr : r < 7) (c : ℕ) :
    tb r c ≤ r + up r + (if r < 3 ∧ c = spc r then 3 else 0) := by
  by_cases hc : c < 8
  · exact tb_up' r hr c (by omega)
  · rw [tb_red r (by omega)]
    have h := tb_up' r hr (8 + c % 2) (by omega)
    have h3 : ¬ (r < 3 ∧ 8 + c % 2 = spc r) := by
      rintro ⟨h, h'⟩; interval_cases r <;> simp [spc] at h' <;> omega
    rw [if_neg h3] at h
    exact h.trans (by omega)

lemma tb_dn {r : ℕ} (hr : r < 7) (c : ℕ) : r + 1 ≤ tb r c + dn r := by
  by_cases hc : c < 8
  · exact tb_dn' r hr c (by omega)
  · rw [tb_red r (by omega)]; exact tb_dn' r hr _ (by omega)

/-! ### The square is latin -/

section latin
variable {n a b : ℕ}

lemma rho_lt (ha : 7 ≤ a) (hab : a < b) (hb : b < n) {r : ℕ} (hr : r < n) (c : ℕ) :
    rho a b r c < n := by
  unfold rho
  split_ifs with h
  · have := tb_lt h c; omega
  all_goals omega

lemma sym_lt (ha : 7 ≤ a) (hab : a < b) (hb : b < n) {r c : ℕ} (hr : r < n) (hc : c < n) :
    sym n a b r c < n := by
  have := rho_lt ha hab hb hr c
  unfold sym wrap; split_ifs <;> omega

lemma sym_col (ha : 7 ≤ a) (hab : a < b) (hb : b < n) {r r' c : ℕ} (hr : r < n) (hr' : r' < n)
    (h : sym n a b r c = sym n a b r' c) : r = r' := by
  have h1 := rho_lt ha hab hb hr c
  have h2 := rho_lt ha hab hb hr' c
  have h3 : rho a b r c = rho a b r' c := by
    unfold sym wrap at h; split_ifs at h <;> omega
  by_cases q : r < 7 <;> by_cases q' : r' < 7
  · simp only [rho, q, q', if_true] at h3; exact tb_col q q' c h3
  · have := tb_lt q c
    simp only [rho, q, q', if_true, if_false] at h3; split_ifs at h3 <;> omega
  · have := tb_lt q' c
    simp only [rho, q, q', if_true, if_false] at h3; split_ifs at h3 <;> omega
  · simp only [rho, q, q', if_false] at h3; split_ifs at h3 <;> omega

lemma sym_row_lt (ha : 7 ≤ a) (hab : a < b) (hb : b < n) (hp : a % 2 = b % 2) (hn : n % 2 = 0)
    (h16 : 16 ≤ n) {r c c' : ℕ} (hr : r < n) (hc' : c' < n) (hcc : c < c') :
    sym n a b r c ≠ sym n a b r c' := by
  intro h
  have h1 := rho_lt ha hab hb hr c
  have h2 := rho_lt ha hab hb hr c'
  by_cases q : r < 7
  · have l1 := tb_lt q c
    have l2 := tb_lt q c'
    simp only [sym, wrap, rho, q, if_true] at h
    have key : tb r c + c = tb r c' + c' ∨ tb r c + c + n = tb r c' + c' := by
      split_ifs at h <;> omega
    rcases key with k | k
    · obtain ⟨d, rfl⟩ : ∃ d, c' = c + d := ⟨c' - c, by omega⟩
      exact tb_near q c (d := d) (by omega) (by omega) k
    · obtain ⟨e, he⟩ : ∃ e, n = c' + e := ⟨n - c', by omega⟩
      have h3 := tb_wrap' r q c (by omega) e (by omega) (by omega)
      rw [tb_par r (c := c') (c' := 8 + e % 2) (by omega) (by omega) (by omega)] at k
      omega
  · simp only [sym, wrap, rho, q, if_false] at h
    split_ifs at h <;> omega

lemma sym_row (ha : 7 ≤ a) (hab : a < b) (hb : b < n) (hp : a % 2 = b % 2) (hn : n % 2 = 0)
    (h16 : 16 ≤ n) {r c c' : ℕ} (hr : r < n) (hc : c < n) (hc' : c' < n)
    (h : sym n a b r c = sym n a b r c') : c = c' := by
  rcases lt_trichotomy c c' with l | l | l
  · exact absurd h (sym_row_lt ha hab hb hp hn h16 hr hc' l)
  · exact l
  · exact absurd h.symm (sym_row_lt ha hab hb hp hn h16 hr hc l)

end latin

/-! ### Every transversal uses two of the three special cells -/

lemma sum_head {n : ℕ} (h : 7 ≤ n) (f : ℕ → ℕ) :
    ∑ r ∈ range n, (if r < 7 then f r else 0) = ∑ r ∈ range 7, f r := by
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  omega

lemma sum_one {n a : ℕ} (h : a < n) (d : ℕ) :
    ∑ r ∈ range n, (if r = a then d else 0) = d := by
  rw [Finset.sum_ite_eq' (range n) a (fun _ => d), if_pos (mem_range.mpr h)]

/-- The excess argument. The row indices, the columns and the symbols of a transversal all sum to
`0 + 1 + ⋯ + (n - 1)`, so the effective rows sum to a multiple of `n`; this multiple is at distance
at least `n / 2` from `0 + 1 + ⋯ + (n - 1)`. With at most one special cell the distance is smaller. -/
theorem two_special {n m a b : ℕ} (hm : n = 2 * m) (ha : 7 ≤ a) (hab : a < b) (hb : b < n)
    (hD : b + 10 < a + m) (t : ℕ → ℕ) (ht : ∀ r < n, t r < n)
    (hcol : ∑ r ∈ range n, t r = ∑ r ∈ range n, r)
    (hsym : ∑ r ∈ range n, sym n a b r (t r) = ∑ r ∈ range n, r) :
    (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 0 ∧ t 2 = 3) ∨ (t 1 = 1 ∧ t 2 = 3) := by
  obtain ⟨D, rfl⟩ : ∃ D, b = a + D := ⟨b - a, by omega⟩
  -- the effective rows sum to a multiple of `n`
  obtain ⟨W, hW⟩ : ∃ W, ∑ r ∈ range n, rho a (a + D) r (t r) = n * W := by
    refine ⟨∑ r ∈ range n, (if rho a (a + D) r (t r) + t r < n then 0 else 1), ?_⟩
    have h1 : ∑ r ∈ range n, (rho a (a + D) r (t r) + t r) =
        ∑ r ∈ range n, (sym n a (a + D) r (t r) +
          n * (if rho a (a + D) r (t r) + t r < n then 0 else 1)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold sym wrap
      split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsym, hcol, ← Finset.mul_sum] at h1
    omega
  have hG : (∑ r ∈ range n, r) * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
  -- upper bound for the effective rows
  have hup : ∑ r ∈ range n, rho a (a + D) r (t r) ≤ ∑ r ∈ range n, r +
      (∑ r ∈ range 7, (up r + if r < 3 ∧ t r = spc r then 3 else 0) + D) := by
    have e1 := sum_head (n := n) (by omega) fun r =>
      up r + if r < 3 ∧ t r = spc r then 3 else 0
    have e2 := sum_one (n := n) (a := a) (by omega) D
    have key : ∑ r ∈ range n, rho a (a + D) r (t r) ≤ ∑ r ∈ range n,
        (r + ((if r < 7 then (up r + if r < 3 ∧ t r = spc r then 3 else 0) else 0) +
          (if r = a then D else 0))) := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases q : r < 7
      · have h1 := tb_up q (t r)
        have h2 : r ≠ a := by omega
        simp only [rho, q, h2, if_true, if_false]
        omega
      · simp only [rho, q, if_false]
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2] at key
    exact key
  have hdn : ∑ r ∈ range n, r + ∑ _r ∈ range 7, 1 ≤ ∑ r ∈ range n, rho a (a + D) r (t r) +
      (∑ r ∈ range 7, dn r + D) := by
    have e1 := sum_head (n := n) (by omega) dn
    have e2 := sum_one (n := n) (a := a + D) (by omega) D
    have e3 := sum_head (n := n) (by omega) fun _ => 1
    have key : ∑ r ∈ range n, (r + if r < 7 then 1 else 0) ≤ ∑ r ∈ range n,
        (rho a (a + D) r (t r) + ((if r < 7 then dn r else 0) +
          (if r = a + D then D else 0))) := by
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases q : r < 7
      · have h1 := tb_dn q (t r)
        have h2 : r ≠ a + D := by omega
        simp only [rho, q, h2, if_true, if_false]
        omega
      · simp only [rho, q, if_false]
        split_ifs <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e2, e3] at key
    exact key
  have hdn7 : ∑ r ∈ range 7, dn r = 17 := by decide
  have hup7 : ∑ r ∈ range 7, (up r + if r < 3 ∧ t r = spc r then 3 else 0) =
      7 + ((if t 0 = 0 then 3 else 0) + (if t 1 = 1 then 3 else 0) +
        (if t 2 = 3 then 3 else 0)) := by
    simp [Finset.sum_range_succ, up, spc]
    omega
  rw [hup7] at hup
  have h17 : ∑ _r ∈ range 7, 1 = 7 := by decide
  rw [hdn7, h17] at hdn
  by_contra hno
  have hsp : (if t 0 = 0 then 3 else 0) + (if t 1 = 1 then 3 else 0) +
      (if t 2 = 3 then 3 else 0) ≤ 3 := by
    split_ifs <;> omega
  rw [hW] at hup hdn
  generalize ∑ r ∈ range n, r = G at hG hup hdn
  subst hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have e1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e1] at hG
  have hG' : G = (k + 1) * (2 * k + 1) := by nlinarith
  have h1 : (k + 1) * (2 * W) < (k + 1) * (2 * k + 2) := by nlinarith
  have h2 : (k + 1) * (2 * k) < (k + 1) * (2 * W) := by nlinarith
  have h3 := Nat.lt_of_mul_lt_mul_left h1
  have h4 := Nat.lt_of_mul_lt_mul_left h2
  omega

/-! ### Stretching a transversal

`str p q J` inserts `J` new positions before `p` and `J` more before `q`. A transversal `T` of the
square of order `n₀` is stretched to order `n₀ + 2 * J` by moving its old cells along with the
rows and columns and filling the new rows with two runs `column = row + constant`. -/

def str (p q J x : ℕ) : ℕ := if x < p then x else if x < q then x + J else x + 2 * J

def ext (p₁ p₂ q₁ q₂ J : ℕ) (T : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r < p₁ then str q₁ q₂ J (T r)
  else if r < p₁ + J then r - p₁ + q₁
  else if r < p₂ + J then str q₁ q₂ J (T (r - J))
  else if r < p₂ + 2 * J then r - p₂ + q₂
  else str q₁ q₂ J (T (r - 2 * J))

/-- The number of times `n₀` has to be subtracted from `x + c` so that it does not move. -/
def lev (p₁ p₂ q₂ x c : ℕ) : ℕ :=
  if p₁ ≤ x ∧ x < p₂ then 1 else (if p₂ ≤ x then 1 else 0) + (if q₂ ≤ c then 1 else 0)

/-- The finite conditions on a transversal that make it stretchable: effective row and column lie in
corresponding blocks, and each symbol lies in the window left free by the run of its parity. -/
def Cell (n₀ a b p₁ p₂ q₁ q₂ : ℕ) (T : ℕ → ℕ) (r : ℕ) : Prop :=
  T r < n₀ ∧ ((p₁ ≤ rho a b r (T r) ∧ rho a b r (T r) < p₂) ↔ (q₁ ≤ T r ∧ T r < q₂)) ∧
  ((rho a b r (T r) + T r) % 2 = (p₁ + q₁) % 2 →
    p₁ + q₁ + lev p₁ p₂ q₂ (rho a b r (T r)) (T r) * n₀ ≤ rho a b r (T r) + T r + n₀ ∧
    rho a b r (T r) + T r < p₁ + q₁ + lev p₁ p₂ q₂ (rho a b r (T r)) (T r) * n₀) ∧
  ((rho a b r (T r) + T r) % 2 ≠ (p₁ + q₁) % 2 →
    p₂ + q₂ + lev p₁ p₂ q₂ (rho a b r (T r)) (T r) * n₀ ≤ rho a b r (T r) + T r + 2 * n₀ ∧
    rho a b r (T r) + T r + n₀ < p₂ + q₂ + lev p₁ p₂ q₂ (rho a b r (T r)) (T r) * n₀)

instance (n₀ a b p₁ p₂ q₁ q₂ : ℕ) (T : ℕ → ℕ) (r : ℕ) : Decidable (Cell n₀ a b p₁ p₂ q₁ q₂ T r) := by
  unfold Cell; infer_instance

structure Good (n₀ a b p₁ p₂ q₁ q₂ : ℕ) (T : ℕ → ℕ) : Prop where
  par : n₀ % 2 = 0
  hp₁ : 8 ≤ p₁
  ha : p₁ ≤ a
  hap : a < p₂
  hpb : p₂ ≤ b
  hb : b < n₀
  hq₁ : 8 ≤ q₁
  hq : q₁ ≤ q₂
  hq₂ : q₂ ≤ n₀
  hpq : q₂ + p₁ + 1 = q₁ + p₂
  hs₁ : p₁ + q₁ ≤ n₀
  hs₂ : n₀ ≤ p₂ + q₂
  cell : ∀ r < n₀, Cell n₀ a b p₁ p₂ q₁ q₂ T r
  inj : ∀ r < n₀, ∀ r' < n₀, T r = T r' → r = r'
  sinj : ∀ r < n₀, ∀ r' < n₀, sym n₀ a b r (T r) = sym n₀ a b r' (T r') → r = r'

section stretch
variable {n₀ a b p₁ p₂ q₁ q₂ J : ℕ} {T : ℕ → ℕ}

/-- Every row of the stretched square is an old row or belongs to one of the two runs. -/
lemma rows (hp : p₁ ≤ p₂) (hp₂ : p₂ ≤ n₀) {r : ℕ} (hr : r < n₀ + 2 * J) :
    (∃ x < n₀, r = str p₁ p₂ J x ∧
      ∀ q₁ q₂ T, ext p₁ p₂ q₁ q₂ J T r = str q₁ q₂ J (T x)) ∨
    (∃ i < J, r = p₁ + i ∧ ∀ q₁ q₂ T, ext p₁ p₂ q₁ q₂ J T r = q₁ + i) ∨
    (∃ i < J, r = p₂ + J + i ∧ ∀ q₁ q₂ T, ext p₁ p₂ q₁ q₂ J T r = q₂ + J + i) := by
  by_cases h1 : r < p₁
  · refine Or.inl ⟨r, by omega, ?_, fun q₁ q₂ T => ?_⟩
    · simp [str, h1]
    · simp [ext, h1]
  by_cases h2 : r < p₁ + J
  · refine Or.inr (Or.inl ⟨r - p₁, by omega, by omega, fun q₁ q₂ T => ?_⟩)
    simp only [ext, h1, h2, if_true, if_false]; omega
  by_cases h3 : r < p₂ + J
  · refine Or.inl ⟨r - J, by omega, ?_, fun q₁ q₂ T => ?_⟩
    · unfold str; split_ifs <;> omega
    · simp only [ext, h1, h2, h3, if_true, if_false]
  by_cases h4 : r < p₂ + 2 * J
  · refine Or.inr (Or.inr ⟨r - p₂ - J, by omega, by omega, fun q₁ q₂ T => ?_⟩)
    simp only [ext, h1, h2, h3, h4, if_true, if_false]; omega
  · refine Or.inl ⟨r - 2 * J, by omega, ?_, fun q₁ q₂ T => ?_⟩
    · unfold str; split_ifs <;> omega
    · simp only [ext, h1, h2, h3, h4, if_false]

lemma str_inj {p q x y : ℕ} (_hpq : p ≤ q) (h : str p q J x = str p q J y) : x = y := by
  unfold str at h; split_ifs at h <;> omega

/-- Effective rows move along with the rows. -/
lemma rho_str (G : Good n₀ a b p₁ p₂ q₁ q₂ T) (hJ : J % 2 = 0) {x c : ℕ} :
    rho (a + J) (b + 2 * J) (str p₁ p₂ J x) (str q₁ q₂ J c) = str p₁ p₂ J (rho a b x c) := by
  obtain ⟨-, hp₁, ha, hap, hpb, hb, hq₁, hq, hq₂, -, -, -, -, -, -⟩ := G
  have hc : str q₁ q₂ J c % 2 = c % 2 := by unfold str; split_ifs <;> omega
  by_cases q : x < 7
  · have e1 : str p₁ p₂ J x = x := by unfold str; rw [if_pos (by omega)]
    have e2 : tb x (str q₁ q₂ J c) = tb x c := by
      by_cases h : c < q₁
      · unfold str; rw [if_pos h]
      · exact tb_par x (by unfold str; split_ifs <;> omega) (by omega) hc
    have l := tb_lt q c
    simp only [rho, e1, q, if_true, e2]
    unfold str; rw [if_pos (by omega)]
  · have e1 : ¬ str p₁ p₂ J x < 7 := by unfold str; split_ifs <;> omega
    have e2 : str p₁ p₂ J x = a + J ↔ x = a := by unfold str; split_ifs <;> omega
    have e3 : str p₁ p₂ J x = b + 2 * J ↔ x = b := by unfold str; split_ifs <;> omega
    simp only [rho, e1, q, if_false, e2, e3, hc]
    have sa : str p₁ p₂ J a = a + J := by unfold str; split_ifs <;> omega
    have sb : str p₁ p₂ J b = b + 2 * J := by unfold str; split_ifs <;> omega
    split_ifs <;> simp [sa, sb]

lemma rho_run₁ (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {i : ℕ} (hi : i < J) (c : ℕ) :
    rho (a + J) (b + 2 * J) (p₁ + i) c = p₁ + i := by
  obtain ⟨-, hp₁, ha, hap, hpb, hb, -, -, -, -, -, -, -, -, -⟩ := G
  unfold rho; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma rho_run₂ (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {i : ℕ} (hi : i < J) (c : ℕ) :
    rho (a + J) (b + 2 * J) (p₂ + J + i) c = p₂ + J + i := by
  obtain ⟨-, hp₁, ha, hap, hpb, hb, -, -, -, -, -, -, -, -, -⟩ := G
  unfold rho; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma ext_lt (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {r : ℕ} (hr : r < n₀ + 2 * J) :
    ext p₁ p₂ q₁ q₂ J T r < n₀ + 2 * J := by
  have hp := G.ha; have hp' := G.hap; have hp'' := G.hpb; have hb := G.hb
  have hq := G.hq; have hq₂ := G.hq₂
  rcases rows (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) hr with
    ⟨x, hx, -, e⟩ | ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩ <;> rw [e]
  · have := (G.cell x hx).1
    unfold str; split_ifs <;> omega
  · omega
  · omega

lemma ext_inj (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {r r' : ℕ} (hr : r < n₀ + 2 * J)
    (hr' : r' < n₀ + 2 * J) (h : ext p₁ p₂ q₁ q₂ J T r = ext p₁ p₂ q₁ q₂ J T r') : r = r' := by
  have hp := G.ha; have hp' := G.hap; have hp'' := G.hpb; have hb := G.hb
  have hq := G.hq; have hq₂ := G.hq₂
  rcases rows (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) hr with
    ⟨x, hx, e, f⟩ | ⟨i, hi, e, f⟩ | ⟨i, hi, e, f⟩ <;>
  rcases rows (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) hr' with
    ⟨x', hx', e', f'⟩ | ⟨i', hi', e', f'⟩ | ⟨i', hi', e', f'⟩ <;>
  rw [f, f'] at h
  · have := G.inj x hx x' hx' (str_inj hq h)
    rw [e, e', this]
  all_goals first
    | omega
    | (exfalso; unfold str at h; split_ifs at h <;> omega)

/-- Symbols of the old cells after stretching. -/
lemma sym_core (G : Good n₀ a b p₁ p₂ q₁ q₂ T) (hJ : J % 2 = 0) {x : ℕ} (hx : x < n₀) :
    ∃ y, y = sym n₀ a b x (T x) ∧ y < n₀ ∧
      sym (n₀ + 2 * J) (a + J) (b + 2 * J) (str p₁ p₂ J x) (str q₁ q₂ J (T x)) =
        if y % 2 = (p₁ + q₁) % 2 then (if y < p₁ + q₁ then y else y + 2 * J)
        else (if y + n₀ < p₂ + q₂ then y else y + 2 * J) := by
  obtain ⟨hT, hcl, hA, hB⟩ := G.cell x hx
  have hv : rho a b x (T x) < n₀ :=
    rho_lt (by have := G.hp₁; have := G.ha; omega) (by have := G.hap; have := G.hpb; omega) G.hb hx _
  have hr := rho_str G hJ (x := x) (c := T x)
  have hpar := G.par; have hp := G.ha; have hp' := G.hap; have hpb := G.hpb; have hb := G.hb
  have hq := G.hq; have hq₂ := G.hq₂; have hpq := G.hpq; have hs₁ := G.hs₁; have hs₂ := G.hs₂
  refine ⟨_, rfl, ?_, ?_⟩
  · unfold sym wrap; split_ifs <;> omega
  · unfold sym
    rw [hr]
    generalize rho a b x (T x) = v at *
    generalize T x = c at *
    clear hr
    by_cases m : p₁ ≤ v ∧ v < p₂
    · have m' := hcl.mp m
      simp only [lev, m, and_self, if_true] at hA hB
      have e1 : str p₁ p₂ J v = v + J := by unfold str; split_ifs <;> omega
      have e2 : str q₁ q₂ J c = c + J := by unfold str; split_ifs <;> omega
      rw [e1, e2]
      unfold wrap
      split_ifs <;> omega
    · have m' : ¬ (q₁ ≤ c ∧ c < q₂) := fun h => m (hcl.mpr h)
      simp only [lev, m, if_false] at hA hB
      by_cases h1 : p₂ ≤ v <;> by_cases h2 : q₂ ≤ c
      · have e1 : str p₁ p₂ J v = v + 2 * J := by unfold str; split_ifs <;> omega
        have e2 : str q₁ q₂ J c = c + 2 * J := by unfold str; split_ifs <;> omega
        simp only [h1, h2, if_true] at hA hB
        rw [e1, e2]; unfold wrap; split_ifs <;> omega
      · have e1 : str p₁ p₂ J v = v + 2 * J := by unfold str; split_ifs <;> omega
        have e2 : str q₁ q₂ J c = c := by unfold str; split_ifs <;> omega
        simp only [h1, h2, if_true, if_false] at hA hB
        rw [e1, e2]; unfold wrap; split_ifs <;> omega
      · have e1 : str p₁ p₂ J v = v := by unfold str; split_ifs <;> omega
        have e2 : str q₁ q₂ J c = c + 2 * J := by unfold str; split_ifs <;> omega
        simp only [h1, h2, if_true, if_false] at hA hB
        rw [e1, e2]; unfold wrap; split_ifs <;> omega
      · have e1 : str p₁ p₂ J v = v := by unfold str; split_ifs <;> omega
        have e2 : str q₁ q₂ J c = c := by unfold str; split_ifs <;> omega
        simp only [h1, h2, if_false] at hA hB
        rw [e1, e2]; unfold wrap; split_ifs <;> omega

lemma sym_run₁ (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {i : ℕ} (hi : i < J) :
    sym (n₀ + 2 * J) (a + J) (b + 2 * J) (p₁ + i) (q₁ + i) = p₁ + q₁ + 2 * i := by
  have := G.hs₁
  unfold sym; rw [rho_run₁ G hi]; unfold wrap; split_ifs <;> omega

lemma sym_run₂ (G : Good n₀ a b p₁ p₂ q₁ q₂ T) {i : ℕ} (hi : i < J) :
    sym (n₀ + 2 * J) (a + J) (b + 2 * J) (p₂ + J + i) (q₂ + J + i) + n₀ = p₂ + q₂ + 2 * i := by
  have := G.hs₂; have := G.hap; have := G.hpb; have := G.hb; have := G.hq₂
  unfold sym; rw [rho_run₂ G hi]; unfold wrap; split_ifs <;> omega

lemma ext_sinj (G : Good n₀ a b p₁ p₂ q₁ q₂ T) (hJ : J % 2 = 0) {r r' : ℕ}
    (hr : r < n₀ + 2 * J) (hr' : r' < n₀ + 2 * J)
    (h : sym (n₀ + 2 * J) (a + J) (b + 2 * J) r (ext p₁ p₂ q₁ q₂ J T r) =
      sym (n₀ + 2 * J) (a + J) (b + 2 * J) r' (ext p₁ p₂ q₁ q₂ J T r')) : r = r' := by
  have hp := G.ha; have hp' := G.hap; have hp'' := G.hpb; have hb := G.hb
  have hpar := G.par; have hpq := G.hpq
  rcases rows (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) hr with
    ⟨x, hx, e, f⟩ | ⟨i, hi, e, f⟩ | ⟨i, hi, e, f⟩ <;>
  rcases rows (p₁ := p₁) (p₂ := p₂) (by omega) (by omega) hr' with
    ⟨x', hx', e', f'⟩ | ⟨i', hi', e', f'⟩ | ⟨i', hi', e', f'⟩ <;>
  rw [f, f', e, e'] at h
  · obtain ⟨y, hy, -, s⟩ := sym_core G hJ hx
    obtain ⟨y', hy', -, s'⟩ := sym_core G hJ hx'
    rw [s, s'] at h
    have : y = y' := by split_ifs at h <;> omega
    rw [hy, hy'] at this
    rw [e, e', G.sinj x hx x' hx' this]
  · obtain ⟨y, -, -, s⟩ := sym_core G hJ hx
    have s' := sym_run₁ G hi'
    exfalso; rw [s, s'] at h; split_ifs at h <;> omega
  · obtain ⟨y, -, -, s⟩ := sym_core G hJ hx
    have s' := sym_run₂ G hi'
    exfalso; rw [s] at h; rw [← h] at s'; split_ifs at s' <;> omega
  · obtain ⟨y, -, -, s⟩ := sym_core G hJ hx'
    have s' := sym_run₁ G hi
    exfalso; rw [s, s'] at h; split_ifs at h <;> omega
  · have s := sym_run₁ G hi
    have s' := sym_run₁ G hi'
    omega
  · have s := sym_run₁ G hi
    have s' := sym_run₂ G hi'
    omega
  · obtain ⟨y, -, -, s⟩ := sym_core G hJ hx'
    have s' := sym_run₂ G hi
    exfalso; rw [s] at h; rw [h] at s'; split_ifs at s' <;> omega
  · have s := sym_run₂ G hi
    have s' := sym_run₁ G hi'
    omega
  · have s := sym_run₂ G hi
    have s' := sym_run₂ G hi'
    omega

end stretch

/-! ### The theorem -/

/-- Columns `c`, `c'` of two transversals in the same old row stay different after stretching. -/
def Differ (q e q' e' c c' : ℕ) : Prop := c ≠ c' ∧ ((q ≤ c ∧ c < e) ↔ (q' ≤ c' ∧ c' < e'))

instance (q e q' e' c c' : ℕ) : Decidable (Differ q e q' e' c c') := by
  unfold Differ; infer_instance

lemma Differ.str_ne {q e q' e' c c' : ℕ} (h : Differ q e q' e' c c') (h1 : q ≤ e') (h2 : q' ≤ e)
    (J : ℕ) : str q e J c ≠ str q' e' J c' := by
  obtain ⟨h, h'⟩ := h
  unfold str; split_ifs <;> omega

theorem assemble {n₀ m a b p₁ p₂ q e q' e' q'' e'' : ℕ} {T T' T'' : ℕ → ℕ}
    (G : Good n₀ a b p₁ p₂ q e T) (G' : Good n₀ a b p₁ p₂ q' e' T')
    (G'' : Good n₀ a b p₁ p₂ q'' e'' T'') (hm : n₀ = 2 * m)
    (hab : a % 2 = b % 2) (hD : b + 10 < a + m) (hq : q ≠ q' ∧ e ≠ e')
    (hx : q ≤ e' ∧ q' ≤ e ∧ q ≤ e'' ∧ q'' ≤ e ∧ q' ≤ e'' ∧ q'' ≤ e')
    (hno : ∀ x < n₀, Differ q e q' e' (T x) (T' x) ∨ Differ q e q'' e'' (T x) (T'' x) ∨
      Differ q' e' q'' e'' (T' x) (T'' x))
    {J : ℕ} (hJ : J % 2 = 0) {n : ℕ} (hnJ : n = n₀ + 2 * J) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧
      (∃ T, IsTransversal L T) ∧
      (∀ T T', IsTransversal L T → IsTransversal L T' → ∃ r, T r = T' r) ∧
      ¬ ∃ r c, ∀ T, IsTransversal L T → T r = c := by
  subst hnJ
  have h1 : 7 ≤ a + J := by have := G.hp₁; have := G.ha; omega
  have h2 : a + J < b + 2 * J := by have := G.hap; have := G.hpb; omega
  have h3 : b + 2 * J < n₀ + 2 * J := by have := G.hb; omega
  have h4 : (a + J) % 2 = (b + 2 * J) % 2 := by omega
  have h5 : (n₀ + 2 * J) % 2 = 0 := by omega
  let L : Fin (n₀ + 2 * J) → Fin (n₀ + 2 * J) → Fin (n₀ + 2 * J) := fun r c =>
    ⟨sym (n₀ + 2 * J) (a + J) (b + 2 * J) r c, sym_lt h1 h2 h3 r.2 c.2⟩
  -- stretched transversals
  have tr : ∀ {q e : ℕ} {T : ℕ → ℕ}, Good n₀ a b p₁ p₂ q e T →
      ∃ S : Fin (n₀ + 2 * J) → Fin (n₀ + 2 * J), IsTransversal L S ∧ ∀ r : Fin (n₀ + 2 * J), (S r : ℕ) = ext p₁ p₂ q e J T r := by
    intro q e T G
    refine ⟨fun r => ⟨ext p₁ p₂ q e J T r, by have := ext_lt (J := J) G (r := r) (by omega); omega⟩,
      ⟨?_, ?_⟩, fun _ => rfl⟩
    · refine Finite.injective_iff_bijective.mp fun r r' h => Fin.ext ?_
      exact ext_inj (J := J) G (by omega) (by omega) (congrArg Fin.val h)
    · refine Finite.injective_iff_bijective.mp fun r r' h => Fin.ext ?_
      have h' : sym (n₀ + 2 * J) (a + J) (b + 2 * J) r (ext p₁ p₂ q e J T r) =
          sym (n₀ + 2 * J) (a + J) (b + 2 * J) r' (ext p₁ p₂ q e J T r') := congrArg Fin.val h
      exact ext_sinj G hJ (by omega) (by omega) h'
  -- every transversal uses two special cells
  have sp : ∀ S : Fin (n₀ + 2 * J) → Fin (n₀ + 2 * J), IsTransversal L S →
      ((S ⟨0, by omega⟩ : ℕ) = 0 ∧ (S ⟨1, by omega⟩ : ℕ) = 1) ∨
      ((S ⟨0, by omega⟩ : ℕ) = 0 ∧ (S ⟨2, by omega⟩ : ℕ) = 3) ∨
      ((S ⟨1, by omega⟩ : ℕ) = 1 ∧ (S ⟨2, by omega⟩ : ℕ) = 3) := by
    intro S hS
    have ev : ∀ r : Fin (n₀ + 2 * J), (fun r : ℕ => if h : r < n₀ + 2 * J then (S ⟨r, h⟩ : ℕ) else 0) r = S r :=
      fun r => by simp
    have := two_special (n := n₀ + 2 * J) (m := m + J) (a := a + J) (b := b + 2 * J) (by omega) h1 h2 h3
      (by omega) (fun r => if h : r < n₀ + 2 * J then (S ⟨r, h⟩ : ℕ) else 0)
      (fun r hr => by simp only [hr, dif_pos]; exact (S ⟨r, hr⟩).2)
      (by
        rw [Finset.sum_range, Finset.sum_range]
        simp only [ev]
        exact hS.1.sum_comp fun i : Fin (n₀ + 2 * J) => (i : ℕ))
      (by
        rw [Finset.sum_range, Finset.sum_range]
        simp only [ev]
        exact hS.2.sum_comp fun i : Fin (n₀ + 2 * J) => (i : ℕ))
    simpa [show 0 < n₀ + 2 * J by omega, show 1 < n₀ + 2 * J by omega, show 2 < n₀ + 2 * J by omega] using this
  refine ⟨L, ⟨fun r => ?_, fun c => ?_⟩, ?_, ?_, ?_⟩
  · refine Finite.injective_iff_bijective.mp fun c c' h => Fin.ext ?_
    exact sym_row h1 h2 h3 h4 h5 (by omega) r.2 c.2 c'.2 (congrArg Fin.val h)
  · refine Finite.injective_iff_bijective.mp fun r r' h => Fin.ext ?_
    exact sym_col h1 h2 h3 r.2 r'.2 (congrArg Fin.val h)
  · obtain ⟨S, hS, -⟩ := tr G
    exact ⟨S, hS⟩
  · intro S S' hS hS'
    rcases sp S hS with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;>
    rcases sp S' hS' with ⟨x', y'⟩ | ⟨x', y'⟩ | ⟨x', y'⟩ <;>
    first
      | exact ⟨_, Fin.ext (x.trans x'.symm)⟩
      | exact ⟨_, Fin.ext (y.trans y'.symm)⟩
      | exact ⟨_, Fin.ext (x.trans y'.symm)⟩
      | exact ⟨_, Fin.ext (y.trans x'.symm)⟩
  · rintro ⟨r, c, h⟩
    obtain ⟨S, hS, f⟩ := tr G
    obtain ⟨S', hS', f'⟩ := tr G'
    obtain ⟨S'', hS'', f''⟩ := tr G''
    have g := f r; have g' := f' r; have g'' := f'' r
    rw [h S hS] at g; rw [h S' hS'] at g'; rw [h S'' hS''] at g''
    have hp := G.ha; have hp' := G.hap; have hpb := G.hpb; have hb := G.hb
    rcases rows (n₀ := n₀) (J := J) (p₁ := p₁) (p₂ := p₂) (by omega) (by omega)
      (r := (r : ℕ)) (by omega) with ⟨x, hxn, -, k⟩ | ⟨i, hi, -, k⟩ | ⟨i, hi, -, k⟩ <;>
    rw [k] at g g' g''
    · rcases hno x hxn with d | d | d
      · exact d.str_ne hx.1 hx.2.1 J (g.symm.trans g')
      · exact d.str_ne hx.2.2.1 hx.2.2.2.1 J (g.symm.trans g'')
      · exact d.str_ne hx.2.2.2.2.1 hx.2.2.2.2.2 J (g'.symm.trans g'')
    · omega
    · omega

/-! ### Base transversals of orders 28 and 30, found by a computer search -/

def t28a : List ℕ :=
  [0, 1, 27, 3, 6, 7, 4, 8, 9, 10, 11, 12, 14, 15,
   13, 16, 17, 19, 20, 18, 5, 21, 22, 23, 24, 25, 26, 2]

def t28b : List ℕ :=
  [0, 26, 3, 4, 2, 5, 24, 6, 7, 8, 9, 13, 10, 12,
   17, 14, 11, 16, 18, 15, 1, 19, 20, 21, 22, 23, 25, 27]

def t28c : List ℕ :=
  [2, 1, 3, 22, 23, 25, 0, 4, 5, 6, 7, 10, 8, 9,
   11, 12, 13, 15, 16, 14, 27, 17, 18, 19, 20, 21, 26, 24]

def t30a : List ℕ :=
  [0, 1, 28, 4, 5, 2, 6, 7, 8, 9, 10, 11, 12, 16, 13,
   15, 17, 18, 14, 22, 19, 20, 21, 3, 23, 24, 25, 26, 27, 29]

def t30b : List ℕ :=
  [0, 5, 3, 6, 8, 9, 7, 10, 11, 12, 13, 14, 16, 17, 18,
   20, 21, 19, 15, 4, 22, 23, 24, 25, 26, 27, 28, 29, 1, 2]

def t30c : List ℕ :=
  [27, 1, 3, 2, 25, 29, 26, 4, 5, 6, 7, 8, 11, 13, 10,
   12, 9, 14, 15, 28, 16, 17, 18, 19, 20, 21, 22, 23, 24, 0]

lemma good28a : Good 28 18 20 11 20 12 20 fun r => t28a.getD r 0 := by
  constructor <;> decide +kernel
lemma good28b : Good 28 18 20 11 20 10 18 fun r => t28b.getD r 0 := by
  constructor <;> decide +kernel
lemma good28c : Good 28 18 20 11 20 8 16 fun r => t28c.getD r 0 := by
  constructor <;> decide +kernel
lemma good30a : Good 30 19 23 12 20 12 19 fun r => t30a.getD r 0 := by
  constructor <;> decide +kernel
lemma good30b : Good 30 19 23 12 20 15 22 fun r => t30b.getD r 0 := by
  constructor <;> decide +kernel
lemma good30c : Good 30 19 23 12 20 9 16 fun r => t30c.getD r 0 := by
  constructor <;> decide +kernel

end LatinExcess

open LatinExcess in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17547_c2.main := by
  intro n hn he
  have h2 : n % 2 = 0 := Nat.even_iff.mp he
  rcases Nat.lt_or_ge (n % 4) 2 with h4 | h4
  · exact assemble (m := 14) good28a good28b good28c (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (J := (n - 28) / 2) (by omega)
      (by omega)
  · exact assemble (m := 15) good30a good30b good30c (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel) (J := (n - 30) / 2) (by omega)
      (by omega)
