import OMAReductions.R_oeis_a284670_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a284670.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction
--   oeis-a284670.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @J3FaRR
-- H1 := ∀ k : ℕ, 22000 < k → k ≤ 44000 → Odd k → 14 + (k - 14) % 4096 ∉ [19, 49, …, 4053] → P k

/-! For every odd `k` in `(22000, 44000]` (the listed residues are not even needed), the last
`136` decimal digits of `5 ^ k` already contain all ten digits `0, …, 9`; the worst case needs
`131` of them. The kernel walks `v = 5 ^ k mod 10 ^ 136` through `k = 22001, 22003, …` by
`v ↦ 25 v mod 10 ^ 136`, in 11 blocks of 1000 exponents each starting from a fresh
`5 ^ k mod 10 ^ 136`, and reads the digits of `v` from the right until all ten have been seen
(`ok`). The lemma `ok_sound` turns a successful read of `n mod 10 ^ f` into membership in
`Nat.digits 10 n`.
Example satisfying every hypothesis: `k = 22001` is odd and `14 + 21987 % 4096 = 1521` is not in
the list; the last digits of `5 ^ 22001` contain all ten digits, so `P 22001` holds.
The earlier block `(11000, 22000]` on main (proof by the Left to Solve bot pipeline) also reads a
low-digit window; here `128` digits would not suffice (`k = 28689` needs `131`). -/

namespace A284670Step

open OMA.S_oeis_a284670

/-- Read decimal digits of `x` from the right (at most `f` of them), crossing off each digit
from `need`; succeeds once `need` is empty. -/
def ok : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | f + 1, x, a :: l => if x = 0 then false else ok f (x / 10) ((a :: l).erase (x % 10))

theorem ok_sound : ∀ (f n : ℕ) (need : List ℕ), ok f (n % 10 ^ f) need = true →
    ∀ d ∈ need, d ∈ Nat.digits 10 n
  | _, _, [], _, d, hd => by simp at hd
  | 0, _, _ :: _, h, _, _ => by simp [ok] at h
  | f + 1, n, a :: l, h, d, hd => by
    have e1 : n % 10 ^ (f + 1) % 10 = n % 10 :=
      Nat.mod_mod_of_dvd n (dvd_pow_self 10 (Nat.succ_ne_zero f))
    have e2 : n % 10 ^ (f + 1) / 10 = n / 10 % 10 ^ f := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    simp only [ok] at h
    split_ifs at h with hx
    rw [e1, e2] at h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at hx
      · exact hp
    rw [Nat.digits_def' (by norm_num) hn]
    by_cases hdn : d = n % 10
    · exact hdn ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _
        (ok_sound f (n / 10) _ h d ((List.mem_erase_of_ne hdn).2 hd))

def W : ℕ := 10 ^ 136

def L0 : List ℕ := [19, 49, 61, 77, 253, 315, 317, 719, 855, 981, 1011, 1043,
    1083, 1199, 1339, 1351, 1437, 1479, 1597, 1689, 1757, 1873, 1879, 2005,
    2067, 2109, 2247, 2345, 2363, 2561, 2875, 2903, 3017, 3059, 3131, 3387,
    3667, 3805, 4053]

def ten : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, k, v => ok 136 v ten && run c (k + 2) (v * 25 % W)

theorem run_spec : ∀ (c k : ℕ), run c k (5 ^ k % W) = true →
    ∀ j < c, ok 136 (5 ^ (k + 2 * j) % W) ten = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | c + 1, k, h, j, hj => by
    simp only [run, Bool.and_eq_true] at h
    rcases j with _ | j
    · simpa using h.1
    · have hv : 5 ^ k % W * 25 % W = 5 ^ (k + 2) % W := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_add]; norm_num
      rw [hv] at h
      have := run_spec c (k + 2) h.2 j (by omega)
      rwa [show k + 2 + 2 * j = k + 2 * (j + 1) by ring] at this

set_option maxRecDepth 100000 in
theorem c0 : run 1000 (22001 + 2000 * 0) (5 ^ (22001 + 2000 * 0) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : run 1000 (22001 + 2000 * 1) (5 ^ (22001 + 2000 * 1) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : run 1000 (22001 + 2000 * 2) (5 ^ (22001 + 2000 * 2) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : run 1000 (22001 + 2000 * 3) (5 ^ (22001 + 2000 * 3) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : run 1000 (22001 + 2000 * 4) (5 ^ (22001 + 2000 * 4) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : run 1000 (22001 + 2000 * 5) (5 ^ (22001 + 2000 * 5) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : run 1000 (22001 + 2000 * 6) (5 ^ (22001 + 2000 * 6) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : run 1000 (22001 + 2000 * 7) (5 ^ (22001 + 2000 * 7) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : run 1000 (22001 + 2000 * 8) (5 ^ (22001 + 2000 * 8) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : run 1000 (22001 + 2000 * 9) (5 ^ (22001 + 2000 * 9) % W) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : run 1000 (22001 + 2000 * 10) (5 ^ (22001 + 2000 * 10) % W) = true := by decide +kernel

theorem allc (a : ℕ) (ha : a < 11) :
    run 1000 (22001 + 2000 * a) (5 ^ (22001 + 2000 * a) % W) = true := by
  interval_cases a
  exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]

theorem main_k (k : ℕ) (hlo : 22000 < k) (hhi : k ≤ 44000) (hodd : Odd k) : P k := by
  obtain ⟨m, rfl⟩ := hodd
  have ha : (m - 11000) / 1000 < 11 := by omega
  have hj : (m - 11000) % 1000 < 1000 := Nat.mod_lt _ (by norm_num)
  have h := run_spec 1000 _ (allc _ ha) _ hj
  rw [show 22001 + 2000 * ((m - 11000) / 1000) + 2 * ((m - 11000) % 1000) = 2 * m + 1 by omega] at h
  have hd := ok_sound 136 (5 ^ (2 * m + 1)) ten h
  unfold P
  ext d
  simp only [List.mem_toFinset, Finset.mem_range]
  constructor
  · exact Nat.digits_lt_base (by norm_num)
  · intro hd10
    exact hd d (by simp only [ten]; interval_cases d <;> simp)

end A284670Step

theorem OMA.solution : OMA.R_oeis_a284670_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun k hlo hhi hodd _ => A284670Step.main_k k hlo hhi hodd
