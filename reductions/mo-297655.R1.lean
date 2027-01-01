import OMAStatements.S_mo_297655
import Mathlib

/-!
First reduction of MathOverflow 297655 (a stronger form of the Erdős–Turán conjecture).

`APFree k S` (statement file) says that `S ⊆ ℕ` contains no `k`-term arithmetic progression
with positive difference.  The target: for each `k ≥ 1` there is `c` with
`∑_{n ∈ F} 1/n ≤ c` for every finite `F` inside a `k`-AP-free set `S` of positive integers.

* `H1`: the Erdős–Turán conjecture for lengths `k ≥ 5` — a set of positive integers whose
  reciprocal sums over finite subsets are unbounded contains a `k`-term progression.  Open.
* `H2`: Bloom–Sisask (arXiv:2007.03528, 2020) — a subset of `{1, …, N}` free of non-trivial
  3-term progressions has at most `C · N / (log N)^(1+c)` elements, `C, c > 0` absolute.

`main`: `k = 1, 2` are trivial (`S` is empty, resp. has at most one element).  `k = 3`
follows from `H2` by splitting `F` into dyadic blocks `[2^j, 2^(j+1))`: the `j`-th block
contributes at most `2C / ((j+1) log 2)^(1+c)`, and `∑_j (j+1)^(-1-c) < ∞`.  For `k ≥ 4`,
`H1` at length `k+1` gives the bound: if no `c` worked, finite `k`-AP-free blocks of
reciprocal sum `≥ 1` could be placed far enough apart (`2 · max of earlier blocks < min of
next block`) so that their union is `(k+1)`-AP-free with unbounded reciprocal sums; in a
`(k+1)`-term progression either all terms lie in one block, or the first strict increase of
the block index is at its first term and the last `k` terms lie in one block.
-/

namespace OMA.R_mo_297655_R1

open OMA.S_mo_297655 (APFree)

/-- `H1`: the Erdős–Turán conjecture for lengths `k ≥ 5` (open).  A set of positive integers
whose reciprocal sums over finite subsets are unbounded contains a `k`-term progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) →
    (∀ B : ℝ, ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S ∧ B < ∑ n ∈ F, (1 : ℝ) / n) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- `H2`: Bloom–Sisask, arXiv:2007.03528: a subset of `{1, …, N}` with no non-trivial
3-term arithmetic progression has at most `C · N / (log N)^(1+c)` elements. -/
def H2 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ,
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → APFree 3 (A : Set ℕ) →
    (A.card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + c)

/-! ### General helpers -/

lemma apfree_mono {k : ℕ} {S T : Set ℕ} (h : APFree k S) (hTS : T ⊆ S) : APFree k T :=
  fun ⟨a, d, hd, ha⟩ => h ⟨a, d, hd, fun i hi => hTS (ha i hi)⟩

lemma dyadic_exists (n J : ℕ) (h1 : 1 ≤ n) (h2 : n < 2 ^ J) :
    ∃ j < J, 2 ^ j ≤ n ∧ n < 2 ^ (j + 1) := by
  induction J with
  | zero => omega
  | succ J ih =>
    rcases lt_or_ge n (2 ^ J) with h | h
    · obtain ⟨j, hj, hj1, hj2⟩ := ih h
      exact ⟨j, by omega, hj1, hj2⟩
    · exact ⟨J, Nat.lt_succ_self J, h, h2⟩

lemma harmonic_le {A : Finset ℕ} {N : ℕ} (hpos : ∀ n ∈ A, 0 < n) (hle : ∀ n ∈ A, n ≤ N) :
    ∑ n ∈ A, (1 : ℝ) / n ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / k := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => by positivity)
  intro n hn
  exact Finset.mem_Icc.mpr ⟨hpos n hn, hle n hn⟩

/-! ### The `k = 3` case from `H2` -/

lemma block_bound {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (hlog2 : 0 < Real.log 2)
    (hBS : ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) →
      APFree 3 (A : Set ℕ) → (A.card : ℝ) ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + c))
    (j : ℕ) (A : Finset ℕ) (hpos : ∀ n ∈ A, 0 < n) (hfree : APFree 3 (A : Set ℕ))
    (hlo : ∀ n ∈ A, 2 ^ j ≤ n) (hhi : ∀ n ∈ A, n < 2 ^ (j + 1)) :
    ∑ n ∈ A, (1 : ℝ) / n ≤ (2 * C / (Real.log 2) ^ (1 + c)) * (((j + 1 : ℕ) : ℝ) ^ (1 + c))⁻¹ := by
  have hpow1 : ∀ nn : ℕ, 1 ≤ (2 : ℕ) ^ nn := fun nn => Nat.one_le_two_pow
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hpow : (0 : ℝ) < (Real.log 2) ^ (1 + c) := Real.rpow_pos_of_pos hlog2 _
  have hjpos : (0 : ℝ) < ((j : ℝ) + 1) := by positivity
  have hjpow : (0 : ℝ) < ((j : ℝ) + 1) ^ (1 + c) := Real.rpow_pos_of_pos hjpos _
  have hcard : (A.card : ℝ) ≤ C * ((2 : ℝ) ^ (j + 1)) / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c) := by
    have h1 := hBS (2 ^ (j + 1)) (by
      have h2 : 1 ≤ 2 ^ j := hpow1 j
      rw [pow_succ]; omega) A ?_ hfree
    · simpa [Nat.cast_pow] using h1
    · intro a ha
      refine ⟨?_, ?_⟩
      · have := hlo a ha; have := hpow1 j; omega
      · have := hhi a ha; omega
  have hsum1 : ∑ n ∈ A, (1 : ℝ) / n ≤ (A.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
    calc ∑ n ∈ A, (1 : ℝ) / n ≤ ∑ n ∈ A, (1 : ℝ) / ((2 : ℝ) ^ j) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hle' : ((2 : ℝ) ^ j) ≤ (n : ℝ) := by
            have h := hlo n hn
            have h' : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
            simpa [Nat.cast_pow] using h'
          exact one_div_le_one_div_of_le h2j hle'
      _ = (A.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, one_div]
  have hlog : Real.log ((2 : ℝ) ^ (j + 1)) = ((j : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have hrpow : (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c)
      = ((j : ℝ) + 1) ^ (1 + c) * (Real.log 2) ^ (1 + c) := by
    rw [hlog, Real.mul_rpow (le_of_lt hjpos) (le_of_lt hlog2)]
  have hcast : (((j + 1 : ℕ)) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  calc ∑ n ∈ A, (1 : ℝ) / n
      ≤ (A.card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := hsum1
    _ ≤ (C * ((2 : ℝ) ^ (j + 1)) / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c)) * ((2 : ℝ) ^ j)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * C / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c) := by
        have hp : ((2 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j)⁻¹ = 2 := by
          rw [pow_succ]; field_simp
        calc (C * ((2 : ℝ) ^ (j + 1)) / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c)) * ((2 : ℝ) ^ j)⁻¹
            = C * (((2 : ℝ) ^ (j + 1)) * ((2 : ℝ) ^ j)⁻¹) / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c) := by
              ring
          _ = 2 * C / (Real.log ((2 : ℝ) ^ (j + 1))) ^ (1 + c) := by rw [hp]; ring
    _ = (2 * C / (Real.log 2) ^ (1 + c)) * (((j + 1 : ℕ) : ℝ) ^ (1 + c))⁻¹ := by
        rw [hrpow, hcast]
        have hAn : ((j : ℝ) + 1) ^ (1 + c) ≠ 0 := ne_of_gt hjpow
        have hBn : (Real.log 2) ^ (1 + c) ≠ 0 := ne_of_gt hpow
        field_simp

lemma bound_three (h2 : H2) :
    ∃ c : ℝ, ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) → APFree 3 S →
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → ∑ n ∈ F, (1 : ℝ) / n ≤ c := by
  obtain ⟨C, c, hC, hc, hBS⟩ := h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpc : (1 : ℝ) < 1 + c := by linarith
  have hpowlt : ∀ nn : ℕ, nn < 2 ^ nn := fun nn => Nat.lt_two_pow_self
  set f : ℕ → ℝ := fun j => (((j + 1 : ℕ) : ℝ) ^ (1 + c))⁻¹ with hf
  have hfnonneg : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; positivity
  have hsumm : Summable f := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hpc)
    simpa only [hf] using h
  refine ⟨2 * C / (Real.log 2) ^ (1 + c) * ∑' j : ℕ, f j, ?_⟩
  intro S hpos hfree F hF
  classical
  have hFpos : ∀ n ∈ F, 0 < n := fun n hn => hpos n (hF hn)
  have hFfree : APFree 3 (F : Set ℕ) := apfree_mono hfree hF
  set J : ℕ := F.sup id + 1 with hJ
  set blk : ℕ → Finset ℕ := fun j => F.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)) with hblk
  have hdisj : Set.PairwiseDisjoint ((Finset.range J : Finset ℕ) : Set ℕ) blk := by
    intro a _ b _ hab
    change Disjoint (blk a) (blk b)
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [hblk, Finset.mem_filter] at hna hnb
    rcases lt_or_gt_of_ne hab with h | h
    · have h1 : (2 : ℕ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right' (a := (2 : ℕ)) (by norm_num) (by omega)
      omega
    · have h1 : (2 : ℕ) ^ (b + 1) ≤ 2 ^ a := pow_le_pow_right' (a := (2 : ℕ)) (by norm_num) (by omega)
      omega
  have hcover : (Finset.range J).biUnion blk = F := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro n hn
      obtain ⟨j, _, hnj⟩ := Finset.mem_biUnion.mp hn
      exact (Finset.mem_filter.mp hnj).1
    · intro n hn
      rw [Finset.mem_biUnion]
      have h1 : 0 < n := hFpos n hn
      have h2 : n ≤ F.sup id := Finset.le_sup (f := id) hn
      have h3 : n < 2 ^ J := lt_of_lt_of_le (by omega : n < J) (Nat.le_of_lt (hpowlt J))
      obtain ⟨j, hjJ, hj1, hj2⟩ := dyadic_exists n J (by omega) h3
      refine ⟨j, Finset.mem_range.mpr hjJ, ?_⟩
      simp only [hblk, Finset.mem_filter]
      exact ⟨hn, hj1, hj2⟩
  have hkey : ∀ j : ℕ, ∑ n ∈ blk j, (1 : ℝ) / n ≤ 2 * C / (Real.log 2) ^ (1 + c) * f j := by
    intro j
    have hpos' : ∀ n ∈ blk j, 0 < n := by
      intro n hn
      simp only [hblk, Finset.mem_filter] at hn
      exact hFpos n hn.1
    have hfree' : APFree 3 (blk j : Set ℕ) := by
      rintro ⟨a, d, hd, hAP⟩
      refine hFfree ⟨a, d, hd, fun i hi => ?_⟩
      have h := hAP i hi
      rw [Finset.mem_coe] at h
      simp only [hblk, Finset.mem_filter] at h
      exact h.1
    have hlo' : ∀ n ∈ blk j, 2 ^ j ≤ n := by
      intro n hn
      simp only [hblk, Finset.mem_filter] at hn
      exact hn.2.1
    have hhi' : ∀ n ∈ blk j, n < 2 ^ (j + 1) := by
      intro n hn
      simp only [hblk, Finset.mem_filter] at hn
      exact hn.2.2
    have h := block_bound hC hc hlog2 hBS j (blk j) hpos' hfree' hlo' hhi'
    simpa only [hf] using h
  calc ∑ n ∈ F, (1 : ℝ) / n
      = ∑ j ∈ Finset.range J, ∑ n ∈ blk j, (1 : ℝ) / n := by
        rw [← hcover, Finset.sum_biUnion hdisj]
    _ ≤ ∑ j ∈ Finset.range J, 2 * C / (Real.log 2) ^ (1 + c) * f j :=
        Finset.sum_le_sum fun j _ => hkey j
    _ = (2 * C / (Real.log 2) ^ (1 + c)) * ∑ j ∈ Finset.range J, f j := by
        rw [Finset.mul_sum]
    _ ≤ (2 * C / (Real.log 2) ^ (1 + c)) * ∑' j : ℕ, f j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hsumm.sum_le_tsum (Finset.range J) (fun i _ => hfnonneg i)

/-! ### The `k ≥ 4` case from `H1` -/

lemma apfree_of_blocks {k : ℕ} (G : ℕ → Finset ℕ)
    (hblock : ∀ i, (∀ n ∈ G i, 0 < n) ∧ APFree k (G i : Set ℕ))
    (hsep : ∀ i j, i < j → ∀ a ∈ G i, ∀ b ∈ G j, 2 * a < b) :
    APFree (k + 1) {n : ℕ | ∃ i, n ∈ G i} := by
  classical
  rintro ⟨a, d, hd, hAP⟩
  let blk : ℕ → ℕ := fun n => if h : ∃ i, n ∈ G i then h.choose else 0
  have blk_eq : ∀ i n, n ∈ G i → blk n = i := by
    intro i n hn
    have hex : ∃ j, n ∈ G j := ⟨i, hn⟩
    have hspec : n ∈ G hex.choose := hex.choose_spec
    have h1 : blk n = hex.choose := by
      show (if h : ∃ j, n ∈ G j then h.choose else 0) = hex.choose
      rw [dif_pos hex]
    rw [h1]
    rcases lt_trichotomy hex.choose i with hlt | heq | hgt
    · exfalso
      have h2 : 2 * n < n := hsep _ _ hlt n hspec n hn
      have := (hblock i).1 n hn
      omega
    · exact heq
    · exfalso
      have h2 : 2 * n < n := hsep _ _ hgt n hn n hspec
      have := (hblock i).1 n hn
      omega
  let b : ℕ → ℕ := fun i => blk (a + i * d)
  have hbG : ∀ i, i < k + 1 → a + i * d ∈ G (b i) := by
    intro i hi
    have hex : ∃ j, a + i * d ∈ G j := hAP i hi
    have h1 : b i = hex.choose := by
      show (if h : ∃ j, a + i * d ∈ G j then h.choose else 0) = hex.choose
      rw [dif_pos hex]
    rw [h1]
    exact hex.choose_spec
  have mono : ∀ i < k, b i ≤ b (i + 1) := by
    intro i hi
    by_contra hlt'
    have hlt : b (i + 1) < b i := by omega
    have h1 : 2 * (a + (i + 1) * d) < a + i * d :=
      hsep _ _ hlt (a + (i + 1) * d) (hbG (i + 1) (by omega)) (a + i * d) (hbG i (by omega))
    have h2 : a + (i + 1) * d = a + i * d + d := by ring
    omega
  have step0 : ∀ j < k, b j < b (j + 1) → j = 0 := by
    intro j hj hlt
    have h1 : 2 * (a + j * d) < a + (j + 1) * d :=
      hsep _ _ hlt (a + j * d) (hbG j (by omega)) (a + (j + 1) * d) (hbG (j + 1) (by omega))
    have h2 : a + (j + 1) * d = (a + j * d) + d := by ring
    by_contra hne
    have hj1 : 1 ≤ j := by omega
    have hprev : a + (j - 1) * d + d = a + j * d := by
      have hmul : (j - 1) * d + d = j * d := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      omega
    omega
  by_cases hA : ∀ j < k, b j = b (j + 1)
  · have hall : ∀ i, i ≤ k → b i = b 0 := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hik
        rw [← hA i (by omega)]
        exact ih (by omega)
    refine (hblock (b 0)).2 ⟨a, d, hd, fun i hi => ?_⟩
    have h1 : a + i * d ∈ G (b i) := hbG i (by omega)
    have h2 : b i = b 0 := hall i (by omega)
    rwa [h2] at h1
  · push_neg at hA
    obtain ⟨j0, hj0k, hj0ne⟩ := hA
    have hlt : b j0 < b (j0 + 1) := lt_of_le_of_ne (mono j0 hj0k) hj0ne
    have hz : j0 = 0 := step0 j0 hj0k hlt
    subst hz
    have heq : ∀ j, 1 ≤ j → j < k → b j = b (j + 1) := by
      intro j hj1 hjk
      rcases lt_or_eq_of_le (mono j hjk) with h' | h'
      · exact absurd (step0 j hjk h') (by omega)
      · exact h'
    have hs : ∀ j, 1 ≤ j → j ≤ k → b j = b 1 := by
      intro j hj1
      induction j, hj1 using Nat.le_induction with
      | base => intro _; rfl
      | succ j hj ih =>
        intro hjk
        rw [← heq j hj (by omega)]
        exact ih (by omega)
    refine (hblock (b 1)).2 ⟨a + d, d, hd, fun i hi => ?_⟩
    have h1 : a + (i + 1) * d ∈ G (b (i + 1)) := hbG (i + 1) (by omega)
    have h2 : b (i + 1) = b 1 := hs (i + 1) (by omega) (by omega)
    rw [h2] at h1
    have h3 : a + d + i * d = a + (i + 1) * d := by ring
    rw [h3]
    exact h1

lemma bound_of_erdos {k : ℕ} (hk : 4 ≤ k) (h1 : H1) :
    ∃ c : ℝ, ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) → APFree k S →
      ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → ∑ n ∈ F, (1 : ℝ) / n ≤ c := by
  classical
  suffices hs : ∃ c : ℝ, ∀ F : Finset ℕ, (∀ n ∈ F, 0 < n) → APFree k (F : Set ℕ) →
      ∑ n ∈ F, (1 : ℝ) / n ≤ c by
    obtain ⟨c, hc⟩ := hs
    exact ⟨c, fun S hpos hfree F hF =>
      hc F (fun n hn => hpos n (hF hn)) (apfree_mono hfree hF)⟩
  by_contra hcon
  have hbad : ∀ B : ℝ, ∃ F : Finset ℕ, (∀ n ∈ F, 0 < n) ∧ APFree k (F : Set ℕ) ∧
      B < ∑ n ∈ F, (1 : ℝ) / n := by
    intro B
    by_contra hno
    push_neg at hno
    exact hcon ⟨B, hno⟩
  have hstep : ∀ P : Finset ℕ, ∃ G : Finset ℕ, (∀ n ∈ G, 0 < n) ∧ APFree k (G : Set ℕ) ∧
      1 ≤ ∑ n ∈ G, (1 : ℝ) / n ∧ (∀ a ∈ P, ∀ b ∈ G, 2 * a < b) := by
    intro P
    obtain ⟨F0, hF0pos, hF0free, hF0sum⟩ :=
      hbad (1 + ∑ kk ∈ Finset.Icc 1 (2 * P.sup id), (1 : ℝ) / kk)
    refine ⟨F0.filter (fun n => 2 * P.sup id < n), fun n hn => hF0pos n (Finset.mem_filter.mp hn).1,
      apfree_mono hF0free (fun n hn => (Finset.mem_filter.mp hn).1), ?_, ?_⟩
    · have hsplit := Finset.sum_filter_add_sum_filter_not F0 (fun n => 2 * P.sup id < n)
          (fun n => (1 : ℝ) / n)
      have hle : ∑ n ∈ F0.filter (fun n => ¬ (2 * P.sup id < n)), (1 : ℝ) / n
          ≤ ∑ kk ∈ Finset.Icc 1 (2 * P.sup id), (1 : ℝ) / kk := by
        refine harmonic_le (fun n hn => hF0pos n (Finset.mem_filter.mp hn).1) (fun n hn => ?_)
        have := (Finset.mem_filter.mp hn).2
        omega
      linarith
    · intro a ha b hb
      have hb' := (Finset.mem_filter.mp hb).2
      have ha' : a ≤ P.sup id := Finset.le_sup (f := id) ha
      omega
  let nxt : Finset ℕ → Finset ℕ := fun P => Classical.choose (hstep P)
  have nxt_spec : ∀ P, (∀ n ∈ nxt P, 0 < n) ∧ APFree k (nxt P : Set ℕ) ∧
      1 ≤ ∑ n ∈ nxt P, (1 : ℝ) / n ∧ (∀ a ∈ P, ∀ b ∈ nxt P, 2 * a < b) :=
    fun P => Classical.choose_spec (hstep P)
  let U : ℕ → Finset ℕ := fun i => Nat.rec ∅ (fun _ acc => acc ∪ nxt acc) i
  let G : ℕ → Finset ℕ := fun i => nxt (U i)
  have hU0 : U 0 = ∅ := rfl
  have hUsucc : ∀ i, U (i + 1) = U i ∪ G i := fun i => rfl
  have hGsub : ∀ j i, i < j → G i ⊆ U j := by
    intro j
    induction j with
    | zero => intro i h; omega
    | succ j ih =>
      intro i hij
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with h | heq
      · exact subset_trans (ih i h) (by rw [hUsucc]; exact Finset.subset_union_left)
      · subst heq
        rw [hUsucc]
        exact Finset.subset_union_right
  have hUmem : ∀ j n, n ∈ U j → ∃ i < j, n ∈ G i := by
    intro j
    induction j with
    | zero =>
      intro n hn
      rw [hU0] at hn
      simp at hn
    | succ j ih =>
      intro n hn
      rw [hUsucc] at hn
      rcases Finset.mem_union.mp hn with h | h
      · obtain ⟨i, hi, hni⟩ := ih n h
        exact ⟨i, by omega, hni⟩
      · exact ⟨j, Nat.lt_succ_self j, h⟩
  have hGblock : ∀ i, (∀ n ∈ G i, 0 < n) ∧ APFree k (G i : Set ℕ) :=
    fun i => ⟨(nxt_spec (U i)).1, (nxt_spec (U i)).2.1⟩
  have hGsum : ∀ i, 1 ≤ ∑ n ∈ G i, (1 : ℝ) / n := fun i => (nxt_spec (U i)).2.2.1
  have hGsep : ∀ i j, i < j → ∀ a ∈ G i, ∀ b ∈ G j, 2 * a < b := by
    intro i j hij a ha b hb
    exact (nxt_spec (U j)).2.2.2 a (hGsub j i hij ha) b hb
  have hUsum : ∀ j : ℕ, ∑ n ∈ U j, (1 : ℝ) / n
      = ∑ i ∈ Finset.range j, ∑ n ∈ G i, (1 : ℝ) / n := by
    intro j
    induction j with
    | zero => rw [hU0]; simp
    | succ j ih =>
      have hdisjU : Disjoint (U j) (G j) := by
        rw [Finset.disjoint_left]
        intro n hnU hnG
        obtain ⟨i, hi, hni⟩ := hUmem j n hnU
        have h2 := hGsep i j hi n hni n hnG
        have h3 := (hGblock i).1 n hni
        omega
      rw [hUsucc, Finset.sum_union hdisjU, ih, Finset.sum_range_succ]
  let S' : Set ℕ := {n : ℕ | ∃ i, n ∈ G i}
  have hS'pos : ∀ n ∈ S', 0 < n := by
    intro n hn
    obtain ⟨i, hi⟩ := hn
    exact (hGblock i).1 n hi
  have hS'free : APFree (k + 1) S' := apfree_of_blocks G hGblock hGsep
  have hS'sum : ∀ B : ℝ, ∃ F : Finset ℕ, (F : Set ℕ) ⊆ S' ∧ B < ∑ n ∈ F, (1 : ℝ) / n := by
    intro B
    obtain ⟨J, hJ⟩ := exists_nat_gt B
    refine ⟨U J, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, _, hni⟩ := hUmem J n hn
      exact ⟨i, hni⟩
    · have hle : (J : ℝ) ≤ ∑ n ∈ U J, (1 : ℝ) / n := by
        rw [hUsum J]
        calc (J : ℝ) = ∑ i ∈ Finset.range J, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ Finset.range J, ∑ n ∈ G i, (1 : ℝ) / n :=
              Finset.sum_le_sum fun i _ => hGsum i
      exact lt_of_lt_of_le hJ hle
  obtain ⟨a, d, hd, hAP⟩ := h1 (k + 1) (by omega) S' hS'pos hS'sum
  exact hS'free ⟨a, d, hd, hAP⟩

/-! ### The two trivial cases -/

lemma bound_one : ∃ c : ℝ, ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) → APFree 1 S →
    ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → ∑ n ∈ F, (1 : ℝ) / n ≤ c := by
  refine ⟨0, fun S _ hfree F hF => ?_⟩
  have hnot : ∀ n, n ∉ S := by
    intro n hn
    exact hfree ⟨n, 1, Nat.one_pos, fun i hi => by
      have h0 : i = 0 := by omega
      subst h0
      simpa using hn⟩
  have hF0 : F = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    exact hnot n (hF hn)
  simp [hF0]

lemma bound_two : ∃ c : ℝ, ∀ S : Set ℕ, (∀ n ∈ S, 0 < n) → APFree 2 S →
    ∀ F : Finset ℕ, (F : Set ℕ) ⊆ S → ∑ n ∈ F, (1 : ℝ) / n ≤ c := by
  refine ⟨1, fun S hpos hfree F hF => ?_⟩
  have hsub : ∀ a ∈ S, ∀ b ∈ S, a = b := by
    intro a ha b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hfree ⟨a, b - a, by omega, fun i hi => by
        have h2 : i = 0 ∨ i = 1 := by omega
        rcases h2 with h0 | h1
        · subst h0; simpa using ha
        · subst h1
          have h3 : a + 1 * (b - a) = b := by omega
          rw [h3]; exact hb⟩
    · exact hfree ⟨b, a - b, by omega, fun i hi => by
        have h2 : i = 0 ∨ i = 1 := by omega
        rcases h2 with h0 | h1
        · subst h0; simpa using hb
        · subst h1
          have h3 : b + 1 * (a - b) = a := by omega
          rw [h3]; exact ha⟩
  have hcard : F.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => hsub a (hF ha) b (hF hb))
  calc ∑ n ∈ F, (1 : ℝ) / n ≤ ∑ n ∈ F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hp : 0 < n := hpos n (hF hn)
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp
        rw [div_le_one (by exact_mod_cast hp)]
        exact h1
    _ = (F.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

/-! ### Main -/

theorem main : H1 → H2 → type_of% @OMA.S_mo_297655.main := by
  intro h1 h2 k hk
  rcases k with _ | _ | _ | _ | k
  · omega
  · exact bound_one
  · exact bound_two
  · exact bound_three h2
  · exact bound_of_erdos (by omega) h1

end OMA.R_mo_297655_R1
