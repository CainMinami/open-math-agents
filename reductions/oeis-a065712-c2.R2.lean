import OMAStatements.S_oeis_a065712_c2

/-!
# A065712 via a weighted decimal sieve

Give a number of weight w two possible weights on adding a digit.
A one halves its weight, and any other digit leaves its weight alone.
Among the 25 two-digit extensions of an admissible suffix that are
divisible by the next power of four, at least two have tens digit one.
Thus H2 should cost at most a factor of 24 per pair of digits.

The idea of sieving powers of two by growing decimal suffixes comes from
@kumagi in https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a328375.R2.lean.
Here the weights retain information on *all* counts, including zero.
H1 and H2 give a sublinear suffix moment. H4 is the missing joint
estimate for the high and low digits. It is a sufficient condition,
with no assertion that it is equivalent to the original problem.
-/
-- Credit: @thatoneguy006
namespace OMA.R_oeis_a065712_c2_R2
open Finset OMA.S_oeis_a065712_c2

/-- Spacing of the powers of two modulo a growing power of ten. -/
def H1 : Prop := ∀ A : ℕ, 4 ≤ A →
  let m := Nat.log 25 A + 2
  let low := fun n : ℕ => 2^n % 10^(2*m)
  Set.InjOn low ↑(Ico A (2*A)) ∧
    ∀ n ∈ Ico A (2*A), 4^m ∣ low n

/-- Weighted count over all admissible suffixes, including the zero suffix. -/
def H2 : Prop := ∀ m : ℕ,
  let w := fun v : ℕ => (1/2 : ℝ)^((Nat.digits 10 v).count 1)
  ∑ v ∈ (range (10^(2*m))).filter (fun v => 4^m ∣ v), w v ≤ (24 : ℝ)^m

/-- Padding a low block with zeros cannot change its ones count. -/
def H3 : Prop := ∀ v d : ℕ,
  (Nat.digits 10 v).count 1 =
    (Nat.digits 10 (v % 10^d)).count 1 + (Nat.digits 10 (v / 10^d)).count 1

/-- Open joint estimate. In the measure weighted by the low digits,
the high digits should give at least a further factor 25^m of decay. -/
def H4 : Prop := ∃ N : ℕ, ∀ A ≥ N,
  let m := Nat.log 25 A + 2
  let w := fun v : ℕ => (1/2 : ℝ)^((Nat.digits 10 v).count 1)
  (25 : ℝ)^m *
      (∑ n ∈ Ico A (2*A), w (2^n % 10^(2*m)) * w (2^n / 10^(2*m))) ≤
    ∑ n ∈ Ico A (2*A), w (2^n % 10^(2*m))

lemma suffix_bound (h1 : H1) (h2 : H2) (A : ℕ) (hA : 4 ≤ A) :
    let m := Nat.log 25 A + 2
    let w := fun v : ℕ => (1/2 : ℝ)^((Nat.digits 10 v).count 1)
    ∑ n ∈ Ico A (2*A), w (2^n % 10^(2*m)) ≤ (24 : ℝ)^m := by
  intro m w
  let low := fun n : ℕ => 2^n % 10^(2*m)
  obtain ⟨hi, hd⟩ := h1 A hA
  have hs : (Ico A (2*A)).image low ⊆
      (range (10^(2*m))).filter (fun v => 4^m ∣ v) := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), hd n hn⟩
  calc
    _ = ∑ v ∈ (Ico A (2*A)).image low, w v := (sum_image hi).symm
    _ ≤ ∑ v ∈ (range (10^(2*m))).filter (fun v => 4^m ∣ v), w v :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold w; positivity)
    _ ≤ _ := h2 m

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a065712_c2.main := by
  intro h1 h2 h3 h4 x
  obtain ⟨N, hN⟩ := h4
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (24/25 : ℝ)) (by norm_num : (24/25 : ℝ) < 1)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < (1/2:ℝ)^x)))
  refine (Set.finite_Iio (max (max 4 N) (25^L))).subset ?_
  intro A h
  change a A = x at h
  apply Set.mem_Iio.mpr
  by_contra! ha
  have hA : 4 ≤ A := by omega
  let m := Nat.log 25 A + 2
  have hm : L ≤ m := by
    have hl := Nat.le_log_of_pow_le (by decide : 1 < 25) (show 25^L ≤ A by omega)
    unfold m
    omega
  let w := fun v : ℕ => (1/2 : ℝ)^((Nat.digits 10 v).count 1)
  let f := fun n : ℕ => w (2^n % 10^(2*m)) * w (2^n / 10^(2*m))
  have small : (∑ n ∈ Ico A (2*A), f n) ≤ (24/25 : ℝ)^m := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact le_trans (hN A (by omega)) (suffix_bound h1 h2 A hA)
  have big : (1/2 : ℝ)^x ≤ ∑ n ∈ Ico A (2*A), f n := by
    have he : f A = (1/2 : ℝ)^x := by
      unfold f w
      rw [← pow_add, ← h3, ← h, a]
    rw [← he]
    exact single_le_sum (f := f) (fun _ _ => by unfold f w; positivity)
      (mem_Ico.mpr ⟨le_rfl, by omega⟩)
  exact (hL m hm).not_ge (big.trans small)

end OMA.R_oeis_a065712_c2_R2
