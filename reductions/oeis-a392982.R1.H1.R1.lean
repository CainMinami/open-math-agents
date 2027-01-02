import OMAReductions.R_oeis_a392982_R1
import Mathlib

-- Reduction oeis-a392982.R1.H1.R1 of step oeis-a392982.R1.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A392982
-- Long chains: https://arxiv.org/abs/1511.04468

/-!
# Terminal prime counts after a chain of increases

For a start t with d increases, put i = t+d using zero-based primes.
The chain extends iff the interval (pᵢ, pᵢ + floor(pᵢ/(i+1))] is empty
of primes. Look at its occupancy Z capped at three.

The first moment and the number of unordered pairs give different
sieve bounds. H2 and H3 together force at least half of the
starts to have a nonempty interval along arbitrarily late prefixes.
Under a unit Poisson model the two averages would be 3 - 11/(2e)
and 3 - 7/e, respectively. Their ratio (pairs to points) is about
0.435. Comparing pairs with points allows both counts to fluctuate
together. This only motivates the cutoffs. Neither
a Poisson law nor independence is used in the proof.

H1 supplies many overlapping starts without a density hypothesis.
It is a weak consequence of Ford, Maynard and Tao, Chains of large
gaps between primes. The conversion to ratios is proved here from
Chebyshev's estimate. H2 and H3 remain open conditional statistics.
-/

namespace OMA.R_oeis_a392982_R1_H1_R1

open Finset Filter

/-- One chain of each fixed length, at a fixed multiple of the log. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  ∀ L : ℕ, 1 ≤ L → ∃ s : ℕ, ∀ j ∈ range L,
    6 * Real.log (p (s+j)) < ((p (s+j+1) - p (s+j) : ℕ) : ℝ)

/-- First moment of the truncated prime count. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let A := fun d n => (range n).filter fun t =>
    ∀ j ∈ range d, p (t+j) < (t+j+1) * (p (t+j+1) - p (t+j))
  let Z := fun i => min 3 (((Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime).card)
  ∀ d : ℕ, 14 ≤ d → ∀ᶠ n : ℕ in atTop,
    9 * (A d n).card ≤ 10 * ∑ t ∈ A d n, Z (t+d)

/-- The pair estimate is needed only on an unbounded sequence of prefixes. -/
def H3 : Prop :=
  let p := Nat.nth Nat.Prime
  let A := fun d n => (range n).filter fun t =>
    ∀ j ∈ range d, p (t+j) < (t+j+1) * (p (t+j+1) - p (t+j))
  let Z := fun i => min 3 (((Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime).card)
  ∀ d : ℕ, 14 ≤ d → ∃ᶠ n : ℕ in atTop,
    9 * (∑ t ∈ A d n, (Z (t+d)).choose 2) ≤ 4 * ∑ t ∈ A d n, Z (t+d)

private theorem countAtPrime (i : ℕ) : (Nat.nth Nat.Prime i).primeCounting = i+1 := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime i)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq i)

theorem ratioBound (i : ℕ) :
    let P := Nat.nth Nat.Prime i
    (P : ℝ) ≤ (i+1 : ℝ) * (6 * Real.log P) := by
  let P := Nat.nth Nat.Prime i
  have hp : (2:ℝ) ≤ P := by exact_mod_cast (Nat.prime_nth_prime i).two_le
  have hl : 0 < Real.log P := Real.log_pos (by linarith)
  have he := (div_le_iff₀ hl).mp (Chebyshev.pi_ge P)
  have hc : P.primeCounting = i+1 := countAtPrime i
  rw [hc,Nat.cast_add,Nat.cast_one] at he
  have hlog : Real.log ((P:ℝ)+1) ≤ 2 * Real.log P := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (P:ℝ)+1)
      (show (P:ℝ)+1 ≤ (P:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  change (P:ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg P),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hl.le]

private theorem largeGap (i : ℕ)
    (h : 6 * Real.log (Nat.nth Nat.Prime i) <
      ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i : ℕ) : ℝ)) :
    Nat.nth Nat.Prime i < (i+1)*(Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) := by
  have g := (ratioBound i).trans_lt (mul_lt_mul_of_pos_left h
    (by positivity : (0:ℝ) < i+1))
  exact_mod_cast g

theorem emptyTest (i : ℕ) :
    let p := Nat.nth Nat.Prime
    p i < (i+1)*(p (i+1)-p i) ↔
      min 3 (((Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime).card) = 0 := by
  let p := Nat.nth Nat.Prime
  dsimp only
  rw [Nat.mul_comm (i+1), ← Nat.div_lt_iff_lt_mul (Nat.succ_pos i)]
  have h : p i < p (i+1) := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)
  let W := (Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime
  change p i / (i+1) < p (i+1)-p i ↔ min 3 W.card = 0
  constructor
  · intro hg
    have hw : W = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      obtain ⟨hr',hp⟩ := mem_filter.mp hr
      obtain ⟨hr₁,hr₂⟩ := mem_Ioc.mp hr'
      have hlt : r < p (i+1) := by omega
      exact (Nat.not_le_of_lt hr₁) (Nat.le_nth_of_lt_nth_succ hlt hp)
    simp [hw]
  · intro hw
    by_contra! hg
    have hm : p (i+1) ∈ W := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨h,by omega⟩,Nat.prime_nth_prime _⟩
    have : 0 < W.card := card_pos.mpr ⟨_,hm⟩
    omega

/-- A long chain alone forces arbitrarily large counts of starts, since
overlapping chains are retained. -/
theorem supply (long : H1) (k M : ℕ) (hk : 1 ≤ k) :
    let p := Nat.nth Nat.Prime
    ∀ᶠ n : ℕ in atTop, M ≤ ((range n).filter fun t =>
      ∀ j ∈ range k, p (t+j) < (t+j+1)*(p (t+j+1)-p (t+j))).card := by
  obtain ⟨s,hs⟩ := long (M+k) (by omega)
  filter_upwards [eventually_ge_atTop (s+M)] with n hn
  have hc : (Ico s (s+M)).card = M := by rw [Nat.card_Ico]; omega
  refine hc.ge.trans (card_le_card ?_)
  intro t ht
  obtain ⟨hst,htm⟩ := mem_Ico.mp ht
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
  intro j hj
  have hj' := mem_range.mp hj
  have he := hs (t+j-s) (mem_range.mpr (by omega))
  rw [show s+(t+j-s) = t+j by omega] at he
  exact largeGap _ he

/-- Second Bonferroni bound for any occupancy statistic. It remains
valid with no cap. Capping is useful for the size of the pair sum. -/
theorem missingBound {α : Type} (S : Finset α) (Z : α → ℕ) :
    (∑ t ∈ S, Z t) + (S.filter fun t => Z t = 0).card ≤
      S.card + ∑ t ∈ S, (Z t).choose 2 := by
  have h (z : ℕ) : z + (if z = 0 then 1 else 0) ≤ 1 + z.choose 2 := by
    rw [Nat.choose_two_right]
    rcases z with _ | _ | w
    · decide
    · decide
    · simp only [Nat.succ_ne_zero,if_false,add_zero,Nat.succ_sub_one]
      have h' : 2*(w+1) ≤ (w+1+1)*(w+1) := Nat.mul_le_mul_right _ (by omega)
      omega
  have g := sum_le_sum (s := S) (fun t _ => h (Z t))
  simpa only [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,nsmul_eq_mul,mul_one] using g

theorem extensionBound {α : Type} (S : Finset α) (Z : α → ℕ)
    (h₁ : 9 * S.card ≤ 10 * ∑ t ∈ S, Z t)
    (h₂ : 9 * (∑ t ∈ S, (Z t).choose 2) ≤ 4 * ∑ t ∈ S, Z t) :
    2 * (S.filter fun t => Z t = 0).card ≤ S.card := by
  have h := missingBound S Z
  omega

private theorem extend (d n : ℕ) :
    let p := Nat.nth Nat.Prime
    let A := fun l => (range n).filter fun t =>
      ∀ j ∈ range l, p (t+j) < (t+j+1)*(p (t+j+1)-p (t+j))
    let Z := fun i => min 3 (((Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime).card)
    A (d+1) = (A d).filter (fun t => Z (t+d) = 0) := by
  dsimp only
  ext t
  simp only [mem_filter]
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨⟨ht,fun j hj => h j (mem_range.mpr (by have := mem_range.mp hj; omega))⟩,?_⟩
    exact (emptyTest (t+d)).mp (h d (mem_range.mpr (by omega)))
  · rintro ⟨⟨ht,h⟩,he⟩
    refine ⟨ht,?_⟩
    intro j hj
    have h' := mem_range.mp hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h') with hj'|rfl
    · exact h j (mem_range.mpr hj')
    · exact (emptyTest (t+j)).mpr he

/-- The same argument works for arbitrarily late prefixes, with any
required lower bound on the number of extensions. -/
theorem late (h₁ : H1) (h₂ : H2) (h₃ : H3) (d M N : ℕ) (hd : 14 ≤ d) :
    let p := Nat.nth Nat.Prime
    let T := fun l n => ((range n).filter fun t =>
      ∀ j ∈ range l, p (t+j) < (t+j+1)*(p (t+j+1)-p (t+j))).card
    ∃ n : ℕ, N ≤ n ∧ M ≤ T (d+1) n ∧ 2*T (d+1) n ≤ T d n := by
  obtain ⟨n,hn⟩ := ((h₃ d hd).and_eventually
    ((eventually_ge_atTop N).and ((h₂ d hd).and (supply h₁ (d+1) M (by omega))))).exists
  obtain ⟨hp,hn,hf,hm⟩ := hn
  refine ⟨n,hn,hm,?_⟩
  have ex := extend d n
  dsimp only at ex hf hp ⊢
  rw [ex]
  exact extensionBound _ (fun t =>
    let p := Nat.nth Nat.Prime
    let i := t+d
    min 3 (((Ioc (p i) (p i + p i / (i+1))).filter Nat.Prime).card)) hf hp

theorem main : H1 → H2 → H3 → OMA.R_oeis_a392982_R1.H1 := by
  intro h₁ h₂ h₃ k hk
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨n,_,hm,he⟩ := late h₁ h₂ h₃ d (4*(d+1)) 0 (by omega)
  refine ⟨n,hm,?_⟩
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hm he ⊢
  omega

end OMA.R_oeis_a392982_R1_H1_R1
