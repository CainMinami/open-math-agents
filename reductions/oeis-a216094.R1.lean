import OMAStatements.S_oeis_a216094

open OMA.S_oeis_a216094 Filter Finset Asymptotics
open scoped Topology

namespace OMA.R_oeis_a216094_R1

/-- The two statistics together account for the available length, while
their difference measures the variation. The endpoint cost is negligible. -/
def H1 : Prop :=
  let g := fun i : ℕ => prime (i+2) - prime (i+1)
  (∀ n : ℕ,
    let m := ∑ i ∈ range n, min (g i) (g (i+1))
    let M := ∑ i ∈ range n, max (g i) (g (i+1))
    m + M + 5 = prime (n+1) + prime (n+2) ∧ a (n+1) + m = M + 2*(n+1)) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, 2*((n:ℝ)+1)+5 ≤ ε*prime (n+2)

/-- Finitely many threshold counts suffice for both first-moment lower
bounds, independently of the sample size and the length scale. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q ∈ Set.Ioo (0:ℝ) 1, ∃ K : ℕ,
    ∀ (n : ℕ) (P : ℝ) (f F : ℕ → ℕ), 0 < n → 0 < P →
      (∀ j ∈ range K,
        (q^2)^(j+1)*n ≤ (((range n).filter fun i =>
          (1-q)*P*(j+1) ≤ (n:ℝ)*f i).card : ℝ) ∧
        (2*q^(j+1)-(q^2)^(j+1))*n ≤ (((range n).filter fun i =>
          (1-q)*P*(j+1) ≤ (n:ℝ)*F i).card : ℝ)) →
      (1/2-ε)*P ≤ ((∑ i ∈ range n, f i : ℕ) : ℝ) ∧
      (3/2-ε)*P ≤ ((∑ i ∈ range n, F i : ℕ) : ℝ)

/-- Both adjacent gaps exceed a fixed fraction of the mean. -/
def H3 : Prop :=
  let g := fun i : ℕ => prime (i+2) - prime (i+1)
  ∀ q ∈ Set.Ioo (0:ℝ) 1, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
    (q^2)^(j+1) * n ≤ (((range n).filter fun i =>
      (1-q)*prime (n+2)*(j+1) ≤ (n:ℝ)*min (g i) (g (i+1))).card : ℝ)

/-- At least one of the two adjacent gaps exceeds a fixed fraction of the mean. -/
def H4 : Prop :=
  let g := fun i : ℕ => prime (i+2) - prime (i+1)
  ∀ q ∈ Set.Ioo (0:ℝ) 1, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
    (2*q^(j+1) - (q^2)^(j+1)) * n ≤ (((range n).filter fun i =>
      (1-q)*prime (n+2)*(j+1) ≤ (n:ℝ)*max (g i) (g (i+1))).card : ℝ)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a216094.main := by
  intro first areas both either
  obtain ⟨ids,sparse⟩ := first
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  let δ := min (ε/8) (1/8)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,K,lower⟩ := areas δ hd
  let g := fun i : ℕ => prime (i+2) - prime (i+1)
  let f := fun i : ℕ => min (g i) (g (i+1))
  let F := fun i : ℕ => max (g i) (g (i+1))
  let W := fun j : ℕ => (q^2)^(j+1)
  let V := fun j : ℕ => 2*q^(j+1) - (q^2)^(j+1)
  have together : ∀ᶠ n : ℕ in atTop, ∀ j ∈ range K,
      let h := (1-q)*prime (n+2)
      W j * n ≤ (((range n).filter fun i => h*(j+1) ≤ (n:ℝ)*f i).card : ℝ) ∧
      V j * n ≤ (((range n).filter fun i => h*(j+1) ≤ (n:ℝ)*F i).card : ℝ) :=
    (eventually_all_finset _).mpr fun j _ => (both q hq j).and (either q hq j)
  filter_upwards [together,sparse δ hd,eventually_gt_atTop 0] with n hn cost hn0
  let P := (prime (n+2) : ℝ)
  let p := (prime (n+1) : ℝ)
  let m := ((∑ i ∈ range n, f i : ℕ) : ℝ)
  let M := ((∑ i ∈ range n, F i : ℕ) : ℝ)
  have pp : 0 < p := by
    unfold p
    exact_mod_cast (Nat.prime_nth_prime (n+1-1)).pos
  have lt : p < P := by
    unfold p P
    exact_mod_cast (Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOfPred_prime
      (show n+1-1 < n+2-1 by omega))
  have PP := pp.trans lt
  have lm : (1/2-δ)*P ≤ m := (lower n P f F hn0 PP hn).1
  have lM : (3/2-δ)*P ≤ M := (lower n P f F hn0 PP hn).2
  have total : m+M+5=p+P := by
    dsimp only [m,M,p,P]
    exact_mod_cast (ids n).1
  have diff : (a (n+1) : ℝ)+m = M+2*((n:ℝ)+1) := by
    dsimp only [m,M]
    exact_mod_cast (ids n).2
  change 2*((n:ℝ)+1)+5 ≤ δ*P at cost
  have big : P < 2*p := by
    have b : δ*P ≤ 1/8*P := mul_le_mul_of_nonneg_right (min_le_right _ _) PP.le
    linarith
  have room : 3*(δ*P) < ε*p := by
    have b : δ*P ≤ ε/8*P := mul_le_mul_of_nonneg_right (min_le_left _ _) PP.le
    linarith [mul_lt_mul_of_pos_left big pos,mul_pos pos pp]
  change dist ((a (n+1) : ℝ)/p) 1 < ε
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ pp,div_lt_iff₀ pp]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n,mul_pos hd PP]

end OMA.R_oeis_a216094_R1

