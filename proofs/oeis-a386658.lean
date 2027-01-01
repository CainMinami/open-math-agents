import OMAStatements.S_oeis_a386658

/- Work in ZMod 6. The horizontal and vertical shifts commute, and
Pascal's identity combines them into the required binomial sum.
Rows 0,1,2 and columns 0 through 7 determine every iterate. -/
open Finset OMA.S_oeis_a386658
namespace A386658

-- Source: https://oeis.org/A386658
abbrev R := ZMod 6
def W (i j : ℕ) : R :=
  if j = 0 then 5^(i^2) else 5^(i*(i+1)) * (5^i - j)^(j-1)
def T (f : ℕ → ℕ → R) (i j : ℕ) := f (i+1) j + f i (j+1)

lemma pascal (n i j : ℕ) : T^[n] W i j =
    ∑ k ∈ range (n+1), (n.choose k : R) * W (i+k) (j+(n-k)) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',T,ih,ih,sum_choose_succ_mul (fun k l => W (i+k) (j+l)),add_comm]
    simp only [Nat.add_right_comm i 1,add_assoc]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [show n+1-k=1+(n-k) by have := mem_range.mp hk; lia]

lemma inc (x : R) (n m : ℕ) (h : 0 < n) : x^(n + 2*m) = x^n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show n+2*(m+1)=n+2*m-1+3 by lia,pow_add,show ∀ y : R, y^3=y by decide,← pow_succ,Nat.sub_add_cancel (by lia),ih]

lemma tile (n : ℕ) : ∀ i j : ℕ,
    (0 < i → T^[n] W (i+2) j = T^[n] W i j) ∧
    (2 ≤ j → T^[n] W i (j+6) = T^[n] W i j) := by
  induction n with
  | zero =>
    intro i j
    simp only [Function.iterate_zero_apply, W]
    constructor
    · intro h
      rw [show (i+2)^2 = i^2+2*(2*i+2) by ring, inc _ _ _ (by positivity),
        show (i+2)*(i+2+1)=i*(i+1)+2*(2*i+3) by ring, inc _ _ _ (by positivity),
        inc _ i 1 h]
    · intro h
      rw [if_neg (by lia), if_neg (by lia), Nat.cast_add, show ((6:ℕ):R)=0 by decide,
        add_zero, show j+6-1=j-1+2*3 by lia, inc _ _ _ (by lia)]
  | succ n ih =>
    intro i j
    simp only [Function.iterate_succ_apply',T]
    have a := ih (i+1) j
    have b := ih i (j+1)
    grind

lemma cycle : T^[12] W = T^[6] W := by
  funext i j
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < 3
    · clear ih
      induction j using Nat.strong_induction_on with
      | _ j hj =>
        by_cases u : j < 8
        · interval_cases i <;> interval_cases j <;> decide +kernel
        rw [show j=j-6+6 by lia, (tile _ _ _).2 (by lia),
            (tile _ _ _).2 (by lia), hj _ (by lia)]
    · rw [show i=i-2+2 by lia, (tile _ _ _).1 (by lia),
        (tile _ _ _).1 (by lia), ih _ (by lia)]

end A386658
open A386658 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386658.main := by
  intro n hn
  apply (ZMod.intCast_eq_intCast_iff ..).mp
  have eq : (a n : ZMod 6) = T^[n] W 0 0 := by
    rw [pascal, sum_range_succ, a, add_comm]
    push_cast
    simp [W]
    apply sum_congr rfl
    intro k hk
    simp [Nat.sub_ne_zero_of_lt (mem_range.mp hk),mul_assoc]
  rw [eq]
  clear eq
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · interval_cases n <;> decide +kernel
    obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp (le_of_not_gt h)
    rw [Function.iterate_add_apply, cycle, ← Function.iterate_add_apply,
      ih (m+6) (by lia) (by lia)]
    simp [targetMod6, show (m+12)%6 = (m+6)%6 by lia]
