import FormalConjectures.ErdosProblems.«1028»

/-!
# An explicit induced discrepancy lower bound

The project credits @Genbox with the original solution. Retain the incumbent's
four-union signed cut and constant-sign witness. Compute both moments of
each column directly, keeping the -2k correction to the fourth moment.
A tangent inequality with root √(3k) then permits a split after floor(n/3)
and gives n√n ≤ 18H(n) for every n ≥ 3.
-/
-- Source: https://www.erdosproblems.com/1028
-- Source: https://users.renyi.hu/~p_erdos/1971-05.pdf
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b30a2461d03f943f0c574537237cf39e61aa3a4e/proofs/Erdos1028.erdos_1028.variants.erdos_spencer.lean (via LTS Wiki)

open Filter Finset
open scoped BigOperators Asymptotics
namespace OMA.Signs

def score {k : ℕ} (f : Fin k → ℝ) (s : Fin k → Bool) : ℝ := ∑ i, if s i then f i else -f i

lemma moments {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∑ s, score f s ^ 2) = 2^k * (k:ℝ) ∧
    (∑ s, score f s ^ 4) = 2^k * (3*(k:ℝ)^2 - 2*k) := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    let g := f ∘ Fin.succ
    obtain ⟨h₂,h₄⟩ := ih g fun i => hf _
    have split (F : ℝ → ℝ) :
        (∑ s, F (score f s)) = ∑ s, (F (score g s + 1) + F (score g s - 1)) := by
      rw [← (Fin.consEquiv fun _ => Bool).sum_comp,Fintype.sum_prod_type,sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rcases hf 0 with h|h <;>
        simp [Fin.consEquiv,score,g,Fin.sum_univ_succ,sub_eq_add_neg,add_comm,h]
    constructor
    · rw [split (·^2)]
      simp_rw [show ∀ t : ℝ, (t+1)^2+(t-1)^2=2*t^2+2 by intro; ring]
      rw [sum_add_distrib,← mul_sum,h₂]
      simp [pow_succ]
      ring
    · rw [split (·^4)]
      simp_rw [show ∀ t : ℝ, (t+1)^4+(t-1)^4=2*t^4+12*t^2+2 by intro; ring]
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,h₂,h₄]
      simp [pow_succ]
      ring

lemma absolute {k n : ℕ} (hk : 0 < k) (hn : n ≤ 3*k+2)
    (f : Fin k → ℝ) (hf : ∀ i, f i = 1 ∨ f i = -1) :
    2^k * Real.sqrt n ≤ 3 * ∑ s, |score f s| := by
  let r := Real.sqrt (3*k)
  have rp : 0 < r := by unfold r; positivity
  have rr : r^2 = 3*(k:ℝ) := Real.sq_sqrt (by positivity)
  have point (x : ℝ) : 9*k*x^2 ≤ x^4 + 6*k*r*|x| := by
    have eq : |x|^4 = x^4 := by rw [show 4 = 2*2 by decide,pow_mul,pow_mul,sq_abs]
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-r)))
      (add_nonneg (abs_nonneg x) (by positivity : 0 ≤ 2*r)),eq,sq_abs x,
      congrArg (· * |x|^2) rr,congrArg (· * (r*|x|)) rr]
  obtain ⟨h₂,h₄⟩ := moments f hf
  have h := sum_le_sum (s := univ) fun s _ => point (score f s)
  rw [sum_add_distrib,← mul_sum,← mul_sum,h₂,h₄] at h
  have bound : Real.sqrt n * r ≤ 3*k+1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,rr,Real.sq_sqrt (by positivity)]
    have : (n:ℝ) ≤ 3*k+2 := by exact_mod_cast hn
    nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*k*r by positivity)
  linarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(k:ℝ)*2^k by positivity)]

private def signed (f : ℕ → ℕ → ℝ) (X : Finset ℕ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y

private def cross (f : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ :=
  ∑ y ∈ B, ∑ x ∈ A, f x y

/-- On separated sets, the cross term always uses the first set as its first coordinate. -/
private lemma signed_union (f : ℕ → ℕ → ℝ) (A B : Finset ℕ)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    signed f (A ∪ B) = signed f A + signed f B + cross f A B := by
  have hdisj : Disjoint A B := disjoint_left.2 fun x hx hy => (hsep x hx x hy).false
  unfold signed cross
  rw [sum_union hdisj, sum_comm (s := B) (t := A), add_right_comm, ← sum_add_distrib]
  congr 1 <;> refine sum_congr rfl fun x hx => ?_ <;> rw [filter_union]
  · rw [filter_eq_self.2 (hsep x hx)]
    exact sum_union (hdisj.mono_left (filter_subset _ _))
  · rw [filter_eq_empty_iff.2 fun y hy hxy => (hsep y hy x hx).not_gt hxy, empty_union]

private lemma largeDiscrepancy (f : ℕ → ℕ → ℝ)
    (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (n : ℕ) (hn : 3 ≤ n) (m : ℝ)
    (hm : ∀ X ⊆ Icc 1 n, |signed f X| ≤ m) :
    (n : ℝ) * Real.sqrt n ≤ 18 * m := by
  classical
  let k := n / 3
  let B := Icc (k + 1) n
  have hk : 0 < k := by dsimp [k]; omega
  let col (y : ℕ) (i : Fin k) := f (i.val+1) y
  have avg : (∑ _ : Fin k → Bool, (B.card:ℝ) * Real.sqrt n) ≤
      ∑ s, 3 * ∑ y ∈ B, |score (col y) s| := by
    have hh := sum_le_sum (s := B) fun y _ => absolute hk (show n ≤ 3*k+2 by unfold k; omega)
      (col y) (fun _ => hf _ _)
    rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at hh
    rw [sum_const,nsmul_eq_mul,← mul_sum]
    simpa [mul_assoc,mul_left_comm,mul_comm] using hh
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le univ_nonempty avg
  let e : Fin k ↪ ℕ := ⟨(·.val + 1), fun i j h => Fin.ext (Nat.succ_injective h)⟩
  let Ap : Finset ℕ := (univ.filter fun i : Fin k => s i).map e
  let An : Finset ℕ := (univ.filter fun i : Fin k => ¬ s i).map e
  let Bp := B.filter fun y => 0 ≤ score (col y) s
  let Bn := B.filter fun y => ¬ 0 ≤ score (col y) s
  have hmap (I : Finset (Fin k)) : I.map e ⊆ Icc 1 k := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_Icc.2 ⟨Nat.le_add_left 1 _, i.isLt⟩
  have hAp : Ap ⊆ Icc 1 k := hmap _
  have hAn : An ⊆ Icc 1 k := hmap _
  have hBp : Bp ⊆ B := filter_subset _ _
  have hBn : Bn ⊆ B := filter_subset _ _
  have hsep {A C : Finset ℕ} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) :
      ∀ x ∈ A, ∀ y ∈ C, x < y := by
    intro x hx y hy
    exact ((mem_Icc.mp (hA hx)).2).trans_lt (mem_Icc.mp (hC hy)).1
  have hmem {A C : Finset ℕ} (hA : A ⊆ Icc 1 k) (hC : C ⊆ B) :
      A ∪ C ⊆ Icc 1 n :=
    union_subset (hA.trans (Icc_subset_Icc_right (Nat.div_le_self n 3)))
      (hC.trans (Icc_subset_Icc (by omega) le_rfl))
  have hrows (C : Finset ℕ) :
      cross f Ap C - cross f An C = ∑ y ∈ C, score (col y) s := by
    unfold cross
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    simp only [Ap,An,sum_map,sum_filter,← sum_sub_distrib,col,score]
    refine sum_congr rfl fun i _ => ?_
    cases s i <;> simp <;> rfl
  have hcols :
      (∑ y ∈ Bp, score (col y) s) - (∑ y ∈ Bn, score (col y) s) =
        ∑ y ∈ B, |score (col y) s| := by
    simp only [Bp, Bn, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> simp [abs_of_nonneg, abs_of_nonpos, le_of_not_ge, *]
  have size : 2*(n:ℝ) ≤ 3 * B.card := by
    exact_mod_cast (show 2*n ≤ 3*B.card by simp [B,k]; omega)
  linarith only [mul_le_mul_of_nonneg_right size (Real.sqrt_nonneg n),hs,
    signed_union f Ap Bp (hsep hAp hBp), signed_union f Ap Bn (hsep hAp hBn),
    signed_union f An Bp (hsep hAn hBp), signed_union f An Bn (hsep hAn hBn),
    hrows Bp, hrows Bn, hcols, (abs_le.1 (hm _ (hmem hAp hBp))).2,
    (abs_le.1 (hm _ (hmem hAp hBn))).1, (abs_le.1 (hm _ (hmem hAn hBp))).1,
    (abs_le.1 (hm _ (hmem hAn hBn))).2]

private lemma admissible_nonempty (n : ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Icc 1 n, Erdos1028.imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨n * n, fun _ _ => 1, fun _ _ => .inl rfl, fun X hX => ?_⟩
  have h := card_le_card hX
  simp [Erdos1028.imbalance] at *
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (sum_le_card_nsmul X _ _ fun x _ => card_filter_le X _).trans (Nat.mul_le_mul h h)

end OMA.Signs

open OMA.Signs in
theorem OMA.solution : type_of% @Erdos1028.erdos_1028.variants.erdos_spencer := by
  apply Asymptotics.IsBigO.of_bound 18
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  obtain ⟨f, hf, hm⟩ := Nat.sInf_mem (admissible_nonempty n)
  have hlarge := largeDiscrepancy (fun x y => (f x y : ℝ)) (fun x y => by rcases hf x y with h | h <;> simp [h]) n hn
    (Erdos1028.H n) fun X hX => by
      unfold signed
      simp only [← Int.cast_sum, ← Int.cast_abs]
      exact_mod_cast hm X hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  exact hlarge
