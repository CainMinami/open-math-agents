import OMAStatements.S_mo_26365_c2
import Mathlib

-- Upstream: lefttosolve statements/mo-26365-c2.lean (declaration OMA.S_mo_26365_c2.main)

-- Credit: @TataSatyaPratheek
-- Proof. Write Φ for projected Jacobi and r i j = |A i j| / |A i i| (j ≠ i). Since t ↦ max t 0 is
-- 1-Lipschitz, |Φ x i - Φ y i| ≤ ∑_{j ≠ i} r i j |x j - y j|. Let v 0 = 1 and v (m+1) = R v m
-- (R = (r i j)); then |Φ^[m] x i - Φ^[m] y i| ≤ ‖x - y‖∞ v m i. Both hypotheses give weak dominance
-- (row sums of R at most 1, so v is antitone and ≤ 1) and the chain property: every nonempty S has
-- an index i that is a strict row or has A i j ≠ 0 for some j ∉ S. Hence the set {i | v m i = 1}
-- shrinks strictly while nonempty, v n < 1, and Φ^[n] is a contraction for the sup norm. Its fixed
-- point z is fixed by Φ, ‖Φ^[k] x - z‖∞ is antitone, and along k = n q it tends to 0 (Banach).

namespace W47mo26365

open OMA.S_mo_26365_c2 Filter Topology Finset Function

variable {n : ℕ}

/-- Weak dominance together with the chain property (implied by both hypotheses). -/
structure Hyp (A : Matrix (Fin n) (Fin n) ℝ) : Prop where
  weak : ∀ i, ∑ j ∈ univ.erase i, |A i j| ≤ |A i i|
  chain : ∀ S : Finset (Fin n), S.Nonempty → ∃ i ∈ S,
    (∑ j ∈ univ.erase i, |A i j| < |A i i|) ∨ ∃ j ∉ S, A i j ≠ 0

theorem hyp_of (A : Matrix (Fin n) (Fin n) ℝ)
    (h : StrictlyDiagDominant A ∨ IrreduciblyDiagDominant A) : Hyp A := by
  rcases h with h | ⟨hw, ⟨i0, hi0⟩, hirr⟩
  · exact ⟨fun i => (h i).le, fun S ⟨i, hi⟩ => ⟨i, hi, Or.inl (h i)⟩⟩
  · refine ⟨hw, fun S hS => ?_⟩
    by_cases hU : S = univ
    · exact ⟨i0, hU ▸ mem_univ _, Or.inl hi0⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := hirr S hS hU
      exact ⟨i, hi, Or.inr ⟨j, hj, hij⟩⟩

theorem diag_ne {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) : A i i ≠ 0 := by
  obtain ⟨i', hi', hc⟩ := h.chain {i} ⟨i, mem_singleton_self i⟩
  rw [mem_singleton] at hi'
  rw [hi'] at hc
  intro h0
  rcases hc with hc | ⟨j, hj, hij⟩
  · rw [h0, abs_zero] at hc
    exact absurd hc (not_lt.2 (sum_nonneg fun _ _ => abs_nonneg _))
  · have hji : j ∈ univ.erase i :=
      mem_erase.2 ⟨fun e => hj (e ▸ mem_singleton_self _), mem_univ _⟩
    have hw := h.weak i
    rw [h0, abs_zero] at hw
    have hle : |A i j| ≤ ∑ k ∈ univ.erase i, |A i k| :=
      single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) hji
    exact hij (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))

noncomputable def r (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ := |A i j| / |A i i|

theorem r_nonneg (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : 0 ≤ r A i j :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

theorem sum_r {A : Matrix (Fin n) (Fin n) ℝ} (i : Fin n) :
    ∑ j ∈ univ.erase i, r A i j = (∑ j ∈ univ.erase i, |A i j|) / |A i i| := by
  rw [sum_div]; rfl

theorem sum_r_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) :
    ∑ j ∈ univ.erase i, r A i j ≤ 1 := by
  rw [sum_r, div_le_one (abs_pos.2 (diag_ne h i))]; exact h.weak i

theorem sum_r_lt {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n)
    (hi : ∑ j ∈ univ.erase i, |A i j| < |A i i|) : ∑ j ∈ univ.erase i, r A i j < 1 := by
  rw [sum_r, div_lt_one (abs_pos.2 (diag_ne h i))]; exact hi

noncomputable def v (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Fin n → ℝ
  | 0 => fun _ => 1
  | m + 1 => fun i => ∑ j ∈ univ.erase i, r A i j * v A m j

theorem v_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : ∀ m i, 0 ≤ v A m i
  | 0, _ => zero_le_one
  | m + 1, i => sum_nonneg fun j _ => mul_nonneg (r_nonneg A i j) (v_nonneg A m j)

theorem v_le_one {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m i, v A m i ≤ 1
  | 0, _ => le_rfl
  | m + 1, i => by
    show ∑ j ∈ univ.erase i, r A i j * v A m j ≤ 1
    calc ∑ j ∈ univ.erase i, r A i j * v A m j ≤ ∑ j ∈ univ.erase i, r A i j :=
          sum_le_sum fun j _ => mul_le_of_le_one_right (r_nonneg A i j) (v_le_one h m j)
      _ ≤ 1 := sum_r_le h i

theorem v_succ_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m i, v A (m + 1) i ≤ v A m i
  | 0, i => v_le_one h 1 i
  | m + 1, i => by
    show ∑ j ∈ univ.erase i, r A i j * v A (m + 1) j ≤ ∑ j ∈ univ.erase i, r A i j * v A m j
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v_succ_le h m j) (r_nonneg A i j)

theorem v_succ_lt {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (m : ℕ) (i : Fin n)
    (hi : (∑ j ∈ univ.erase i, |A i j| < |A i i|) ∨
      ∃ j ∈ univ.erase i, v A m j < 1 ∧ A i j ≠ 0) : v A (m + 1) i < 1 := by
  show ∑ j ∈ univ.erase i, r A i j * v A m j < 1
  rcases hi with hi | ⟨j, hj, hvj, hAj⟩
  · calc ∑ j ∈ univ.erase i, r A i j * v A m j ≤ ∑ j ∈ univ.erase i, r A i j :=
          sum_le_sum fun j _ => mul_le_of_le_one_right (r_nonneg A i j) (v_le_one h m j)
      _ < 1 := sum_r_lt h i hi
  · have hr : 0 < r A i j := div_pos (abs_pos.2 hAj) (abs_pos.2 (diag_ne h i))
    calc ∑ j ∈ univ.erase i, r A i j * v A m j < ∑ j ∈ univ.erase i, r A i j :=
          sum_lt_sum (fun k _ => mul_le_of_le_one_right (r_nonneg A i k) (v_le_one h m k))
            ⟨j, hj, mul_lt_of_lt_one_right hr hvj⟩
      _ ≤ 1 := sum_r_le h i

/-- The indices where `v m` is still `1`. -/
noncomputable def T (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ¬ v A m i < 1

theorem card_T {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) : ∀ m, (T A m).card ≤ n - m
  | 0 => by simpa using card_le_univ (T A 0)
  | m + 1 => by
    have hsub : T A (m + 1) ⊆ T A m := by
      intro i hi
      simp only [T, mem_filter, mem_univ, true_and, not_lt] at hi ⊢
      exact hi.trans (v_succ_le h m i)
    rcases (T A m).eq_empty_or_nonempty with he | hne
    · rw [he, subset_empty] at hsub; rw [hsub, card_empty]; exact Nat.zero_le _
    · obtain ⟨i, hi, hc⟩ := h.chain (T A m) hne
      have hlt : v A (m + 1) i < 1 := by
        apply v_succ_lt h m i
        rcases hc with hc | ⟨j, hj, hij⟩
        · exact Or.inl hc
        · refine Or.inr ⟨j, mem_erase.2 ⟨fun e => hj (e ▸ hi), mem_univ _⟩, ?_, hij⟩
          simpa [T] using hj
      have hss : T A (m + 1) ⊂ T A m :=
        (ssubset_iff_of_subset hsub).2 ⟨i, hi, by simp [T, hlt]⟩
      have := card_lt_card hss
      have := card_T h m
      omega

theorem v_lt_one {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (i : Fin n) : v A n i < 1 := by
  have h0 : T A n = ∅ := by
    have := card_T h n
    rw [Nat.sub_self, Nat.le_zero, card_eq_zero] at this
    exact this
  by_contra hc
  have : i ∈ T A n := by simp only [T, mem_filter, mem_univ, true_and]; exact hc
  rw [h0] at this; exact absurd this (notMem_empty i)

theorem step_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b x y : Fin n → ℝ) (i : Fin n) :
    |(projection ∘ jacobi A b) x i - (projection ∘ jacobi A b) y i| ≤
      ∑ j ∈ univ.erase i, r A i j * |x j - y j| := by
  have hpos : 0 < |A i i| := abs_pos.2 (diag_ne h i)
  have e : jacobi A b x i - jacobi A b y i =
      (∑ j ∈ univ.erase i, A i j * (y j - x j)) / A i i := by
    simp only [jacobi]
    rw [div_sub_div_same]
    congr 1
    rw [show ∑ j ∈ univ.erase i, A i j * (y j - x j) =
        ∑ j ∈ univ.erase i, (A i j * y j - A i j * x j) from
        sum_congr rfl fun _ _ => mul_sub _ _ _, sum_sub_distrib]
    ring
  calc |(projection ∘ jacobi A b) x i - (projection ∘ jacobi A b) y i|
      ≤ |jacobi A b x i - jacobi A b y i| := abs_max_sub_max_le_abs _ _ _
    _ = |∑ j ∈ univ.erase i, A i j * (y j - x j)| / |A i i| := by rw [e, abs_div]
    _ ≤ (∑ j ∈ univ.erase i, |A i j| * |x j - y j|) / |A i i| := by
        apply div_le_div_of_nonneg_right _ hpos.le
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
        rw [abs_mul, abs_sub_comm]
    _ = ∑ j ∈ univ.erase i, r A i j * |x j - y j| := by
        rw [sum_div]; refine sum_congr rfl fun j _ => ?_; rw [r]; ring

theorem iter_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ) :
    ∀ (m : ℕ) (x y : Fin n → ℝ) (i : Fin n),
      |(projection ∘ jacobi A b)^[m] x i - (projection ∘ jacobi A b)^[m] y i| ≤
        dist x y * v A m i
  | 0, x, y, i => by
    simp only [iterate_zero, id_eq, v, mul_one]
    rw [← Real.dist_eq]; exact dist_le_pi_dist x y i
  | m + 1, x, y, i => by
    rw [iterate_succ_apply', iterate_succ_apply']
    refine (step_le h b _ _ i).trans ?_
    show _ ≤ dist x y * ∑ j ∈ univ.erase i, r A i j * v A m j
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      calc r A i j * |_ - _| ≤ r A i j * (dist x y * v A m j) :=
            mul_le_mul_of_nonneg_left (iter_le h b m x y j) (r_nonneg A i j)
        _ = dist x y * (r A i j * v A m j) := by ring

theorem dist_iter_le {A : Matrix (Fin n) (Fin n) ℝ} (h : Hyp A) (b : Fin n → ℝ) (m : ℕ)
    (K : ℝ) (hK : 0 ≤ K) (hv : ∀ i, v A m i ≤ K) (x y : Fin n → ℝ) :
    dist ((projection ∘ jacobi A b)^[m] x) ((projection ∘ jacobi A b)^[m] y) ≤ K * dist x y := by
  refine (dist_pi_le_iff (mul_nonneg hK dist_nonneg)).2 fun i => ?_
  rw [Real.dist_eq]
  calc _ ≤ dist x y * v A m i := iter_le h b m x y i
    _ ≤ dist x y * K := mul_le_mul_of_nonneg_left (hv i) dist_nonneg
    _ = K * dist x y := mul_comm _ _

end W47mo26365

open W47mo26365 OMA.S_mo_26365_c2 Filter Topology Finset Function in
theorem OMA.solution : type_of% @OMA.S_mo_26365_c2.main := by
  intro n A b hdom x _
  have h := hyp_of A hdom
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨x, ?_⟩
    have hc : ∀ k, (projection ∘ jacobi A b)^[k] x = x := fun k => funext fun i => i.elim0
    simp only [hc]
    exact tendsto_const_nhds
  set Φ := projection ∘ jacobi A b with hΦ
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  set K := univ.sup' hne (v A n) with hKdef
  have hvK : ∀ i, v A n i ≤ K := fun i => le_sup' (v A n) (mem_univ i)
  have hK1 : K < 1 := (sup'_lt_iff hne).2 fun i _ => v_lt_one h i
  have hK0 : 0 ≤ K := (v_nonneg A n ⟨0, hn⟩).trans (hvK _)
  have hg : ContractingWith (⟨K, hK0⟩ : NNReal) Φ^[n] := by
    refine ⟨(NNReal.coe_lt_coe (r₁ := ⟨K, hK0⟩) (r₂ := 1)).1 hK1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact dist_iter_le h b n K hK0 hvK x y
  set z := ContractingWith.fixedPoint Φ^[n] hg with hzdef
  have hzn : Φ^[n] z = z := ContractingWith.fixedPoint_isFixedPt hg
  have hz : Φ z = z := by
    have : IsFixedPt Φ^[n] (Φ z) := by
      show Φ^[n] (Φ z) = Φ z
      rw [← iterate_succ_apply, iterate_succ_apply', hzn]
    exact ContractingWith.fixedPoint_unique hg this
  have hzk : ∀ k, Φ^[k] z = z := fun k => iterate_fixed hz k
  have h1 : ∀ a c : Fin n → ℝ, dist (Φ a) (Φ c) ≤ dist a c := fun a c => by
    have := dist_iter_le h b 1 1 zero_le_one (fun i => v_le_one h 1 i) a c
    rw [one_mul] at this
    exact this
  refine ⟨z, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hanti : Antitone fun k => dist (Φ^[k] x) z := by
    refine antitone_nat_of_succ_le fun k => ?_
    show dist (Φ^[k + 1] x) z ≤ dist (Φ^[k] x) z
    rw [iterate_succ_apply']
    calc dist (Φ (Φ^[k] x)) z = dist (Φ (Φ^[k] x)) (Φ z) := by rw [hz]
      _ ≤ dist (Φ^[k] x) z := h1 _ _
  have hsub : Tendsto (fun q => dist (Φ^[n * q] x) z) atTop (𝓝 0) := by
    have := tendsto_iff_dist_tendsto_zero.1 (hg.tendsto_iterate_fixedPoint x)
    refine this.congr fun q => ?_
    rw [iterate_mul]
  refine squeeze_zero (fun k => dist_nonneg) (fun k => hanti (Nat.mul_div_le k n))
    (hsub.comp (Nat.tendsto_div_const_atTop hn.ne'))
