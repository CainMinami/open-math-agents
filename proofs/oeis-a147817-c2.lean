import OMAStatements.S_oeis_a147817_c2

/-!
For a nonempty vertex set, every ranked graph has a source. Inclusion-exclusion
over all subsets of sources gives a triangular system for the counts. The
candidate polynomials satisfy the same system by finite differences. Strong
induction then identifies the actual counts, including the four-edge case.
The final coefficient calculation adapts the proof of oeis-a147817.
-/

open OMA.S_oeis_a147817_c2 Finset
namespace Count147817

open scoped Classical
noncomputable section

abbrev Edges := Finset (ℕ × ℕ)

lemma mem_graphs {V : Finset ℕ} {k : ℕ} {E : Edges} :
    E ∈ graphs V k ↔ (E ⊆ V ×ˢ V ∧ E.card = k) ∧ Consistent E := by
  simp [graphs]

def sources (V : Finset ℕ) (E : Edges) :=
  V.filter fun v => ∀ e ∈ E, e.2 ≠ v

def fixed (V S : Finset ℕ) (k : ℕ) :=
  (graphs V k).filter fun E => S ⊆ sources V E

lemma cancellation {V : Finset ℕ} (hV : V.Nonempty) (k : ℕ) :
    ∑ S ∈ V.powerset, (-1 : ℚ) ^ S.card * (fixed V S k).card = 0 := by
  unfold fixed
  simp_rw [← sum_boole, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_eq_zero fun E hE => ?_
  obtain ⟨⟨hsub, _⟩, r, hr⟩ := mem_graphs.mp hE
  obtain ⟨v, hv, hm⟩ := exists_min_image V r hV
  have hs : (sources V E).Nonempty := by
    refine ⟨v, mem_filter.mpr ⟨hv, fun e he eq => ?_⟩⟩
    have h := hr e he
    rw [eq] at h
    exact (hm _ (mem_product.mp (hsub he)).1).not_gt h
  have hf : V.powerset.filter (fun S => S ⊆ sources V E) = (sources V E).powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact and_iff_right_of_imp fun h => h.trans (filter_subset _ _)
  rw [← sum_filter, hf]
  exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hs

def inside (S : Finset ℕ) (E : Edges) := E.filter fun e => e.1 ∉ S
def across (S : Finset ℕ) (E : Edges) := E.filter fun e => e.1 ∈ S

/-- Removing designated sources leaves an arbitrary consistent graph and a free
choice of edges from the sources to the remaining vertices. -/
lemma split_count {V S : Finset ℕ} (hs : S ⊆ V) (k : ℕ) :
    (fixed V S k).card = ∑ j ∈ range (k+1),
      (graphs (V \ S) j).card * (S.card * (V \ S).card).choose (k-j) := by
  let parts := (range (k+1)).sigma fun j =>
    (graphs (V \ S) j) ×ˢ ((S ×ˢ (V \ S)).powersetCard (k-j))
  suffices h : (fixed V S k).card = parts.card by
    simpa [parts, card_sigma, card_product, card_powersetCard] using h
  refine card_bij' (fun E _ => ⟨(inside S E).card, inside S E, across S E⟩)
    (fun p _ => p.2.1 ∪ p.2.2) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hG, hsrc⟩ := mem_filter.mp hE
    obtain ⟨⟨hsub, hc⟩, r, hr⟩ := mem_graphs.mp hG
    have head : ∀ e ∈ E, e.2 ∈ V \ S := by
      intro e he
      exact mem_sdiff.mpr ⟨(mem_product.mp (hsub he)).2,
        fun h => (mem_filter.mp (hsrc h)).2 e he rfl⟩
    have hsize : (across S E).card + (inside S E).card = k := by
      exact (card_filter_add_card_filter_not (s := E) (fun e => e.1 ∈ S)).trans hc
    simp only [parts, mem_sigma, mem_range, mem_product, mem_graphs, mem_powersetCard]
    refine ⟨by omega, ⟨⟨?_, trivial⟩, r, fun e he => hr e (mem_filter.mp he).1⟩, ?_, by omega⟩
    · intro e he
      obtain ⟨he, hn⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨mem_sdiff.mpr ⟨(mem_product.mp (hsub he)).1, hn⟩, head e he⟩
    · intro e he
      obtain ⟨he, hy⟩ := mem_filter.mp he
      exact mem_product.mpr ⟨hy, head e he⟩
  · rintro ⟨j, A, B⟩ hp
    simp only [parts, mem_sigma, mem_range, mem_product, mem_graphs, mem_powersetCard] at hp
    obtain ⟨hj, ⟨⟨ha, ca⟩, r, hr⟩, hb, cb⟩ := hp
    have dis : Disjoint A B := by
      exact disjoint_left.mpr fun e ea eb =>
        (mem_sdiff.mp (mem_product.mp (ha ea)).1).2 (mem_product.mp (hb eb)).1
    rw [fixed, mem_filter, mem_graphs]
    refine ⟨⟨⟨?_, ?_⟩, (fun x => if x ∈ S then 0 else r x + 1), ?_⟩, ?_⟩
    · intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨h₁, h₂⟩ := mem_product.mp (ha h)
        exact mem_product.mpr ⟨(mem_sdiff.mp h₁).1, (mem_sdiff.mp h₂).1⟩
      · obtain ⟨h₁, h₂⟩ := mem_product.mp (hb h)
        exact mem_product.mpr ⟨hs h₁, (mem_sdiff.mp h₂).1⟩
    · rw [card_union_of_disjoint dis, ca, cb]
      omega
    · intro e he
      rcases mem_union.mp he with h | h
      · obtain ⟨h₁, h₂⟩ := mem_product.mp (ha h)
        simpa [(mem_sdiff.mp h₁).2, (mem_sdiff.mp h₂).2] using hr e h
      · obtain ⟨h₁, h₂⟩ := mem_product.mp (hb h)
        simp [h₁, (mem_sdiff.mp h₂).2]
    · intro x hx
      refine mem_filter.mpr ⟨hs hx, fun e he eq => ?_⟩
      rw [← eq] at hx
      rcases mem_union.mp he with h | h
      · exact (mem_sdiff.mp (mem_product.mp (ha h)).2).2 hx
      · exact (mem_sdiff.mp (mem_product.mp (hb h)).2).2 hx
  · intro E _
    ext e
    simp [inside, across]
    tauto
  · rintro ⟨j, A, B⟩ hp
    simp only [parts, mem_sigma, mem_range, mem_product, mem_graphs, mem_powersetCard] at hp
    obtain ⟨_, ⟨⟨ha, ca⟩, _⟩, hb, _⟩ := hp
    have hA : ∀ e ∈ A, e.1 ∉ S := fun _ he => (mem_sdiff.mp (mem_product.mp (ha he)).1).2
    have hB : ∀ e ∈ B, e.1 ∈ S := fun _ he => (mem_product.mp (hb he)).1
    have hi : inside S (A ∪ B) = A := by
      ext e
      simp only [inside, mem_filter, mem_union]
      grind
    have ho : across S (A ∪ B) = B := by
      ext e
      simp only [across, mem_filter, mem_union]
      grind
    simp only [hi, ho, ca]

open Polynomial

/-- Candidate counting polynomials for zero through four edges. We verify
them together, since deletion of sources can lower the edge count. -/
def P : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X * (X - 1)
  | 2 => C (1/2) * (X * (X - 1)) * (X * (X - 1) - 2)
  | 3 => C (1/6) * (X * (X - 1)) *
      ((X * (X - 1) - 2) * (X * (X - 1) - 4) - 2 * (X - 2))
  | 4 => C (1/24) * X * (X - 1) * (X - 2) * (X - 3) *
      (X^4 + 2*X^3 - 5*X^2 - 22*X - 30)
  | _ => 0

lemma degP {k : ℕ} (hk : k ≤ 4) : (P k).natDegree ≤ 2*k := by
  interval_cases k <;> simp only [P] <;> compute_degree!

def term (n k i : ℕ) : ℚ :=
  ∑ j ∈ range (k+1), (P j).eval (↑(n-i)) * ↑((i*(n-i)).choose (k-j))

/-- In the variable X counting the vertices left after deletion, there are
X(n-X) possible crossing edges. Selecting k-j of them costs degree 2(k-j). -/
def convPoly (n k : ℕ) : ℚ[X] :=
  ∑ j ∈ range (k+1), P j *
    ((descPochhammer ℚ (k-j)).comp ((C (n : ℚ) - X) * X) * C ((k-j).factorial : ℚ)⁻¹)

lemma degConv (n : ℕ) {k : ℕ} (hk : k ≤ 4) : (convPoly n k).natDegree ≤ 2*k := by
  have hd : ((C (n : ℚ) - X) * X).natDegree ≤ 2 := by compute_degree!
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  apply natDegree_mul_le.trans
  apply le_trans (Nat.add_le_add (degP (hjk.trans hk))
    ((natDegree_mul_C_le _ _).trans natDegree_comp_le))
  rw [descPochhammer_natDegree]
  have := Nat.mul_le_mul_left (k-j) hd
  omega

lemma evalConv (n k i : ℕ) (hi : i ≤ n) :
    (convPoly n k).eval (i : ℚ) = term n k (n-i) := by
  unfold convPoly term
  rw [eval_finsetSum, Nat.sub_sub_self hi]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_C,
    Nat.cast_choose_eq_descPochhammer_div, Nat.cast_mul, Nat.cast_sub hi, div_eq_mul_inv]

lemma large (n k : ℕ) (hn : 2*k < n) (hk : k ≤ 4) :
    ∑ i ∈ range (n+1), (n.choose i : ℚ) * ((-1 : ℚ)^i * term n k i) = 0 := by
  have hd : (convPoly n k).natDegree < n := (degConv n hk).trans_lt (by omega)
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hd) 0
  rw [fwdDiff_iter_eq_sum_shift] at hz
  rw [← sum_range_reflect]
  refine Eq.trans (sum_congr rfl fun i hi => ?_) hz
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, Nat.choose_symm h, nsmul_eq_mul, mul_one, zero_add,
    evalConv n k i h, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  ring

set_option maxHeartbeats 5000000 in
lemma model_sum (n k : ℕ) (hn : 0 < n) (hk : k ≤ 4) :
    ∑ i ∈ range (n+1), (n.choose i : ℚ) * ((-1 : ℚ)^i * term n k i) = 0 := by
  by_cases h : 2*k < n
  · exact large n k h hk
  have hl := le_of_not_gt h
  interval_cases k <;> norm_num at hl <;> interval_cases n <;>
    norm_num [sum_range_succ, term, P, Nat.choose]

lemma term_zero (n k : ℕ) : term n k 0 = (P k).eval (n : ℚ) := by
  unfold term
  rw [sum_eq_single k]
  · simp
  · intro j hj hne
    have hlt : j < k := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hj)) hne
    rw [zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · simp

lemma count (V : Finset ℕ) (k : ℕ) (hk : k ≤ 4) :
    ((graphs V k).card : ℚ) = (P k).eval (V.card : ℚ) := by
  induction V using Finset.strongInductionOn generalizing k with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl | hv
    · have hg : Consistent ∅ := ⟨fun _ => 0, by simp⟩
      interval_cases k <;> norm_num [P, graphs, filter_singleton, hg, powersetCard_eq_empty]
    have hm : ∑ S ∈ V.powerset, (-1 : ℚ)^S.card * term V.card k S.card = 0 := by
      rw [sum_powerset_apply_card (fun i => (-1 : ℚ)^i * term V.card k i)]
      simpa only [nsmul_eq_mul] using model_sum V.card k (card_pos.mpr hv) hk
    have eq := (cancellation hv k).trans hm.symm
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single (∅ : Finset ℕ)] at eq
    · simpa [fixed, term_zero, sub_eq_zero] using eq
    · intro S hS hne
      have hs := mem_powerset.mp hS
      apply sub_eq_zero.mpr
      congr 1
      rw [split_count hs, Nat.cast_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [Nat.cast_mul, ih _ (sdiff_ssubset hs (nonempty_iff_ne_empty.mpr hne)) j
        ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk), card_sdiff_of_subset hs]
    · simp

end
end Count147817

open PowerSeries

private lemma four_count (n : ℕ) :
    a n = (1/24 : ℚ) * n * (n - 1 : ℚ) * (n - 2 : ℚ) * (n - 3 : ℚ) *
      ((n : ℚ)^4 + 2*(n : ℚ)^3 - 5*(n : ℚ)^2 - 22*n - 30) := by
  unfold a
  rw [Count147817.count _ _ (by decide), card_range]
  simp [Count147817.P]

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147817_c2.main := by
  constructor
  · ext n
    ring_nf
    rcases n with _|_|_|_|_|_|_|_|_|n <;>
      simp [← map_ofNat C, coeff_mul_X_pow', four_count] <;> ring
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 9 ≤ n by omega)
    simp [four_count]
    ring
