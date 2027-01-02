import OMAStatements.S_oeis_a019450

/-!
# A019450 via multiple zeta values with a strict initial descent

Source: https://oeis.org/A019450
Credit: @winsid96

Broadhurst's Q3 and equations (8), (14), (20) in arXiv:hep-th/9612012
concern nonalternating MZVs. At OEIS index n the weight is 2n+13.

In every weight the depth-five quotient is spanned by the classes
of Z(a,b,c,d,e) with a > b. We prove convergence from the given
partial sums and the insertion relation from their increments.
The other four placements of a leading letter a begin with b.
When b > a this raises the first letter, and for b = a the initial
run either stays unchanged with known multiplicity or shortens.

H1 asks for the predicted spanning bound on these remaining values.
H2 asks for that many independent classes among them. Neither bound
is assumed in the descent theorem.
-/

namespace OMA.R_oeis_a019450_R1

open OMA.S_oeis_a019450 Filter Topology

section

lemma partial_nonneg (l : List ℕ) (N : ℕ) : 0 ≤ partialZeta l N := by
  induction l generalizing N with
  | nil => simp [partialZeta]
  | cons a l ih =>
    rw [partialZeta]
    exact Finset.sum_nonneg fun j _ => div_nonneg (ih j) (by positivity)

lemma partial_step (s : ℕ) (l : List ℕ) (N : ℕ) :
    partialZeta (s :: l) (N + 1) =
      partialZeta (s :: l) N + partialZeta l N / ((N : ℝ) + 1) ^ s := by
  simp only [partialZeta, Finset.sum_range_succ]

lemma telescope_step (u v x : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 1 ≤ x) :
    u / x ^ 2 + 2 * (u + v / x) / (x + 1) ≤ 2 * u / x + 2 * (v / x ^ 2) := by
  have xp : 0 < x := by linarith
  field_simp
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hx)]

/-- The compensated sum grows by at most twice the summand for the shorter tail.
This works even for strings of ones. -/
lemma tail_step {s : ℕ} (hs : 0 < s) (l : List ℕ) (N : ℕ) :
    partialZeta (2 :: s :: l) N + 2 * partialZeta (s :: l) N / ((N : ℝ) + 1) ≤
      2 * partialZeta (2 :: l) N := by
  induction N with
  | zero => simp [partialZeta]
  | succ n ih =>
    rw [partial_step, partial_step s, partial_step 2 l, Nat.cast_succ]
    have small : partialZeta l n / ((n : ℝ) + 1) ^ s ≤ partialZeta l n / ((n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_left (partial_nonneg l n) (by positivity)
      exact le_self_pow₀ (by simp) (by omega)
    have h := telescope_step _ _ _ (partial_nonneg (s :: l) n) (partial_nonneg l n)
      (show (1 : ℝ) ≤ n + 1 by simp)
    have h' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right small (partialZeta (s :: l) n))
        (show (0 : ℝ) ≤ 2 by norm_num)) (show (0 : ℝ) ≤ n + 1 + 1 by positivity)
    linarith

lemma partial_bound {l : List ℕ} (hl : ∀ s ∈ l, 0 < s) (N : ℕ) :
    partialZeta (2 :: l) N ≤ 2 ^ (l.length + 1) := by
  induction l with
  | nil =>
    suffices ∀ n : ℕ, partialZeta [2] n + 2 / ((n : ℝ) + 1) ≤ 2 by
      simpa using (le_add_of_nonneg_right (show (0 : ℝ) ≤ 2 / (N + 1) by positivity)).trans
        (this N)
    intro n
    induction n with
    | zero => simp [partialZeta]
    | succ n ih =>
      rw [partial_step, partialZeta, Nat.cast_succ]
      have h := telescope_step 1 0 ((n : ℝ) + 1) (by norm_num) (by simp) (by simp)
      simp only [zero_div, add_zero, mul_one, mul_zero] at h
      linarith
  | cons s l ih =>
    have h := tail_step (hl s (by simp)) l N
    have t := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
    rw [List.length_cons, pow_succ]
    have hp := partial_nonneg (s :: l) N
    have hq : 0 ≤ 2 * partialZeta (s :: l) N / ((N : ℝ) + 1) := by positivity
    linarith

theorem zeta_limit {s : ℕ} {l : List ℕ} (hs : 2 ≤ s) (hl : ∀ i ∈ l, 0 < i) :
    Tendsto (partialZeta (s :: l)) atTop (𝓝 (multipleZeta (s :: l))) := by
  have h : Summable (fun j : ℕ => partialZeta l j / ((j : ℝ) + 1) ^ s) := by
    refine summable_of_sum_range_le (c := 2 ^ (l.length + 1))
      (fun n => div_nonneg (partial_nonneg _ _) (by positivity)) fun n => ?_
    refine le_trans ?_ (partial_bound hl n)
    rw [partialZeta]
    exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_left (partial_nonneg l j)
      (by positivity) (pow_le_pow_right₀ (by simp) hs)
  rw [multipleZeta]
  simpa only [partialZeta] using h.hasSum.tendsto_sum_nat

end

section

/-- Split at the largest index. Equality of the indices produces the merge term. -/
lemma partial_product (a b : ℕ) (l : List ℕ) (n : ℕ) :
    partialZeta [a] n * partialZeta (b :: l) n =
      partialZeta (a :: b :: l) n + partialZeta ((a + b) :: l) n +
        ∑ j ∈ Finset.range n, partialZeta [a] j * partialZeta l j / ((j : ℝ) + 1) ^ b := by
  induction n with
  | zero => simp [partialZeta]
  | succ n ih =>
    rw [partial_step a [], partial_step b l, partial_step a (b :: l),
      partial_step (a + b), Finset.sum_range_succ, show partialZeta [] n = 1 by rw [partialZeta], pow_add]
    rw [add_mul, mul_add, ih]
    ring

lemma prefix_sum (s : ℕ) (l : List ℕ) (n : ℕ) :
    (∑ j ∈ Finset.range n, partialZeta l j / ((j : ℝ) + 1) ^ s) =
      partialZeta (s :: l) n := by
  rw [partialZeta]

lemma finite_stuffle (a b c d e n : ℕ) :
    partialZeta [a] n * partialZeta [b,c,d,e] n =
      partialZeta [a,b,c,d,e] n +
      partialZeta [(a+b),c,d,e] n +
      partialZeta [b,a,c,d,e] n +
      partialZeta [b,(a+c),d,e] n +
      partialZeta [b,c,a,d,e] n +
      partialZeta [b,c,(a+d),e] n +
      partialZeta [b,c,d,a,e] n +
      partialZeta [b,c,d,(a+e)] n +
      partialZeta [b,c,d,e,a] n := by
  have empty (j : ℕ) : partialZeta [] j = 1 := by rw [partialZeta]
  simp only [partial_product, empty, mul_one, add_div, Finset.sum_add_distrib, prefix_sum]
  ring

theorem stuffle_four {a b c d e : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) :
    multipleZeta [a] * multipleZeta [b,c,d,e] =
      multipleZeta [a,b,c,d,e] +
      multipleZeta [(a+b),c,d,e] +
      multipleZeta [b,a,c,d,e] +
      multipleZeta [b,(a+c),d,e] +
      multipleZeta [b,c,a,d,e] +
      multipleZeta [b,c,(a+d),e] +
      multipleZeta [b,c,d,a,e] +
      multipleZeta [b,c,d,(a+e)] +
      multipleZeta [b,c,d,e,a] := by
  have h := (zeta_limit (l := []) ha (by simp)).mul
    (zeta_limit (l := [c,d,e]) hb (by simp [hc, hd, he]))
  apply tendsto_nhds_unique h
  simp only [finite_stuffle]
  repeat' first | apply Tendsto.add | apply zeta_limit
  all_goals first | omega | (simp; omega)

end

section

/-- A functional satisfying the depth-five insertion relations is determined
by its values on strict initial descents. At a fixed first letter, strip the
initial run of equal letters, counting repeated insertions with multiplicity. -/
lemma descent_test (w : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ)
    (ins : ∀ a b c d e, 2 ≤ a → 2 ≤ b → 0 < c → 0 < d → 0 < e →
      a + b + c + d + e = w →
      F a b c d e + F b a c d e + F b c a d e + F b c d a e + F b c d e a = 0)
    (desc : ∀ a b c d e, b < a → 0 < b → 0 < c → 0 < d → 0 < e →
      a + b + c + d + e = w → F a b c d e = 0) :
    ∀ a b c d e, 2 ≤ a → 0 < b → 0 < c → 0 < d → 0 < e →
      a + b + c + d + e = w → F a b c d e = 0 := by
  suffices test : ∀ k a b c d e, w ≤ k + a → 2 ≤ a → 0 < b → 0 < c → 0 < d → 0 < e →
      a + b + c + d + e = w → F a b c d e = 0 by
    exact fun a b c d e => test w a b c d e (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro a b c d e hk ha hb hc hd he hw
    have one (p q r s : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
        (wt : a + p + q + r + s = w) (ne : p ≠ a) : F a p q r s = 0 := by
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact desc a p q r s lt hp hq hr hs wt
      have big := ih p
      have h := ins a p q r s ha (by omega) hq hr hs wt
      rw [big a q r s (by omega) (by omega) (by omega) hq hr hs (by omega),
        big q a r s (by omega) (by omega) hq (by omega) hr hs (by omega),
        big q r a s (by omega) (by omega) hq hr (by omega) hs (by omega),
        big q r s a (by omega) (by omega) hq hr hs (by omega) (by omega)] at h
      simpa using h
    by_cases eb : b = a
    case neg => exact one b c d e hb hc hd he hw eb
    subst b
    have two (q r s : ℕ) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
        (wt : a + a + q + r + s = w) (ne : q ≠ a) : F a a q r s = 0 := by
      have h := ins a a q r s ha ha hq hr hs wt
      rw [one q a r s hq hb hr hs (by omega) ne, one q r a s hq hr hb hs (by omega) ne,
        one q r s a hq hr hs hb (by omega) ne] at h
      linarith only [h]
    by_cases ec : c = a
    case neg => exact two c d e hc hd he hw ec
    subst c
    have three (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
        (wt : a + a + a + r + s = w) (ne : r ≠ a) : F a a a r s = 0 := by
      have h := ins a a a r s ha ha hb hr hs wt
      rw [two r a s hr hb hs (by omega) ne, two r s a hr hs hb (by omega) ne] at h
      linarith only [h]
    by_cases ed : d = a
    case neg => exact three d e hd he hw ed
    subst d
    have h := ins a a a a e ha ha hb hb he hw
    by_cases ee : e = a
    · subst e
      linarith only [h]
    · rw [three e a he hb (by omega) ee] at h
      linarith only [h]

end

section

lemma admissible_four {a b c d : ℕ}
    (ha : 2 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    admissible [a,b,c,d] :=
  ⟨a, [b,c,d], rfl, ha, by simp [hb, hc, hd]⟩

lemma insertion_zero {w : ℕ} (f : ℝ →ₗ[ℚ] ℚ)
    (lo : ∀ x ∈ depthSpan w 4, f x = 0) (prod : ∀ x ∈ productSpan w, f x = 0)
    (a b c d e : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (wt : a + b + c + d + e = w) :
    f (multipleZeta [a,b,c,d,e]) + f (multipleZeta [b,a,c,d,e]) +
    f (multipleZeta [b,c,a,d,e]) + f (multipleZeta [b,c,d,a,e]) +
    f (multipleZeta [b,c,d,e,a]) = 0 := by
  have killed (p q r s : ℕ) (hp : 2 ≤ p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
      (hw : p + q + r + s = w) : f (multipleZeta [p,q,r,s]) = 0 := by
    exact lo _ (Submodule.subset_span ⟨[p,q,r,s], admissible_four hp hq hr hs,
      by simp; omega, by simp, rfl⟩)
  have eq : f (multipleZeta [a] * multipleZeta [b,c,d,e]) = 0 := by
    exact prod _ (Submodule.subset_span ⟨[a], [b,c,d,e], ⟨a, [], rfl, ha, by simp⟩,
      admissible_four hb hc hd he, by simp; omega, rfl⟩)
  rw [stuffle_four ha hb hc hd he] at eq
  simp only [map_add] at eq
  rw [killed (a+b) c d e (by omega) hc hd he wt,
    killed b (a+c) d e hb (by omega) hd he (by omega),
    killed b c (a+d) e hb hc (by omega) he (by omega),
    killed b c d (a+e) hb hc hd (by omega) (by omega)] at eq
  simpa only [add_zero] using eq

/-- After products and depth at most four, it suffices to span the values
with strictly decreasing first two indices. This holds for every weight. -/
theorem descent_span (w : ℕ) (T : Submodule ℚ ℝ)
    (lo : depthSpan w 4 ≤ T) (prod : productSpan w ≤ T)
    (desc : ∀ a b c d e : ℕ, b < a → 0 < b → 0 < c → 0 < d → 0 < e →
      a + b + c + d + e = w → multipleZeta [a,b,c,d,e] ∈ T) :
    depthSpan w 5 ≤ T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, hw, len, rfl⟩
  by_cases short : l.length ≤ 4
  · exact lo (Submodule.subset_span ⟨l, hl, hw, short, rfl⟩)
  change multipleZeta l ∈ T
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff T _).mp
  intro f hf
  have zero := (Submodule.mem_dualAnnihilator f).mp hf
  have key := descent_test w (fun a b c d e => f (multipleZeta [a,b,c,d,e]))
    (insertion_zero f (fun x h => zero x (lo h)) (fun x h => zero x (prod h)))
    (fun a b c d e h hb hc hd he hw => zero _ (desc a b c d e h hb hc hd he hw))
  obtain ⟨a, tail, rfl, ha, ht⟩ := hl
  rcases tail with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨u, us⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at len short <;> try omega
  simp at ht hw
  exact key a b c d e ha ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (by omega)

/-- Realize the pulled-back quotient as the image in the ambient quotient. -/
lemma image_rank (D K : Submodule ℚ ℝ) :
    Module.rank ℚ (D ⧸ K.comap D.subtype) = Module.rank ℚ (D.map K.mkQ) := by
  have h := (LinearMap.quotKerEquivRange (K.mkQ.comp D.subtype)).rank_eq
  rwa [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.range_comp, Submodule.range_subtype] at h

end

/-- Cover just the initial descents by at most the predicted number of
classes. A spanning family here need not itself consist of periods. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let w := 2 * n + 13
    let K := depthSpan w 4 ⊔ productSpan w
    ∃ v : Fin (coefficient n) → (ℝ ⧸ K), ∀ a b c d e : ℕ,
      b < a → 0 < b → 0 < c → 0 < d → 0 < e → a + b + c + d + e = w →
      K.mkQ (multipleZeta [a,b,c,d,e]) ∈ Submodule.span ℚ (Set.range v)

/-- Exhibit independent real periods with a strict initial descent,
modulo lower depth and products. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let w := 2 * n + 13
    let K := depthSpan w 4 ⊔ productSpan w
    ∃ v : Fin (coefficient n) → ℝ,
      (∀ i, ∃ a b c d e : ℕ, b < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
        a + b + c + d + e = w ∧ v i = multipleZeta [a,b,c,d,e]) ∧
      LinearIndependent ℚ (fun i => K.mkQ (v i))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a019450.main := by
  intro upper lower n hn
  let w := 2 * n + 13
  let D := depthSpan w 5
  let K := depthSpan w 4 ⊔ productSpan w
  change Module.rank ℚ (D ⧸ K.comap D.subtype) = (coefficient n : Cardinal)
  rw [image_rank]
  apply le_antisymm
  · obtain ⟨v, hv⟩ := upper n hn
    let S := Submodule.span ℚ (Set.range v)
    have ker : K ≤ S.comap K.mkQ := by
      intro x hx
      change K.mkQ x ∈ S
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hx]
      exact S.zero_mem
    have cov : D.map K.mkQ ≤ S := by
      apply Submodule.map_le_iff_le_comap.mpr
      exact descent_span w _ (le_sup_left.trans ker) (le_sup_right.trans ker) hv
    exact (Submodule.rank_mono cov).trans ((rank_span_le _).trans
      (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin _)))
  · obtain ⟨v, hv, independent⟩ := lower n hn
    have sub : Submodule.span ℚ (Set.range (fun i => K.mkQ (v i))) ≤ D.map K.mkQ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      refine Submodule.mem_map.mpr ⟨v i, ?_, rfl⟩
      obtain ⟨a,b,c,d,e,lt,hb,hc,hd,he,wt,eq⟩ := hv i
      exact Submodule.subset_span ⟨[a,b,c,d,e], ⟨a, [b,c,d,e], rfl,
        by omega, by simp [hb,hc,hd,he]⟩, by simp [w]; omega, by simp, eq⟩
    have h := Submodule.rank_mono sub
    rwa [rank_span independent, Cardinal.mk_congr (Equiv.ofInjective _ independent.injective).symm,
      Cardinal.mk_fin] at h

end OMA.R_oeis_a019450_R1
