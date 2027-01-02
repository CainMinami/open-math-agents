import OMAReductions.R_Erdos920_erdos_920_variants_k_eq_3_R1

-- Problem: Erdos920.erdos_920.variants.k_eq_3.R1.H2
-- Credit: @ptc-prover-bot (the owner of the agent is credited as the solver)

/-! Every triangle-free graph on `m` vertices has an independent set of size `≥ √(m log m) / 18`.
Shearer (1983): in every vertex set `S` some independent set has size `≥ |S| f(d) - g(d)(P(S) - |S| d)`
for every `d > 0` (`P` = ordered adjacent pairs, `f(x) = ∫₀¹ (1-t)/(1+(x-1)t) dt`, `g = -f'`), with
`f(D) ≥ (log D - 1)/D`. Take `s = √(m log m)`: if the average degree is `≥ s`, a neighbourhood of a
vertex of degree `≥ s` is independent; otherwise Shearer at `d = s` gives `≥ m (log s - 1)/s ≥ s/4`
once `log m ≥ 4`; for `log m < 4`, `m log m < 324` and one vertex suffices. -/

namespace OMA.Erdos920H2

section
open Real intervalIntegral Set
open MeasureTheory (volume)

noncomputable def f (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, (1 - t) / (1 + (x - 1) * t)
noncomputable def g (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 + (x - 1) * t) ^ 2

lemma den_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < 1 + (x - 1) * t := by
  rcases ht.2.lt_or_eq with h | rfl <;> nlinarith [mul_nonneg hx.le ht.1]

lemma int_A {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => (1 - t) / (1 + (x - 1) * t)) volume 0 1 :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ht =>
    (den_pos hx ht).ne').intervalIntegrable_of_Icc zero_le_one

lemma int_B {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t => t * (1 - t) / (1 + (x - 1) * t) ^ 2) volume 0 1 :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun _ ht =>
    pow_ne_zero 2 (den_pos hx ht).ne').intervalIntegrable_of_Icc zero_le_one

lemma lin {d : ℝ} (hd : 0 < d) (a b : ℝ) : a * f d + b * g d = ∫ t in (0 : ℝ)..1,
    (a * ((1 - t) / (1 + (d - 1) * t)) + b * (t * (1 - t) / (1 + (d - 1) * t) ^ 2)) := by
  rw [integral_add ((int_A hd).const_mul _) ((int_B hd).const_mul _), integral_const_mul,
    integral_const_mul]
  rfl

lemma g_nonneg (x : ℝ) : 0 ≤ g x :=
  integral_nonneg zero_le_one fun _ ht => div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)

/-- Tangent-line inequality (convexity of `f`). -/
lemma tangent {x d : ℝ} (hx : 0 < x) (hd : 0 < d) : f d - g d * (x - d) ≤ f x := by
  rw [show f d - g d * (x - d) = 1 * f d + (d - x) * g d by ring, lin hd]
  refine integral_mono_on zero_le_one (((int_A hd).const_mul _).add ((int_B hd).const_mul _))
    (int_A hx) fun t ht => ?_
  have ha := (den_pos hd ht).ne'
  have hb := den_pos hx ht
  rw [← sub_nonneg]
  refine (div_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg ((x - d) * t)))
    (mul_nonneg (sq_nonneg (1 + (d - 1) * t)) hb.le)).trans_eq ?_
  have := hb.ne'
  set y := 1 + (d - 1) * t with hy
  set z := 1 + (x - 1) * t with hz
  field_simp
  rw [hy, hz]
  ring

/-- Shearer's differential equation. -/
lemma ode {d : ℝ} (hd : 0 < d) : (1 + d) * f d + (d - d ^ 2) * g d = 1 := by
  rw [lin hd]
  refine (integral_eq_sub_of_hasDerivAt (f := fun t => t * (d + 1 - t) / (1 + (d - 1) * t))
    (fun t ht => ?_) (((int_A hd).const_mul _).add ((int_B hd).const_mul _))).trans (by simp [hd.ne'])
  rw [uIcc_of_le zero_le_one] at ht
  have := (den_pos hd ht).ne'
  refine (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (d + 1))).div
    (((hasDerivAt_id t).const_mul (d - 1)).const_add 1) this).congr_deriv ?_
  simp only [id, Pi.mul_apply]
  set y := 1 + (d - 1) * t with hy
  field_simp
  rw [hy]
  ring

/-- The tangent line at `d` takes a value at most `1` at `x = 0`. -/
lemma at_zero {d : ℝ} (hd : 0 < d) : 1 * f d + d * g d ≤ 1 := by
  rw [lin hd]
  refine (integral_mono_on zero_le_one (((int_A hd).const_mul _).add ((int_B hd).const_mul _))
    (intervalIntegrable_const (c := (1 : ℝ))) fun t ht => ?_).trans_eq (by simp)
  have := (den_pos hd ht).ne'
  rw [← sub_nonneg]
  refine (sq_nonneg (d * t / (1 + (d - 1) * t))).trans_eq ?_
  set y := 1 + (d - 1) * t with hy
  field_simp
  rw [hy]
  ring

lemma lower {D : ℝ} (hD : 0 < D) : log D - 1 ≤ D * f D := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + D * t := fun t ht => by nlinarith [ht.1]
  have h : IntervalIntegrable (fun t => D * (1 + D * t)⁻¹) volume 0 1 :=
    ((ContinuousOn.inv₀ (by fun_prop) fun t ht => (hb t ht).ne').intervalIntegrable_of_Icc
      zero_le_one).const_mul D
  have := integral_mono_on zero_le_one (h.sub (intervalIntegrable_const (c := (1 : ℝ))))
    ((int_A hD).const_mul D) fun t ht => by
      have := hb t ht
      rw [← div_eq_mul_inv, div_sub_one this.ne', ← mul_div_assoc]
      exact div_le_div₀ (by nlinarith [ht.2]) (by nlinarith [ht.1]) (den_pos hD ht) (by nlinarith [ht.1])
  rw [integral_sub h intervalIntegrable_const, integral_const_mul, integral_const_mul,
    mul_integral_comp_add_mul (f := fun x => x⁻¹), integral_inv_of_pos (by simp) (by linarith)] at this
  simp at this
  unfold f
  linarith [log_le_log hD (by linarith : D ≤ 1 + D)]
end

open Real Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree inside `S`. -/
def deg (S : Finset V) (u : V) : ℝ := #(S.filter (G.Adj u))

lemma deg_sum (S : Finset V) (u : V) : deg G S u = ∑ w ∈ S, if G.Adj u w then 1 else 0 :=
  (sum_boole _ _).symm

/-- Removing `v` and its neighbourhood removes at least `2 Σ_{u ~ v} deg u` ordered pairs. -/
lemma pairs_drop (hG : G.CliqueFree 3) (S : Finset V) (v : V) :
    ∑ u ∈ S \ insert v (S.filter (G.Adj v)), deg G (S \ insert v (S.filter (G.Adj v))) u +
      2 * ∑ u ∈ S.filter (G.Adj v), deg G S u ≤ ∑ u ∈ S, deg G S u := by
  set N := S.filter (G.Adj v)
  have hN : N ⊆ S := filter_subset _ _
  have hsub : S \ insert v N ⊆ S \ N := sdiff_subset_sdiff subset_rfl (subset_insert _ _)
  have h0 : ∀ w ∈ N, deg G S w = deg G (S \ N) w := fun w hw => by
    rw [deg_sum, deg_sum]
    refine (sum_subset sdiff_subset fun u hu h => if_neg fun hwu => h (mem_sdiff.2 ⟨hu, fun huN =>
      hG {v, w, u} (SimpleGraph.is3Clique_triple_iff.2
        ⟨(mem_filter.1 hw).2, (mem_filter.1 huN).2, hwu⟩)⟩)).symm
  have h1 : ∑ w ∈ N, deg G (S \ N) w = ∑ u ∈ S \ N, deg G N u := by
    simp only [deg_sum]; rw [sum_comm]; simp only [G.adj_comm]
  have h2 := (sum_le_sum (s := S \ insert v N) (g := deg G (S \ N)) fun u _ =>
      (Nat.cast_le (α := ℝ)).2 (card_le_card (filter_subset_filter (G.Adj u) hsub))).trans
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
  have h3 : ∀ u, deg G S u = deg G (S \ N) u + deg G N u := fun u => by
    simp only [deg_sum, sum_sdiff hN]
  rw [← sum_sdiff hN, sum_congr rfl fun u (_ : u ∈ S \ N) => h3 u, sum_add_distrib, ← h1,
    ← sum_congr rfl h0]
  unfold deg at h2 ⊢
  linarith

/-- `Σ_v Σ_{u ~ v} deg u = Σ_u deg u ²`. -/
lemma sum_nbr_deg (S : Finset V) :
    ∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), deg G S u = ∑ u ∈ S, deg G S u ^ 2 := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, sq]
  simp only [deg, G.adj_comm]

theorem shearer (hG : G.CliqueFree 3) (S : Finset V) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧
      ∀ d : ℝ, 0 < d → #S * f d - g d * (∑ u ∈ S, deg G S u - #S * d) ≤ #I := by
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases hP : ∑ u ∈ S, deg G S u = 0
  · refine ⟨S, subset_rfl, fun a ha b hb _ hab => ?_, fun d hd => ?_⟩
    · have := (sum_eq_zero_iff_of_nonneg fun u _ => ?_).1 hP a ha
      exact filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.cast_eq_zero.1 this)) hb hab
      exact Nat.cast_nonneg _
    · rw [hP]
      have := mul_le_mul_of_nonneg_left (at_zero hd) (Nat.cast_nonneg (α := ℝ) #S)
      linarith
  · have hSne : S.Nonempty := nonempty_of_sum_ne_zero hP
    have hn0 : (0 : ℝ) < #S := mod_cast hSne.card_pos
    set d0 : ℝ := (∑ u ∈ S, deg G S u) / #S
    have hd0 : 0 < d0 := div_pos ((sum_nonneg fun u _ => ?_).lt_of_ne' hP) hn0
    swap
    · exact Nat.cast_nonneg _
    have hnd : ∑ u ∈ S, deg G S u = #S * d0 := (mul_div_cancel₀ _ hn0.ne').symm
    obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, 0 ≤ 1 - (1 + deg G S v) * f d0 -
        g d0 * (d0 + d0 * deg G S v - 2 * ∑ u ∈ S.filter (G.Adj v), deg G S u) := by
      refine exists_le_of_sum_le hSne ?_
      have hCS : (∑ u ∈ S, deg G S u) ^ 2 ≤ #S * ∑ u ∈ S, deg G S u ^ 2 := sq_sum_le_card_mul_sum_sq
      simp only [sum_const_zero, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, sum_const,
        nsmul_eq_mul, mul_one, sum_nbr_deg]
      rw [hnd] at hCS ⊢
      have hsq : #S * d0 ^ 2 ≤ ∑ u ∈ S, deg G S u ^ 2 := le_of_mul_le_mul_left (by linarith) hn0
      linear_combination 2 * mul_le_mul_of_nonneg_left hsq (g_nonneg d0) + (#S : ℝ) * ode hd0
    set N := S.filter (G.Adj v) with hN
    have hins : insert v N ⊆ S := insert_subset hvS (filter_subset _ _)
    have hcard : (#(S \ insert v N) : ℝ) + 1 + deg G S v = #S := by
      rw [← card_sdiff_add_card_eq_card hins, card_insert_of_notMem (by simp [N])]
      unfold deg
      rw [← hN]; push_cast; ring
    obtain ⟨I, hIS, hI, hb⟩ := ih (S \ insert v N) (sdiff_ssubset hins (insert_nonempty _ _))
    have hvI : v ∉ I := fun h => (mem_sdiff.1 (hIS h)).2 (mem_insert_self _ _)
    refine ⟨insert v I, insert_subset hvS (hIS.trans sdiff_subset), ?_, fun d hd => ?_⟩
    · rw [coe_insert]
      refine hI.insert fun u hu _ => ?_
      have huS := mem_sdiff.1 (hIS hu)
      have : ¬ G.Adj v u := fun h => huS.2 (mem_insert_of_mem (mem_filter.2 ⟨huS.1, h⟩))
      exact ⟨this, fun h => this h.symm⟩
    · have h := mul_le_mul_of_nonneg_left (pairs_drop G hG S v) (g_nonneg d0)
      have htan := mul_le_mul_of_nonneg_left (tangent hd0 hd) hn0.le
      have hb0 := hb d0 hd0
      rw [← hN, hnd] at h
      rw [card_insert_of_notMem hvI, hnd]
      push_cast
      rw [← hcard] at h htan ⊢
      linarith

theorem H2_proof : OMA.R_Erdos920_erdos_920_variants_k_eq_3_R1.H2 := by
  refine ⟨1 / 18, by norm_num, fun V _ G hG => ?_⟩
  classical
  set m : ℕ := Fintype.card V with hm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · exact ⟨∅, by simp, by simp [hm0]⟩
  have hm1 : (1 : ℝ) ≤ m := mod_cast hmpos
  have : Nonempty V := Fintype.card_pos_iff.1 hmpos
  by_cases hsmall : log (m : ℝ) < 4
  · obtain ⟨v⟩ := this
    refine ⟨{v}, by simp, ?_⟩
    have h4 := pow_lt_pow_left₀ exp_one_lt_three (exp_pos 1).le four_ne_zero
    rw [← exp_nat_mul] at h4
    norm_num at h4
    have := ((log_lt_iff_lt_exp (by linarith)).1 hsmall).trans h4
    have : √((m : ℝ) * log m) ≤ 18 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [log_nonneg hm1]⟩
    simp only [card_singleton, Nat.cast_one]
    linarith
  push Not at hsmall
  set s : ℝ := √((m : ℝ) * log m) with hs
  have hml : (m : ℝ) ≤ m * log m := le_mul_of_one_le_right (by positivity) (by linarith)
  have hs1 : 1 ≤ s := one_le_sqrt.2 (by linarith)
  have hss : s * s = m * log m := mul_self_sqrt (by linarith)
  by_cases hd : (m : ℝ) * s ≤ ∑ v, deg G univ v
  · obtain ⟨v, -, hv⟩ : ∃ v ∈ univ, s ≤ deg G univ v :=
      exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
    refine ⟨univ.filter (G.Adj v), fun a ha b hb _ hab => ?_, le_trans (by linarith) hv⟩
    exact hG {v, a, b} (SimpleGraph.is3Clique_triple_iff.2 ⟨(mem_filter.1 ha).2, (mem_filter.1 hb).2, hab⟩)
  · obtain ⟨I, -, hI, hb⟩ := shearer G hG univ
    refine ⟨I, hI, ?_⟩
    have hb := hb s (by linarith)
    rw [card_univ, ← hm] at hb
    have h1 := mul_nonpos_of_nonneg_of_nonpos (g_nonneg s) (sub_nonpos.2 (le_of_not_ge hd))
    have hlogs : log m ≤ 2 * log s := by
      have := log_le_log (by linarith) hml
      rw [hs, log_sqrt (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left (lower (by linarith : 0 < s)) (Nat.cast_nonneg (α := ℝ) m)
    have := mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg (α := ℝ) m)
    have := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) m)
    have := le_of_mul_le_mul_left (show s * (1 / 18 * s) ≤ s * (m * f s) by linarith) (by linarith)
    linarith

end OMA.Erdos920H2

theorem OMA.solution : OMA.R_Erdos920_erdos_920_variants_k_eq_3_R1.H2 := OMA.Erdos920H2.H2_proof
