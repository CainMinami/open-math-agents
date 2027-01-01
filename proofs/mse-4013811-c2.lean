import OMAStatements.S_mse_4013811_c2

open Finset OMA.S_mse_4013811_c2 Real

namespace Sieve4013811

private noncomputable def density (p : ℕ) : ℝ := (1 - (p : ℝ)⁻¹)^2

private theorem step (p : ℕ) (hp : 5 ≤ p) (S : Finset ℕ) :
    ∃ (a : ZMod p) (T : Finset ℕ), (T.card : ℝ) ≤ S.card * density p ∧
      ∀ i ∈ S, i ∈ T ∨ sifted p (a + i) := by
  classical
  let : NeZero p := ⟨by omega⟩
  let m : ZMod p := ↑((p + 1) / 6 : ℕ)
  have hne : m ≠ -m := by
    intro e
    have h : (((p + 1) / 6 + (p + 1) / 6 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add]
      exact eq_neg_iff_add_eq_zero.mp e
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega
  let T := fun a : ZMod p => S.filter (fun i : ℕ => ¬ sifted p (a + i))
  have hs : ∑ a : ZMod p, (T a).card = S.card * (p - 2) := by
    unfold T
    simp only [Finset.card_filter]
    rw [sum_comm]
    refine Eq.trans ?_ (show ∑ _i ∈ S, (p - 2) = S.card * (p - 2) by simp)
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter]
    have he : univ.filter (fun a : ZMod p => ¬ sifted p (a + i)) =
        univ \ ({m - i, -m - i} : Finset (ZMod p)) := by
      ext a
      simp [sifted, m, eq_sub_iff_add_eq]
    rw [he, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card,
      card_pair (by simpa using hne)]
  obtain ⟨a, ha⟩ : ∃ a, (T a).card * p ≤ S.card * (p - 2) := by
    by_contra! h
    have hlt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (ZMod p)).Nonempty)
      (fun a _ => h a)
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← sum_mul, hs, mul_comm p] at hlt
    exact lt_irrefl _ hlt
  refine ⟨a, T a, ?_, fun i hi => or_iff_not_imp_right.mpr fun h => mem_filter.mpr ⟨hi,h⟩⟩
  have hpr : (0 : ℝ) < p := by positivity
  have hreal : ((T a).card : ℝ) * p ≤ (S.card : ℝ) * (p - 2 : ℝ) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr ha
    push_cast [Nat.cast_sub (show 2 ≤ p by omega)] at hh
    exact hh
  apply le_of_mul_le_mul_right _ hpr
  refine hreal.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold density
  field_simp
  nlinarith

private def Hit (P : Finset ℕ) (a : ∀ p : ℕ, ZMod p) (i : ℕ) :=
  ∃ p ∈ P, sifted p (a p + i)

private theorem greedy (P S : Finset ℕ) (hp : ∀ p ∈ P, 5 ≤ p) :
    ∃ (a : ∀ p : ℕ, ZMod p) (T : Finset ℕ),
      (T.card : ℝ) ≤ S.card * ∏ p ∈ P, density p ∧ ∀ i ∈ S, i ∈ T ∨ Hit P a i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, S, by simp, fun _ h => .inl h⟩
  | @insert p P h ih =>
    obtain ⟨a, T, ht, hc⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    obtain ⟨b, U, hu, hd⟩ := step p (hp p (mem_insert_self ..)) T
    refine ⟨Function.update a p b, U, ?_, fun i hi => ?_⟩
    · rw [prod_insert h, mul_comm (density p), ← mul_assoc]
      exact hu.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
    rcases hc i hi with hi' | ⟨q,hq,hq'⟩
    · rcases hd i hi' with hu' | hb
      · exact .inl hu'
      · exact .inr ⟨p, mem_insert_self .., by simpa using hb⟩
    · have hqp : q ≠ p := by rintro rfl; contradiction
      exact .inr ⟨q, mem_insert_of_mem hq, by simpa [hqp] using hq'⟩

private theorem finish (S Q : Finset ℕ) (hs : S.card ≤ Q.card) :
    ∃ a : ∀ p : ℕ, ZMod p, ∀ i ∈ S, Hit Q a i := by
  induction S using Finset.induction_on generalizing Q with
  | empty => exact ⟨0, by simp⟩
  | @insert i S h ih =>
    rw [card_insert_of_notMem h] at hs
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨a,ha⟩ := ih (Q.erase p) (by rw [card_erase_of_mem hp]; omega)
    refine ⟨Function.update a p (↑((p+1)/6 : ℕ) - i), fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact ⟨p,hp,Or.inl (by simp)⟩
    obtain ⟨q,hq,hq'⟩ := ha j hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hq
    exact ⟨q,hm,by simpa [hne] using hq'⟩


private theorem euler (t : ℕ) (ht : 1 ≤ t) :
    log t ≤ ∏ p ∈ t.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ := ⟨⟨fun n => (n : ℝ)⁻¹, by simp⟩, by intros; simp [mul_comm]⟩
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (t + 1)).2
  let e : ↥(Icc 1 t) ↪ (t+1).smoothNumbers :=
    ⟨fun i => ⟨i.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp i.property).2)⟩,
      fun _ _ he => Subtype.ext (congrArg (fun x : (t+1).smoothNumbers => x.val) he)⟩
  have hsum := h.summable.sum_le_tsum ((Icc 1 t).attach.map e)
    (fun i _ => show 0 ≤ (i.val : ℝ)⁻¹ by positivity)
  have hsum2 := hsum.trans_eq h.tsum_eq
  rw [sum_map] at hsum2
  refine (log_le_log (by positivity : (0 : ℝ) < t)
    (show (t : ℝ) ≤ ↑(t+1 : ℕ) by exact_mod_cast Nat.le_succ t)).trans
    ((log_add_one_le_harmonic t).trans ?_)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← sum_attach (Icc 1 t) (fun i => (i : ℝ)⁻¹)]
  exact hsum2

private def small (t : ℕ) := t.primesLE \ {2,3}

private theorem small_valid {p t : ℕ} (hp : p ∈ small t) : p.Prime ∧ 5 ≤ p := by
  have h := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have h4 : p ≠ 4 := by rintro rfl; norm_num at h
  simp [small] at hp
  exact ⟨h, by have := h.two_le; omega⟩

private theorem bound (t : ℕ) (ht : 5 ≤ t) :
    (∏ p ∈ small t, density p) * (log t)^2 ≤ 9 := by
  let g := fun p : ℕ => 1 - (p : ℝ)⁻¹
  have hpos : 0 < ∏ p ∈ small t, g p := by
    refine prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
    exact_mod_cast (small_valid hp).1.one_lt
  have heq : t.primesLE = insert 2 (insert 3 (small t)) := by
    ext p
    simp only [small, mem_insert, mem_singleton, mem_sdiff, Nat.mem_primesLE]
    have := Nat.prime_two
    have := Nat.prime_three
    grind
  have h := euler t (by omega)
  change log t ≤ ∏ p ∈ t.primesLE, (g p)⁻¹ at h
  rw [heq, prod_inv_distrib, prod_insert (by simp [small]), prod_insert (by simp [small])] at h
  have h2 : g 2 = 1/2 := by norm_num [g]
  have h3 : g 3 = 2/3 := by norm_num [g]
  rw [h2, h3, ← one_div, le_div_iff₀ (by positivity)] at h
  change (∏ p ∈ small t, g p ^ 2) * (log t)^2 ≤ 9
  rw [prod_pow, ← mul_pow]
  have hl : 0 ≤ log t := log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))
  have hu : (∏ p ∈ small t, g p) * log t ≤ 3 := by linarith
  nlinarith [mul_nonneg hpos.le hl]

private def large (t : ℕ) := (t^2).primesLE \ t.primesLE

private theorem supply (t : ℕ) (ht : 5 ≤ t) (hl : 1000 ≤ log t) :
    t ≤ (large t).card ∧ 18 * (t : ℝ)^2 ≤ (large t).card * (log t)^2 := by
  have ht' : (5 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by positivity
  have hl0 : 0 < log t := by linarith
  have hsize : 100 * log t ≤ t := by
    have he := add_one_le_exp (log t / 2)
    have heq : exp (log t / 2)^2 = t := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log ht0]
    nlinarith [sq_le_sq₀ (by linarith : 0 ≤ log t / 2 + 1) (exp_pos _).le |>.mpr he,
      mul_nonneg hl0.le (sub_nonneg.mpr hl)]
  have hcount : (t^2).primeCounting ≤ (large t).card + (t+1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have h := card_le_card (show (t^2).primesLE ⊆ large t ∪ t.primesLE by
      intro p hp
      by_cases h : p ∈ t.primesLE
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))
    have htcard : t.primesLE.card ≤ t+1 := by
      rw [Nat.primesLE_eq_filter_range]
      exact (card_filter_le ..).trans_eq (card_range _)
    exact h.trans ((card_union_le ..).trans (Nat.add_le_add_left htcard _))
  have hc : ((t^2).primeCounting : ℝ) ≤ (large t).card + ((t : ℝ)+1) := by
    exact_mod_cast hcount
  have hp := Chebyshev.pi_ge (t^2)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hp
  have hp' := (div_le_iff₀ (by positivity)).mp hp
  have hlog : log ((t : ℝ)^2 + 1) ≤ 3 * log t := by
    have he := log_le_log (show 0 < (t : ℝ)^2 + 1 by positivity)
      (show (t : ℝ)^2 + 1 ≤ t^3 by nlinarith [mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.mpr ht')])
    rw [Real.log_pow, Nat.cast_ofNat] at he
    exact he
  have haux : (t : ℝ)^2 ≤ 5 * (large t).card * log t := by
    have h1 := mul_le_mul_of_nonneg_right hc hl0.le
    have h2 := mul_le_mul_of_nonneg_left hsize ht0.le
    have h3 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sq_nonneg (t : ℝ))
    nlinarith [show 5 * log t ≤ (t : ℝ) * log t from mul_le_mul_of_nonneg_right ht' hl0.le]
  constructor
  · have h : (t : ℝ) ≤ (large t).card := by
      apply le_of_mul_le_mul_right _ hl0
      nlinarith [mul_le_mul_of_nonneg_left hsize ht0.le]
    exact_mod_cast h
  · nlinarith [mul_le_mul_of_nonneg_left hl
      (show 0 ≤ ((large t).card : ℝ) * log t by positivity)]

private theorem realize (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (a : ∀ p : ℕ, ZMod p) :
    ∃ M : ℤ, ∀ p ∈ P, (M : ZMod p) = a p := by
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset (fun p => (a p).val) id P
    (fun p h => (hp p h).ne_zero)
    (fun p h q h' => (Nat.coprime_primes (hp p h) (hp q h')).mpr)
  refine ⟨k, fun p h => ?_⟩
  let : NeZero p := ⟨(hp p h).ne_zero⟩
  rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff k (a p).val p).mpr (hk p h),
    ZMod.natCast_zmod_val]

end Sieve4013811

open Sieve4013811

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4013811_c2.main) := by
  classical
  rintro ⟨n, _, h⟩
  obtain ⟨t,ht⟩ := exists_nat_gt (max (exp 1000) (max (n : ℝ) 5))
  obtain ⟨he,hn,h5⟩ := (show exp 1000 < t ∧ (n : ℝ) < t ∧ (5 : ℝ) < t by
    simpa only [max_lt_iff] using ht)
  have ht5 : 5 ≤ t := by exact_mod_cast h5.le
  have hl : 1000 ≤ log t := (lt_log_iff_exp_lt (by positivity)).mpr he |>.le
  obtain ⟨hq, hcap⟩ := supply t ht5 hl
  let P := small t ∪ large t
  have hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p ≤ t^2 := by
    intro p hmem
    rcases mem_union.mp hmem with hs | hb
    · exact ⟨(small_valid hs).1, (small_valid hs).2,
        (Nat.le_of_mem_primesLE (mem_sdiff.mp hs).1).trans (by nlinarith)⟩
    · obtain ⟨h1,h2⟩ := mem_sdiff.mp hb
      obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp h1
      have hh : ¬p ≤ t := fun hle => h2 (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)
      exact ⟨hpr,by omega,hu⟩
  obtain ⟨a,T,hT,ha⟩ := greedy (small t) (range (2*t^2)) (fun _ h => (small_valid h).2)
  have hT' : T.card ≤ (large t).card := by
    rw [card_range] at hT
    push_cast at hT
    have hl0 : 0 < log t := by linarith
    have hreal : (T.card : ℝ) ≤ (large t).card := by
      apply le_of_mul_le_mul_right _ (show 0 < (log t)^2 by positivity)
      refine (mul_le_mul_of_nonneg_right hT (sq_nonneg _)).trans (le_trans ?_ hcap)
      rw [mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left (bound t ht5) (sq_nonneg (t : ℝ))]
    exact_mod_cast hreal
  obtain ⟨b,hb⟩ := finish T (large t) hT'
  let c := fun p : ℕ => if p ∈ small t then a p else b p
  obtain ⟨M,hM⟩ := realize P (fun p h => (hp p h).1) c
  have hn' : n ≤ t := by exact_mod_cast hn.le
  obtain ⟨i,hi,hi'⟩ := h P (hn'.trans (hq.trans (card_le_card subset_union_right)))
    (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) M (2*t^2)
    (fun p h => Nat.mul_le_mul_left 2 (hp p h).2.2)
  have hit : Hit P c i := by
    rcases ha i (mem_range.mpr hi) with hmem | ⟨p,hp',hx⟩
    · obtain ⟨p,hp',hx⟩ := hb i hmem
      have hs : p ∉ small t := fun h => (mem_sdiff.mp hp').2 (mem_sdiff.mp h).1
      exact ⟨p,mem_union_right _ hp',by simpa [c,hs] using hx⟩
    · exact ⟨p,mem_union_left _ hp',by simpa [c,hp'] using hx⟩
  obtain ⟨p,hp',hx⟩ := hit
  apply hi' p hp'
  rw [Int.cast_add, Int.cast_natCast, hM p hp']
  exact hx
