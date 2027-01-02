import OMAStatements.S_mo_209974_c3
import Mathlib

/-!
Repeated differentiation and integration give the binomial coefficients.
Summing in the prescribed order therefore replaces t by t + s in a
geometric series. Multiplication by the nonzero scale recovers necessity.
-/

open OMA.S_mo_209974_c3 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209974_c3.main := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun τ t hτ _ ht => ?_, fun M p hp => ?_⟩
  · simpa [Γ] using hasSum_geometric_of_norm_lt_one hz
  · exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hz.symm)
  · let seq := fun (x : ℂ) (k : ℕ) => (x / τ) ^ k * τ⁻¹
    have geom (x : ℂ) (hx : ‖x / τ‖ < 1) : HasSum (seq x) (τ - x)⁻¹ := by
      have e : (1 - x / τ)⁻¹ * τ⁻¹ = (τ - x)⁻¹ := by
        rw [← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hτ]
      rw [← e]
      exact (hasSum_geometric_of_norm_lt_one hx).mul_right _
    have ds (u : Coeff) (v : ℂ) (hu : ∀ m : ℕ, m ≠ 0 → ∀ k, u m k = 0) :
        DoubleSum u v ↔ HasSum (u 0) v := by
      constructor
      · rintro ⟨r, hr, h⟩
        have h0 : ∀ m, m ≠ 0 → r m = 0 := by
          intro m hm
          exact (hr m).unique (by simp [funext (hu m hm)])
        rw [h.unique (hasSum_single 0 h0)]
        exact hr 0
      · intro hv
        refine ⟨fun m => if m = 0 then v else 0, ?_, hasSum_ite_eq 0 v⟩
        intro m
        by_cases hm : m = 0
        · simpa [hm] using hv
        · simp [hm, funext (hu m hm)]
    refine ⟨fun _ _ => analyticAt_const, ?_, ?_, ?_, ?_⟩
    · intro s
      unfold InputSum
      rw [ds _ _ (by intro m hm k; simp [evaluate, termA, termB, row, hm])]
      convert! geom t ht using 1
      funext k
      simp [evaluate, termA, termB, row, seq, pow_succ, div_eq_mul_inv]
      ring
    · intro s v
      have van (u : Term) (hu : u.c = 0) (n : ℕ) : (alpha^[n] u).c = 0 := by
        induction n with
        | zero => exact hu
        | succ n ih => simp [Function.iterate_succ_apply', alpha, ih]
      have act (u : ℕ → ℕ → Term) (r : Coeff)
          (hr : ∀ m k, HasSum (fun n => evaluate (alpha^[n] (u m k)) t s) (r m k))
          (w : ℂ) : ActionSum (fun _ => 1) u t s w ↔ DoubleSum r w := by
        simp only [ActionSum, one_mul]
        constructor
        · rintro ⟨a, ha, hw⟩
          have e : a = r := funext fun m => funext fun k => (ha m k).unique (hr m k)
          exact e ▸ hw
        · exact fun hw => ⟨r, hr, hw⟩
      have hb (m k : ℕ) :
          HasSum (fun n => evaluate (alpha^[n] (termB 0 τ m k)) t s) 0 := by
        simp [evaluate, van (termB 0 τ m k) (by simp [termB])]
      let r : Coeff := fun m k => if m = 0 then seq (t + s) k else 0
      have ha (m k : ℕ) :
          HasSum (fun n => evaluate (alpha^[n] (termA row τ m k)) t s) (r m k) := by
        by_cases hm : m = 0
        · subst m
          have it (n : ℕ) : alpha^[n] (termA row τ 0 k) =
              ⟨(k.choose n : ℂ) / τ ^ (k + 1), (k : ℤ) - n, n⟩ := by
            induction n with
            | zero => simp [termA, row]
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih]
              simp only [alpha, Int.cast_sub, Int.cast_natCast, Nat.cast_succ, Term.mk.injEq]
              refine ⟨?_, by ring, trivial⟩
              by_cases hn : n ≤ k
              · have hc := congrArg (Nat.cast : ℕ → ℂ) (Nat.choose_succ_right_eq k n)
                rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_succ] at hc
                rw [div_eq_iff (by exact_mod_cast Nat.succ_ne_zero n : (n : ℂ) + 1 ≠ 0)]
                linear_combination - (τ ^ (k + 1))⁻¹ * hc
              · simp [Nat.choose_eq_zero_of_lt (show k < n by omega),
                  Nat.choose_eq_zero_of_lt (show k < n + 1 by omega)]
          simp only [it, evaluate]
          have e : r 0 k = ∑ n ∈ Finset.range (k + 1),
              (k.choose n : ℂ) / τ ^ (k + 1) * t ^ ((k : ℤ) - n) * s ^ n := by
            simp only [r, if_true, seq, div_pow, add_comm t s, add_pow, Finset.sum_div,
              Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro n hn
            have hnk : n ≤ k := by simpa using Finset.mem_range.mp hn
            rw [← Nat.cast_sub hnk, zpow_natCast, pow_succ τ]
            simp only [div_eq_mul_inv, mul_inv]
            ring
          rw [e]
          apply hasSum_sum_of_ne_finset_zero
          intro n hn
          simp [Nat.choose_eq_zero_of_lt (show k < n by simp at hn; omega)]
        · simp [evaluate, van (termA row τ m k) (by simp [termA, row, hm]), r, hm]
      have ea (w : ℂ) : ActionSum (fun _ => 1) (termA row τ) t s w ↔
          HasSum (seq (t + s)) w := by
        rw [act _ r ha, ds _ _ (by intro m hm k; simp [r, hm])]
        rfl
      have eb (w : ℂ) : ActionSum (fun _ => 1) (termB 0 τ) t s w ↔ w = 0 := by
        rw [act _ 0 hb, ds _ _ (by intros; rfl)]
        exact ⟨fun h => h.unique hasSum_zero, fun h => h.symm ▸ hasSum_zero⟩
      simp only [GammaSum, ea, eb]
      have e : continuation τ t s = (τ - (t + s))⁻¹ := by
        unfold continuation
        rw [sub_sub]
      rw [e]
      constructor
      · rintro ⟨a, b, h, rfl, rfl⟩
        have hs := h.mul_right τ
        have hx : ‖(t + s) / τ‖ < 1 := by
          apply summable_geometric_iff_norm_lt_one.mp
          simpa [seq, mul_assoc, hτ] using hs.summable
        exact ⟨hx, by rw [add_zero]; exact h.unique (geom _ hx)⟩
      · rintro ⟨hx, rfl⟩
        exact ⟨_, 0, geom _ hx, rfl, add_zero _⟩
    · intro s hs
      exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr hs.symm)
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h : s ≠ τ - t := hs
      unfold continuation
      rw [← neg_sub (τ - t) s, neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h.symm)]
  · obtain ⟨t, ht⟩ := exists_gt (max M p)
    obtain ⟨hm, hpt⟩ := max_lt_iff.mp ht
    have ht0 := hp.trans hpt
    refine ⟨t + p, t, by linarith, hm, by positivity, ht0, by ring, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
      linarith
    · rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
        Real.norm_of_nonneg ht0.le, div_lt_one ht0]
      exact hpt
