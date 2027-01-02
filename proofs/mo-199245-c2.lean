import OMAStatements.S_mo_199245_c2

/-!
# Proof for `mo-199245-c2`

Proves all four conjuncts of `OMA.S_mo_199245_c2.main`:
1. Boundedness of `{p : ℂ × ℂ | f^[n] p = p}` for every `n >= 1`:
   - On a periodic orbit (finitely many points) any real function attains its
     maximum.
   - A periodic point cannot have `‖x‖ >= 4` and `‖y‖ >= 4`, since there
     `min ‖x‖ ‖y‖` strictly increases under `f`.
   - Every periodic orbit meets the closed ball of radius `18`: otherwise the
     orbit point of largest norm leads after two steps to a point with
     `‖x‖ >= 4` and `‖y‖ >= 4`.
   - So all points of period `n` lie in the images of that compact ball under
     the first `n` iterates of `f`.
2. For `g(x, y) = (x y - 2, y^2 - 2)` and `y = 2 cos(2 pi k / 7)` (`k = 1, 2, 3`),
   `y^3 + y^2 - 2 y - 1 = 0`, which gives `g^[3] (x, y) = (x, y)` for all
   `x : ℂ`.
3. Hence the first coordinate on `{p | g^[3] p = p}` is arbitrary, so that set
   is unbounded.
4. Fixed points of `f` are `(2, 2)` and `(-1, -1)` by factoring
   `(y - 2) * (y + 1) * (y + 1) = 0`.

Source: https://mathoverflow.net/questions/199245
Credit: @yhay81
-/

namespace OMA.P_mo_199245_c2

open OMA.S_mo_199245_c2

private lemma grow (p : ℂ × ℂ) :
    |‖p.2‖ ^ 2 - 2| ≤ ‖(f p).1‖ ∧ ‖p.1‖ * ‖p.2‖ - 2 ≤ ‖(f p).2‖ :=
  ⟨by rw [← norm_pow]; simpa [f, -norm_pow] using abs_norm_sub_norm_le (p.2 ^ 2) 2,
    by simpa [f] using norm_sub_norm_le (p.1 * p.2) 2⟩

private lemma top {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p) (φ : ℂ × ℂ → ℝ) :
    ∃ k, ∀ j, φ (f^[j] p) ≤ φ (f^[k] p) := by
  obtain ⟨k, -, hk⟩ := (Finset.range n).exists_max_image (fun k => φ (f^[k] p)) ⟨0, Finset.mem_range.2 hn⟩
  exact ⟨k, fun j => Function.IsPeriodicPt.iterate_mod_apply hp j ▸ hk _ (Finset.mem_range.2 (Nat.mod_lt _ hn))⟩

private lemma escape {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p)
    (h1 : 4 ≤ ‖p.1‖) (h2 : 4 ≤ ‖p.2‖) : False := by
  obtain ⟨k, hk⟩ := top hn hp fun q => min ‖q.1‖ ‖q.2‖
  have m := (le_min h1 h2).trans (hk 0)
  have h := hk (k + 1)
  rw [Function.iterate_succ_apply'] at h
  have a := (le_abs_self _).trans (grow (f^[k] p)).1
  have b := (grow (f^[k] p)).2
  have c := m.trans (min_le_left _ _)
  have d := m.trans (min_le_right _ _)
  have := min_le_right ‖(f^[k] p).1‖ ‖(f^[k] p).2‖
  exact h.not_gt (lt_min (by nlinarith) (by nlinarith))

private lemma small {n : ℕ} (hn : 1 ≤ n) {p : ℂ × ℂ} (hp : f^[n] p = p) : ∃ k, ‖f^[k] p‖ ≤ 18 := by
  by_contra! h
  obtain ⟨k, hk⟩ := top hn hp (‖·‖)
  have a := h k
  have b := h (k + 1)
  have c := hk (k + 1)
  have d := hk (k + 2)
  have per := (Function.IsPeriodicPt.apply_iterate hp k).apply.apply
  simp only [Function.iterate_succ_apply'] at b c d
  set q := f^[k] p
  have e := (abs_le.1 (grow q).1)
  have g1 := (grow q).2
  have e' := (le_abs_self _).trans (grow (f q)).1
  replace c := (max_le_iff.1 c).1
  replace d := (max_le_iff.1 d).1
  rcases max_cases ‖q.1‖ ‖q.2‖ with ⟨m, -⟩ | ⟨m, -⟩ <;> rw [Prod.norm_def q, m] at a c d
  · have hy : ‖q.2‖ ≤ 1 / 2 := by
      by_contra! hy
      have : ‖q.1‖ / 2 - 2 ≤ ‖(f q).2‖ := by nlinarith
      nlinarith
    have hx : ‖(f q).1‖ ≤ ‖q.2‖ ^ 2 + 2 := by rw [← norm_pow]; simpa [f, -norm_pow] using norm_sub_le (q.2 ^ 2) 2
    have hy' : 18 < ‖(f q).2‖ := (lt_max_iff.1 b).resolve_left (by nlinarith [norm_nonneg q.2])
    have : 7 / 4 ≤ ‖(f q).1‖ := by nlinarith [norm_nonneg q.2]
    exact escape hn per (by nlinarith) (by nlinarith [(grow (f q)).2])
  · nlinarith

private lemma g3 (x y : ℂ) (hy : y ^ 3 + y ^ 2 - 2 * y - 1 = 0) : g^[3] (x, y) = (x, y) := by
  refine Prod.ext ?_ ?_ <;> simp [g, Function.iterate_succ_apply] <;> grind

private lemma cubic (k : ℕ) (hk : k ∈ ({1, 2, 3} : Set ℕ)) (θ : ℝ) (hθ : θ = 2 * Real.pi * k / 7) :
    (2 * θ.cos) ^ 3 + (2 * θ.cos) ^ 2 - 2 * (2 * θ.cos) - 1 = 0 := by
  obtain ⟨h1, h3⟩ : (1 : ℝ) ≤ k ∧ (k : ℝ) ≤ 3 := by rcases hk with rfl | rfl | rfl <;> norm_num
  have hne : θ.cos < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (show θ ≤ Real.pi by nlinarith [Real.pi_pos])
      (show 0 < θ by rw [hθ]; positivity)
  have h : (2 * (2 * θ)).cos = (3 * θ).cos := by
    rw [← Real.cos_nat_mul_two_pi_sub (3 * θ) k, hθ]; ring_nf
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_three_mul] at h
  refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hne.ne)
  linear_combination h

end OMA.P_mo_199245_c2

open OMA.P_mo_199245_c2 OMA.S_mo_199245_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_199245_c2.main :=
by
  have g3' x k (hk : k ∈ ({1, 2, 3} : Set ℕ)) :=
    g3 x (2 * Real.cos (2 * Real.pi * k / 7)) (mod_cast cubic k hk _ rfl)
  refine ⟨fun n hn => ?_, g3', fun h => NormedSpace.unbounded_univ ℂ ℂ
    (h.image_fst.subset fun x _ => ⟨_, g3' x 1 (by simp), rfl⟩), fun x y =>
    ⟨fun ⟨h1, h2⟩ => ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num⟩⟩
  · have hf : Continuous f := by unfold f; fun_prop
    refine (isCompact_iUnion fun m : Fin (n + 1) => (isCompact_closedBall (0 : ℂ × ℂ) 18).image
      (hf.iterate m)).isBounded.subset fun p (hp : f^[n] p = p) => ?_
    obtain ⟨k, hk⟩ := small hn hp
    refine Set.mem_iUnion.2 ⟨⟨n - k % n, by omega⟩, _, mem_closedBall_zero_iff.2 hk, ?_⟩
    rw [← Function.IsPeriodicPt.iterate_mod_apply hp k, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt _ hn).le]
    exact hp
  · have : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h2 + y * h1
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg] at this
    obtain rfl | rfl := this <;> subst h1 <;> norm_num
