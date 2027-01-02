import OMAStatements.S_mo_157293_c2

namespace OMA.S_mo_157293_c2
open Complex Filter
variable {G : Type} [AddCommGroup G] {h : G →+ ℝ} {f g q : G → ℂ}

omit [AddCommGroup G] in
private lemma bound (hf : L1 f) (hb : ∀ x, ‖f x * q x‖ ≤ ‖f x‖) :
    L1 (fun x => f x * q x) ∧ ‖evalQ q f‖ ≤ ∑' x, ‖f x‖ := by
  have hs : Summable (fun x => ‖f x * q x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hf
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hf)⟩

private lemma term (hq : admissible h q) (hf : cone h f) (x : G) :
    ‖f x * q x‖ ≤ ‖f x‖ := by
  rcases lt_or_ge (h x) 0 with hx | hx
  · simp [hf.2 x hx]
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hq.2.2 x hx)

private def shear (G : Type) [AddCommGroup G] : G × G ≃ G × G where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.2 + p.1, p.1)
  left_inv p := by simp
  right_inv p := by simp

private lemma productSum (hf : L1 f) (hg : L1 g) :
    L1 (conv f g) ∧ (∑' x, conv f g x) = (∑' x, f x) * ∑' x, g x := by
  have hs := (shear G).summable_iff.mpr
    (summable_mul_of_summable_norm (f := f) (g := g) hf hg)
  refine ⟨hs.prod.norm, ?_⟩
  rw [tsum_mul_tsum_of_summable_norm (f := f) (g := g) hf hg,
    ← (shear G).tsum_eq]
  exact hs.tsum_prod.symm

private lemma closedConv (hf : cone h f) (hg : cone h g) : cone h (conv f g) := by
  refine ⟨(productSum hf.1 hg.1).1, fun x hx => ?_⟩
  refine Eq.trans (b := ∑' _ : G, (0 : ℂ)) (tsum_congr ?_) (by simp)
  intro y
  rcases lt_or_ge (h y) 0 with hy | hy
  · rw [hf.2 y hy, zero_mul]
  rw [hg.2 (x-y) (by rw [map_sub]; linarith), mul_zero]

private lemma mulEval (hq : admissible h q) (hf : cone h f) (hg : cone h g) :
    evalQ q (conv f g) = evalQ q f * evalQ q g := by
  refine Eq.trans ?_ (productSum (bound hf.1 (term hq hf)).1 (bound hg.1 (term hq hg)).1).2
  apply tsum_congr
  intro x
  unfold conv
  rw [← tsum_mul_right]
  apply tsum_congr
  intro y
  have e : q x = q y * q (x-y) := by rw [← hq.2.1, add_sub_cancel]
  rw [e]
  ring

private lemma linEval (hq : admissible h q) (hf : cone h f) (hg : cone h g) (a : ℂ) :
    evalQ q (fun x => a * f x + g x) = a * evalQ q f + evalQ q g := by
  have u : Summable (fun x => f x * q x) := Summable.of_norm_bounded hf.1 (term hq hf)
  have v : Summable (fun x => g x * q x) := Summable.of_norm_bounded hg.1 (term hq hg)
  simp only [evalQ, add_mul, mul_assoc, (u.mul_left a).tsum_add v, tsum_mul_left]

private lemma expAdm (h : G →+ ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    admissible h (kernel h z) := by
  refine ⟨by simp [kernel], fun x y => ?_, fun x hx => ?_⟩
  · simp [kernel, mul_add, Complex.exp_add]
  simp [kernel, Complex.norm_exp, mul_nonneg hz hx]

private lemma analyticCone (hf : cone h f) : hardy h f := by
  let F : G → ℂ → ℂ := fun x z => f x * kernel h z x
  have hd (x : G) : Differentiable ℂ (F x) := by unfold F kernel; fun_prop
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm (F := F) hf.1
    (fun i => (hd i).differentiableOn) (isOpen_lt continuous_const continuous_re)
    (fun i z hz => term (expAdm h (le_of_lt hz)) hf i), ?_, ?_⟩
  · exact continuousOn_tsum (f := F) (fun i => (hd i).continuous.continuousOn)
      hf.1 (fun i z hz => term (expAdm h hz) hf i)
  · exact fun z hz => (bound hf.1 (term (expAdm h hz) hf)).2

private noncomputable def wave (h : G →+ ℝ) (t : ℝ) := kernel h (t * I)

private lemma unitWave (h : G →+ ℝ) (t : ℝ) (x : G) : ‖wave h t x‖ = 1 := by
  simp [wave, kernel, Complex.norm_exp]

private lemma sumWave (hf : L1 f) (h : G →+ ℝ) (t : ℝ) :
    Summable (fun x => f x * wave h t x) := by
  exact Summable.of_norm_bounded hf (fun x => by simp [unitWave])

private lemma flipWave (hi : Function.Injective h) {a b : G} (hne : b ≠ a) :
    ∃ t : ℝ, wave h t (b-a) = -1 := by
  have hn : (h (b-a) : ℂ) ≠ 0 := by
    exact_mod_cast (show h (b-a) ≠ 0 by rw [map_sub]; exact sub_ne_zero.mpr (hi.ne hne))
  refine ⟨-Real.pi / h (b-a), ?_⟩
  unfold wave kernel
  rw [ofReal_div, ofReal_neg, ← Complex.exp_pi_mul_I]
  congr 1
  field_simp

private lemma shiftWave (h : G →+ ℝ) (t u : ℝ) (x a : G) :
    wave h t (x-a) * wave h u x = wave h (t+u) x * wave h t (-a) := by
  simp only [wave, kernel, ← Complex.exp_add, map_sub, map_neg, ofReal_sub, ofReal_neg, ofReal_add]
  congr 1
  ring

private lemma prune (hi : Function.Injective h) (hf : L1 f)
    (hz : ∀ t, evalQ (wave h t) f = 0) (a : G) (s : Finset G) :
    ∃ g : G → ℂ, (∀ x, ‖g x‖ ≤ ‖f x‖) ∧ g a = f a ∧
      (∀ x ∈ s, x ≠ a → g x = 0) ∧ ∀ t, evalQ (wave h t) g = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, fun _ => le_rfl, rfl, by simp, hz⟩
  | @insert b s _ ih =>
    obtain ⟨g, hg, ha, hs, he⟩ := ih
    by_cases e : b = a
    · exact ⟨g, hg, ha, by simpa [e] using hs, he⟩
    obtain ⟨t, ht⟩ := flipWave hi e
    let k := fun x => (g x + g x * wave h t (x-a)) / 2
    refine ⟨k, fun x => ?_, ?_, ?_, fun u => ?_⟩
    · apply le_trans _ (hg x)
      unfold k
      rw [norm_div, norm_ofNat]
      have hn := norm_add_le (g x) (g x * wave h t (x-a))
      rw [norm_mul, unitWave, mul_one] at hn
      linarith
    · simp [k, wave, kernel, ha]
    · intro x hx hxa
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [k, ht]
      · simp [k, hs x hx hxa]
    · have hg' : L1 g := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hf
      have hu := sumWave hg' h u
      have hv := (sumWave hg' h (t+u)).mul_right (wave h t (-a))
      unfold evalQ at *
      calc
        _ = ∑' x, (g x * wave h u x + g x * wave h (t+u) x * wave h t (-a)) / 2 := by
          apply tsum_congr
          intro x
          unfold k
          rw [mul_assoc (g x) (wave h (t+u) x), ← shiftWave]
          ring
        _ = 0 := by rw [tsum_div_const, hu.tsum_add hv, tsum_mul_right, he, he]; simp

private lemma uniqueZero (hi : Function.Injective h) (hf : L1 f)
    (hz : ∀ t, evalQ (wave h t) f = 0) (a : G) : f a = 0 := by
  classical
  by_contra hne
  have ht := (tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun x => ‖f x‖))).2
    _ (norm_pos_iff.mpr hne)
  obtain ⟨s, hsmall, has⟩ := (ht.and (eventually_ge_atTop ({a} : Finset G))).exists
  have ha : a ∈ s := has (Finset.mem_singleton_self a)
  obtain ⟨g, hg, hga, hgs, hgz⟩ := prune hi hf hz a s
  have hs : Summable g := Summable.of_norm_bounded hf hg
  have hsum : ∑' x, g x = 0 := by simpa [evalQ, wave, kernel] using hgz 0
  have hv : ∑ x ∈ s, g x = f a := by
    rw [Finset.sum_eq_single_of_mem a ha (fun x hx hxa => hgs x hx hxa), hga]
  have he := hs.sum_add_tsum_compl (s := s)
  rw [hv, hsum] at he
  have hn := norm_tsum_le_tsum_norm (hs.subtype (fun x => x ∉ s)).norm
  have hb := hn.trans (Summable.tsum_le_tsum (fun x => hg x.val)
    (hs.subtype (fun x => x ∉ s)).norm (Summable.subtype hf (fun x => x ∉ s)))
  have he' : (∑' x : {x // x ∉ s}, g x.val) = -f a := eq_neg_of_add_eq_zero_right he
  change ‖∑' x : {x // x ∉ s}, g x.val‖ ≤ _ at hb
  rw [he', norm_neg] at hb
  exact (not_lt_of_ge hb) hsmall

private lemma uniqueWave (hi : Function.Injective h) (hf : L1 f) (hg : L1 g)
    (he : ∀ t, evalQ (wave h t) f = evalQ (wave h t) g) : f = g := by
  have hsub : L1 (fun x => f x - g x) :=
    ((Summable.of_norm hf).sub (Summable.of_norm hg)).norm
  have hz : ∀ t, evalQ (wave h t) (fun x => f x - g x) = 0 := by
    intro t
    unfold evalQ
    simp only [sub_mul, (sumWave hf h t).tsum_sub (sumWave hg h t)]
    exact sub_eq_zero.mpr (he t)
  exact funext fun x => sub_eq_zero.mp (uniqueZero hi hsub hz x)

end OMA.S_mo_157293_c2

open OMA.S_mo_157293_c2 Complex

theorem OMA.solution : type_of% @OMA.S_mo_157293_c2.main := by
  intro A inst h hi
  refine ⟨?_, fun _ hz => expAdm h hz, fun _ hf => analyticCone hf, ?_,
    fun _ _ hf hg he => uniqueWave hi hf hg he⟩
  · intro q hq
    refine ⟨?_, fun f g hf hg => ⟨(bound hf.1 (term hq hf)).1,
      (bound hf.1 (term hq hf)).2, linEval hq hf hg, closedConv hf hg, mulEval hq hf hg⟩⟩
    unfold evalQ
    rw [tsum_eq_single 0]
    · simp [hq.1]
    · intro x hx
      have hn : h x ≠ 0 := fun e => hx (hi (e.trans (map_zero h).symm))
      simp [hn]
  · intro f hf
    let p := fun x => if 0 ≤ h x then f x else 0
    let n := fun x => if h x < 0 then f x else 0
    have hp : cone h p := by
      refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hf,
        fun x hx => if_neg (not_le.mpr hx)⟩
      intro x
      unfold p
      split <;> simp
    have hn : cone (-h) n := by
      refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hf, ?_⟩
      · intro x
        unfold n
        split <;> simp
      · intro x hx
        change -h x < 0 at hx
        exact if_neg (by linarith)
    have he : f = p + n := by
      funext x
      rcases lt_or_ge (h x) 0 with hx | hx
      · simp [p, n, hx, not_le.mpr hx]
      · simp [p, n, hx, not_lt.mpr hx]
    refine ⟨p, n, hp, hn, by simp [n], he, analyticCone hp, analyticCone hn, fun t => ?_⟩
    have hk : kernel (-h) (-(t * I)) = kernel h (t * I) := by
      funext x
      simp [kernel]
    rw [hk, he]
    simp only [evalQ, Pi.add_apply, add_mul]
    exact (sumWave hp.1 h t).tsum_add (sumWave hn.1 h t)
