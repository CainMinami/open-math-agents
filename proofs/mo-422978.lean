import OMAStatements.S_mo_422978

open OMA.S_mo_422978

namespace OMA.S_mo_422978

private lemma reflection_order (s : ℂ) :
    analyticOrderNatAt completedRiemannZeta (1 - s) =
      analyticOrderNatAt completedRiemannZeta s := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z) s := analyticAt_const.sub analyticAt_id
  have hd : deriv (fun z : ℂ ↦ 1 - z) s ≠ 0 := by rw [deriv_const_sub_id]; simp
  have he : completedRiemannZeta ∘ (fun z : ℂ ↦ 1 - z) = completedRiemannZeta :=
    funext completedRiemannZeta_one_sub
  unfold analyticOrderNatAt
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := completedRiemannZeta) ha hd, he]

private noncomputable def reflectCopy {b : Bool} (z : ZeroCopy b) : ZeroCopy b := by
  refine ⟨(1 - z.val.1, z.val.2), ?_⟩
  obtain ⟨⟨s, k⟩, h₀, h₁, hz, hk⟩ := z
  change 0 < s.re at h₀
  change s.re < 1 at h₁
  change riemannZeta s = 0 at hz
  refine ⟨by simpa using sub_pos.mpr h₁, by simpa using sub_lt_self (1 : ℝ) h₀, ?_, ?_⟩
  · have hneg : ∀ n : ℕ, s ≠ -(n : ℂ) := by
      intro n he
      rw [he, Complex.neg_re, Complex.natCast_re] at h₀
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) h₀
    have hs : s ≠ 1 := by rintro rfl; simp at h₁
    change riemannZeta (1 - s) = 0
    rw [riemannZeta_one_sub hneg hs, hz, mul_zero]
  · simpa only [reflection_order] using hk

private lemma countableCopy (b : Bool) : Countable (ZeroCopy b) := by
  let : DiscreteTopology riemannZetaZeros :=
    isDiscrete_iff_discreteTopology.mp isDiscrete_riemannZetaZeros
  let : Countable riemannZetaZeros :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let j : ZeroCopy b → riemannZetaZeros × ℕ :=
    fun z => (⟨z.val.1, mem_riemannZetaZeros.mpr z.property.2.2.1⟩, z.val.2)
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (congrArg (fun p : riemannZetaZeros × ℕ => (p.1.val, p.2)) h)
  exact hj.countable

private lemma regularizes_const_avg {b : Bool} (r : Equiv.Perm (ZeroCopy b))
    (e : ℕ ≃ ZeroCopy b) (f : ℂ → ℂ) (c v : ℂ)
    (h : ∀ z, (f z.val.1 + f (r z).val.1) / 2 = c) (hv : c * (-1 / 2) = v) :
    Regularizes r e f v := by
  refine ⟨fun s => c * riemannZeta s, analyticOnNhd_const.mul analyticOn_riemannZeta,
    by simpa only [riemannZeta_zero] using hv, ?_⟩
  intro s hs
  have ht : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  simpa only [zeta_eq_tsum_one_div_nat_add_one_cpow hs, h, ← mul_div_assoc, mul_one] using
    ht.hasSum.mul_left c

end OMA.S_mo_422978

theorem OMA.solution : type_of% @OMA.S_mo_422978.main := by
  classical
  intro b
  have hinv : Function.Involutive (reflectCopy (b := b)) := by
    intro z
    exact Subtype.ext (Prod.ext (sub_sub_cancel 1 z.val.1) rfl)
  let r : Equiv.Perm (ZeroCopy b) := ⟨reflectCopy, reflectCopy, hinv, hinv⟩
  have hr : ∀ z, (r z).val = (1 - z.val.1, z.val.2) := fun _ => rfl
  have havg (g : ZeroCopy b → ℂ) (a : ℂ) (hg : HasSum g a) :
      HasSum (fun z => (g z + g (r z)) / 2) a := by
    have h := (hg.add (r.hasSum_iff.mpr hg)).div_const 2
    rwa [show (a + a) / 2 = a by ring] at h
  refine ⟨r, hr, havg, ?_⟩
  rcases finite_or_infinite (ZeroCopy b) with hf | hi
  · let := Fintype.ofFinite (ZeroCopy b)
    have h1 : HasSum (fun _ : ZeroCopy b => (1 : ℂ)) (Nat.card (ZeroCopy b) : ℂ) := by
      simpa [Nat.card_eq_fintype_card] using hasSum_fintype (fun _ : ZeroCopy b => (1 : ℂ))
    refine Or.inl ⟨hf, h1, ?_⟩
    let g := fun z : ZeroCopy b => z.val.1
    have h := havg g _ (hasSum_fintype g)
    simp only [g, hr, add_sub_cancel] at h
    rw [← h.unique (h1.div_const 2)]
    exact hasSum_fintype g
  · let := countableCopy b
    refine Or.inr ⟨nonempty_equiv_of_countable, fun e => ?_⟩
    constructor
    · exact regularizes_const_avg r e _ 1 _ (by intro z; ring) (by ring)
    · exact regularizes_const_avg r e _ (1 / 2) _ (by intro z; simp [hr]) (by ring)
