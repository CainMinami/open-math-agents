import OMAStatements.S_mo_207423_c2

open OMA.S_mo_207423_c2 Set Filter
open scoped Topology

private theorem nullLines (p d : ℂ × ℂ) (hd : d ≠ (0, 0)) :
    d.1 * d.2 = 0 ↔
      (range (fun t : ℂ => (p.1 + t*d.1, p.2 + t*d.2)) = lineU p ∨
       range (fun t : ℂ => (p.1 + t*d.1, p.2 + t*d.2)) = lineV p) := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · have hn : d.2 ≠ 0 := fun e => hd (Prod.ext h e)
      left
      ext r
      constructor
      · rintro ⟨t, rfl⟩
        change p.1 + t * d.1 = p.1
        simp [h]
      · intro hr
        refine ⟨(r.2 - p.2) / d.2, Prod.ext ?_ ?_⟩
        · simpa [h] using (show r.1 = p.1 from hr).symm
        · simp [div_mul_cancel₀ _ hn]
    · have hn : d.1 ≠ 0 := fun e => hd (Prod.ext e h)
      right
      ext r
      constructor
      · rintro ⟨t, rfl⟩
        change p.2 + t * d.2 = p.2
        simp [h]
      · intro hr
        refine ⟨(r.1 - p.1) / d.1, Prod.ext ?_ ?_⟩
        · simp [div_mul_cancel₀ _ hn]
        · simpa [h] using (show r.2 = p.2 from hr).symm
  · have hm : (p.1 + 1*d.1, p.2 + 1*d.2) ∈
        range (fun t : ℂ => (p.1 + t*d.1, p.2 + t*d.2)) := ⟨1, rfl⟩
    rintro (e | e) <;> rw [e] at hm
    · exact mul_eq_zero.mpr (.inl (by simpa [lineU] using hm))
    · exact mul_eq_zero.mpr (.inr (by simpa [lineV] using hm))

private theorem hit {f g : ℂ → ℂ} {U : Set ℂ} (hf : InjOn f U) (hg : InjOn g U)
    {x y z w : ℂ} (hx : x ∈ U) (hw : w ∈ U) :
    (arc f g U ∩ lineU (f x, g y) ∩ lineV (f z, g w)).Nonempty ↔ x = w := by
  constructor
  · rintro ⟨r, ⟨⟨t, ht, rfl⟩, h₁⟩, h₂⟩
    exact (hf ht hx h₁).symm.trans (hg ht hw h₂)
  · rintro rfl
    exact ⟨(f x, g x), ⟨⟨x, hx, rfl⟩, rfl⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_207423_c2.main := by
  refine ⟨?_, nullLines, ?_⟩
  · intro x y
    rw [← mul_eq_zero, ← sq_sub_sq, mul_pow, Complex.I_sq]
    ring_nf
  intro f g D a hD hf hg hn
  have df := (hf a (mem_of_mem_nhds hD)).hasStrictDerivAt
  have dg := (hg a (mem_of_mem_nhds hD)).hasStrictDerivAt
  have nf := left_ne_zero_of_mul hn
  have ng := right_ne_zero_of_mul hn
  let F := df.localInverse f (deriv f a) a nf
  let G := dg.localInverse g (deriv g a) a ng
  have good : D ∩ {t | F (f t) = t} ∩ {t | G (g t) = t} ∈ 𝓝 a :=
    inter_mem (inter_mem hD (df.eventually_left_inverse nf)) (dg.eventually_left_inverse ng)
  obtain ⟨U, sub, ho, ha⟩ := mem_nhds_iff.mp good
  have lf : LeftInvOn F f U := fun _ ht => (sub ht).1.2
  have lg : LeftInvOn G g U := fun _ ht => (sub ht).2
  have linv : LeftInvOn (chart F G) (chart f g) (U ×ˢ U) :=
    fun _ ht => Prod.ext (lf ht.1) (lg ht.2)
  refine ⟨U, chart F G, ho, ha, fun _ ht => (sub ht).1.1, ?_, ⟨linv, ?_⟩, ?_⟩
  · have hU := ho.mem_nhds ha
    have h₁ : f '' U ∈ 𝓝 (f a) := by
      rw [← df.map_nhds_eq nf]
      exact image_mem_map hU
    have h₂ : g '' U ∈ 𝓝 (g a) := by
      rw [← dg.map_nhds_eq ng]
      exact image_mem_map hU
    unfold chart
    rw [← prod_image_image_eq]
    exact prod_mem_nhds h₁ h₂
  · rintro _ ⟨p, hp, rfl⟩
    exact congrArg (chart f g) (linv hp)
  · rintro _ ⟨⟨x, y⟩, hp, rfl⟩ _ ⟨⟨z, w⟩, hq, rfl⟩
    simp only [Function.comp_apply, linv hp]
    change (f z, g w) = (f y, g x) ↔
      crosses (arc f g U) (f x, g y) (f z, g w)
    unfold crosses
    rw [hit lf.injOn lg.injOn hp.1 hq.2, hit lf.injOn lg.injOn hq.1 hp.2]
    constructor
    · intro e
      exact ⟨lg.injOn hp.1 hq.2 (congrArg Prod.snd e).symm,
        lf.injOn hq.1 hp.2 (congrArg Prod.fst e)⟩
    · rintro ⟨hx, hz⟩
      exact Prod.ext (congrArg f hz) (congrArg g hx.symm)
