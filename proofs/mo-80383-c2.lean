import OMAStatements.S_mo_80383_c2

open OMA.S_mo_80383_c2

theorem OMA.solution : type_of% @OMA.S_mo_80383_c2.main := by
  intro R _ n _ bound M _ _
  let D : Submodule R M := {
    carrier := {x | ∀ p : PrimeSpectrum R, TopPrime n p → ∃ s ∉ p.asIdeal, s • x = 0}
    zero_mem' := fun p _ => ⟨1, p.isPrime.one_notMem, smul_zero _⟩
    add_mem' := by
      intro x y hx hy p hp
      obtain ⟨s, hs, ex⟩ := hx p hp
      obtain ⟨t, ht, ey⟩ := hy p hp
      refine ⟨s*t, p.asIdeal.primeCompl.mul_mem hs ht, ?_⟩
      rw [smul_add, mul_smul, smul_comm s t x, ex, smul_zero, mul_smul, ey, smul_zero, add_zero]
    smul_mem' := by
      intro a x hx p hp
      obtain ⟨s, hs, ex⟩ := hx p hp
      exact ⟨s, hs, by rw [smul_comm, ex, smul_zero]⟩ }
  have full (A : Type) [AddCommGroup A] [Module R A] (p : PrimeSpectrum R)
      (hp : TopPrime n p) (h : p ∈ Module.support R A) : FullSupportDim R n A := by
    obtain ⟨_, c, hc, rfl⟩ := hp
    exact ⟨c, hc, fun i => Module.mem_support_mono (hc.monotone (Fin.zero_le i)) h⟩
  refine ⟨D, fun _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨c, hc, h⟩
    have hp : TopPrime n (c 0) := by
      refine ⟨⟨trivial, ?_⟩, c, hc, rfl⟩
      intro q _ hq
      by_contra hn
      exact bound ⟨_, hc.vecCons (lt_of_le_not_ge hq hn)⟩
    obtain ⟨x, hx⟩ := Module.mem_support_iff'.mp (h 0)
    obtain ⟨s, hs, e⟩ := x.property (c 0) hp
    exact hx s hs (Subtype.ext e)
  · intro N hN x hx p hp
    have h : p ∉ Module.support R N := fun h => hN (full N p hp h)
    obtain ⟨s, hs, e⟩ := Module.notMem_support_iff'.mp h ⟨x, hx⟩
    exact ⟨s, hs, congrArg Subtype.val e⟩
  · intro L hL
    obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective D y
    have hx : ¬ ∀ p : PrimeSpectrum R, TopPrime n p → ∃ s ∉ p.asIdeal, s • x = 0 :=
      fun h => hne (Submodule.Quotient.mk_eq_zero D |>.mpr h)
    push Not at hx
    obtain ⟨p, hp, hx⟩ := hx
    apply full L p hp
    refine Module.mem_support_iff'.mpr ⟨⟨_, hy⟩, ?_⟩
    intro s hs he
    have mem : s • x ∈ D := (Submodule.Quotient.mk_eq_zero D).mp (congrArg Subtype.val he)
    obtain ⟨t, ht, e⟩ := mem p hp
    exact hx (t*s) (p.asIdeal.primeCompl.mul_mem ht hs) (by rw [mul_smul, e])
