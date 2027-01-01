import OMAStatements.S_mo_354786_c2

open OMA.S_mo_354786_c2

private def furstenberg : TopologicalSpace ℤ where
  IsOpen := ProgressionOpen
  isOpen_univ := fun _ _ => ⟨1, one_ne_zero, fun _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV x hx
    obtain ⟨a, ha, A⟩ := hU x hx.1
    obtain ⟨b, hb, B⟩ := hV x hx.2
    refine ⟨a*b, mul_ne_zero ha hb, fun k => ⟨?_, ?_⟩⟩
    · simpa only [mul_assoc] using A (b*k)
    · rw [mul_comm a b, mul_assoc]
      exact B (a*k)
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨d, hd, H⟩ := hS U hU x hx
    exact ⟨d, hd, fun k => Set.mem_sUnion.mpr ⟨U, hU, H k⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_354786_c2.main := by
  letI : TopologicalSpace ℤ := furstenberg
  have cover : ∀ (I : Set ℕ) (F : ℕ → Set ℤ),
      (∀ i ∈ I, IsOpen (F i)ᶜ) →
      (⋃ i ∈ I, F i)ᶜ.Nonempty →
      (⋃ i ∈ I, F i)ᶜ.Finite → I.Infinite := by
    intro I F h ne fin hI
    have hc : IsClosed (⋃ i ∈ I, F i) :=
      hI.isClosed_biUnion fun i hi => isOpen_compl_iff.mp (h i hi)
    obtain ⟨x, hx⟩ := ne
    have ho : ProgressionOpen (⋃ i ∈ I, F i)ᶜ := hc.isOpen_compl
    obtain ⟨d, hd, H⟩ := ho x hx
    have inj : Function.Injective (fun k : ℤ => x + d*k) :=
      fun _ _ e => mul_left_cancel₀ hd (add_left_cancel e)
    exact (Set.infinite_range_of_injective inj) (fin.subset (Set.range_subset_iff.mpr H))
  let F := fun p : ℕ => {n : ℤ | (p : ℤ) ∣ n ^ 2 + 1}
  have closed : ∀ p ∈ QuadraticPrimes, IsOpen (F p)ᶜ := by
    intro p hp x hx
    refine ⟨p, by exact_mod_cast hp.1.ne_zero, ?_⟩
    intro k hk
    apply hx
    change (p : ℤ) ∣ (x + p*k)^2 + 1 at hk
    change (p : ℤ) ∣ x^2 + 1
    obtain ⟨m, hm⟩ := hk
    exact ⟨m - k*(2*x+p*k), by linear_combination hm⟩
  have gap : (⋃ p ∈ QuadraticPrimes, F p)ᶜ = {0} := by
    ext x
    change (x ∉ ⋃ p ∈ QuadraticPrimes, F p) ↔ x = 0
    constructor
    · intro h
      by_contra hx
      have hpos : 1 < x^2 + 1 := by nlinarith [sq_pos_of_ne_zero hx]
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd
        (show (x^2 + 1).toNat ≠ 1 by omega)
      have D : (p : ℤ) ∣ x^2 + 1 := by
        rw [← Int.toNat_of_nonneg (show 0 ≤ x^2 + 1 by omega)]
        exact_mod_cast hd
      exact h (Set.mem_iUnion₂.mpr ⟨p, ⟨hp, x, D⟩, D⟩)
    · rintro rfl h
      obtain ⟨p, hp, hd⟩ := Set.mem_iUnion₂.mp h
      change (p : ℤ) ∣ (0 : ℤ)^2 + 1 at hd
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hd
      exact hp.1.not_dvd_one (by exact_mod_cast hd)
  exact ⟨furstenberg, fun _ => Iff.rfl, cover, closed, gap,
    cover _ F closed (gap.symm ▸ Set.singleton_nonempty 0)
      (by rw [gap]; exact Set.finite_singleton _)⟩
