import OMAStatements.S_mo_315529_c2
import Mathlib

open OMA.S_mo_315529_c2

namespace P315529

/-- Finite partial injections extend to permutations. -/
theorem extend {Y : Type} (F : Finset Y) (f : Y → Y) (hf : Set.InjOn f F) :
    ∃ π : Equiv.Perm Y, ∀ y ∈ F, π y = f y := by
  have h := Equiv.Perm.isMultiplyPretransitive Y F.card
  let e := F.equivFin.symm
  obtain ⟨g, hg⟩ := h.exists_smul_eq
    (⟨fun i => (e i : Y), fun i j hij => e.injective (Subtype.ext hij)⟩ : Fin F.card ↪ Y)
    (⟨fun i => f (e i), fun i j hij =>
      e.injective (Subtype.ext (hf (e i).2 (e j).2 hij))⟩ : Fin F.card ↪ Y)
  refine ⟨g, fun y hy => ?_⟩
  have := DFunLike.congr_fun hg (e.symm ⟨y, hy⟩)
  change g (e (e.symm ⟨y, hy⟩)) = f (e (e.symm ⟨y, hy⟩)) at this
  rwa [Equiv.apply_symm_apply] at this

theorem core {Y Z : Type} [Infinite Y] (φ : Equiv.Perm Y →* Equiv.Perm Z) (F : Finset Y) (a b : Z)
    (ha : ∀ σ : Equiv.Perm Y, (∀ y ∈ F, σ y = y) → φ σ a = a)
    (hb : ∀ σ : Equiv.Perm Y, (∀ y ∈ F, σ y = y) → φ σ b = b)
    (g : Equiv.Perm Y) (hg : ∀ y ∈ F, g y ∈ F → g y = y) (h : φ g a = b) : a = b := by
  classical
  -- `b` is also supported by `g F`
  have hb' : ∀ σ : Equiv.Perm Y, (∀ y ∈ F, σ (g y) = g y) → φ σ b = b := by
    intro σ hσ
    have h1 := ha (g⁻¹ * σ * g) (fun y hy => by simp [hσ y hy])
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h,
      Equiv.Perm.inv_eq_iff_eq, h] at h1
    exact h1
  -- swaps with a fresh point
  have fresh : ∀ x z : Y, ¬ (x ∈ F ∧ g x = x) → z ∉ F → (∀ y ∈ F, g y ≠ z) →
      φ (Equiv.swap x z) b = b := by
    intro x z hx hz hz'
    by_cases hxF : x ∈ F
    · apply hb'
      intro y hy
      refine Equiv.swap_apply_of_ne_of_ne (fun e => hx ⟨hxF, ?_⟩) (hz' y hy)
      have h2 := hg y hy (e ▸ hxF)
      have h3 : x = y := e.symm.trans h2
      rw [h3, h2]
    · apply hb
      intro y hy
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hxF (e ▸ hy)) (fun e => hz (e ▸ hy))
  have swp : ∀ x y : Y, ¬ (x ∈ F ∧ g x = x) → ¬ (y ∈ F ∧ g y = y) →
      φ (Equiv.swap x y) b = b := by
    intro x y hx hy
    by_cases hxy : x = y
    · subst hxy
      rw [Equiv.swap_self]
      exact congrFun (congrArg DFunLike.coe (map_one φ)) b
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (F ∪ F.image g ∪ {x, y})
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      not_or, not_exists, not_and] at hz
    obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
    have hx' := fresh x z hx z1 z2
    have hy' := fresh y z hy z1 z2
    have e : Equiv.swap x y = Equiv.swap x z * Equiv.swap y z * Equiv.swap x z := by
      rw [Equiv.swap_comm x z]
      exact (Equiv.swap_mul_swap_mul_swap (Ne.symm z4) (Ne.symm hxy)).symm
    rw [e, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx', hy', hx']
  have gi : ∀ y, g (g⁻¹ y) = y := fun y => g.apply_symm_apply y
  let P : Y → Prop := fun y => y ∈ F ∪ F.image (g⁻¹ : Equiv.Perm Y) ∧ ¬ (y ∈ F ∧ g y = y)
  have hfin : Finite {y // P y} :=
    Finite.of_injective (fun y : {y // P y} => (⟨y.1, y.2.1⟩ : {y // y ∈ F ∪ F.image (g⁻¹ : Equiv.Perm Y)}))
      (fun u v huv => Subtype.ext (by simpa using huv))
  have all : ∀ π : Equiv.Perm {y // P y}, φ (Equiv.Perm.ofSubtype π) b = b := by
    intro π
    induction π using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, ih, Equiv.Perm.ofSubtype_swap_eq]
      exact swp x y x.2.2 y.2.2
  have hP : ∀ y ∈ F, ¬ (g y = y) → P y ∧ P (g⁻¹ y) := by
    intro y hy hgy
    refine ⟨⟨by simp [hy], fun h => hgy h.2⟩, ⟨?_, fun h => hgy ?_⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    · have h2 := h.2
      rw [gi] at h2
      have h3 : g y = g (g⁻¹ y) := congrArg g h2
      rw [h3, gi]
  have : Fintype {y // P y} := Fintype.ofFinite _
  obtain ⟨π, hπ⟩ := extend (Finset.univ.filter (fun y : {y // P y} => y.1 ∈ F))
    (fun y => if h : P (g⁻¹ y.1) then ⟨g⁻¹ y.1, h⟩ else y) (by
      intro u hu v hv huv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      have hu' := (hP u.1 hu (fun h => u.2.2 ⟨hu, h⟩)).2
      have hv' := (hP v.1 hv (fun h => v.2.2 ⟨hv, h⟩)).2
      simp only [hu', hv', dif_pos, Subtype.mk.injEq] at huv
      exact Subtype.ext ((g⁻¹ : Equiv.Perm Y).injective huv))
  have key := hb (g * Equiv.Perm.ofSubtype π) (by
    intro y hy
    rw [Equiv.Perm.mul_apply]
    by_cases hgy : g y = y
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem π (fun h : P y => h.2 ⟨hy, hgy⟩), hgy]
    · obtain ⟨h1, h2⟩ := hP y hy hgy
      have h3 := hπ ⟨y, h1⟩ (by simpa using hy)
      rw [Equiv.Perm.ofSubtype_apply_of_mem π h1, h3]
      simp only [h2, dif_pos, gi])
  rw [map_mul, Equiv.Perm.mul_apply, all π, ← h] at key
  exact ((φ g).injective (by rw [key])).symm.trans h |> fun e => e ▸ ((φ g).injective key).symm

theorem chain (X : Type) [Infinite X] : ∃ c : ℕ → Set X, ∀ n, (c n).ncard = n := by
  refine ⟨fun n => Infinite.natEmbedding X '' (Finset.range n : Set ℕ), fun n => ?_⟩
  rw [Set.ncard_image_of_injective _ (Infinite.natEmbedding X).injective, Set.ncard_coe_finset,
    Finset.card_range]

theorem part1 (X : Type) [Infinite X] (n : ℕ) (a b : IterPow X (n + 1)) (hab : a ≠ b)
    (ha : FinitelySupported n a) (hb : FinitelySupported n b) :
    ∃ σ : Equiv.Perm (Set X), ¬ SameG0Orbit n (act X n σ a) (act X n σ b) := by
  classical
  obtain ⟨F₁, h₁⟩ := ha
  obtain ⟨F₂, h₂⟩ := hb
  obtain ⟨c, hc⟩ := chain X
  let F := F₁ ∪ F₂
  have cinj : Function.Injective c := fun i j h => by rw [← hc i, ← hc j, h]
  obtain ⟨σ, hσ⟩ := extend F (fun S => if h : S ∈ F then c (F.equivFin ⟨S, h⟩) else S) (by
    intro S hS T hT h
    have hS' : S ∈ F := hS
    have hT' : T ∈ F := hT
    simp only [hS', hT', dif_pos] at h
    have := F.equivFin.injective (Fin.ext (cinj h))
    exact congrArg Subtype.val this)
  have supp : ∀ d : IterPow X (n + 1), (∀ τ : Equiv.Perm (Set X), (∀ S ∈ F, τ S = S) → act X n τ d = d) →
      ∀ τ : Equiv.Perm (Set X), (∀ S ∈ F.image σ, τ S = S) → act X n τ (act X n σ d) = act X n σ d := by
    intro d hd τ hτ
    have h1 := hd (σ⁻¹ * τ * σ) (fun S hS => by
      simp [hτ (σ S) (Finset.mem_image_of_mem _ hS)])
    rwa [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at h1
  refine ⟨σ, fun ⟨g, hg⟩ => hab ((act X n σ).injective ?_)⟩
  have : Infinite (Set X) := inferInstance
  refine core (act X n) (F.image σ) _ _
    (supp a fun τ h => h₁ τ fun S hS => h S (Finset.mem_union_left _ hS))
    (supp b fun τ h => h₂ τ fun S hS => h S (Finset.mem_union_right _ hS)) (imagePerm X g) ?_ hg
  intro S hS hS'
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hS
  obtain ⟨T', hT', e⟩ := Finset.mem_image.1 hS'
  rw [hσ T hT] at e ⊢
  rw [hσ T' hT'] at e
  simp only [hT, hT', dif_pos] at e ⊢
  rw [← e]
  have hcard := congrArg Set.ncard e
  change _ = (g '' _).ncard at hcard
  rw [Set.ncard_image_of_injective _ g.injective, hc, hc] at hcard
  rw [hcard]

end P315529

theorem OMA.solution : type_of% @OMA.S_mo_315529_c2.main := by
  classical
  intro X _
  refine ⟨P315529.part1 X, ?_, ?_, ?_⟩
  · intro a
    exact ⟨{a}, fun σ h => h a (by simp)⟩
  · intro n A hA h
    choose! F hF using h
    refine ⟨hA.toFinset.biUnion F, fun σ hσ => ?_⟩
    have : ∀ a ∈ A, act X n σ a = a := fun a ha => hF a ha σ fun S hS =>
      hσ S (Finset.mem_biUnion.2 ⟨a, hA.mem_toFinset.2 ha, hS⟩)
    change act X n σ '' A = A
    rw [Set.image_congr this, Set.image_id']
  · rintro n A ⟨F, hF⟩
    refine ⟨F, fun σ hσ => ?_⟩
    have h1 : act X n σ '' A = A := hF σ hσ
    change act X n σ '' Aᶜ = Aᶜ
    rw [Set.image_compl_eq (act X n σ).bijective, h1]
