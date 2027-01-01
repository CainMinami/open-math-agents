import OMAStatements.S_mo_282722_c2

open Polynomial OMA.S_mo_282722_c2

private theorem transport (p : ℚ[X]) (σ : p.Gal) (t : P p)
    (ht : t ∈ symmetries p) :
    Gal.galActionHom p K σ * t * (Gal.galActionHom p K σ)⁻¹ ∈ symmetries p := by
  have normalClosure (F : Type) [Field F] : Normal F (AlgebraicClosure F) := by
    constructor
    all_goals first | infer_instance | exact fun _ => IsAlgClosed.splits _
  have : Normal ℚ K := normalClosure ℚ
  obtain ⟨φ, rfl⟩ := Gal.restrict_surjective p K σ
  let g := Gal.galActionHom p K (Gal.restrict p K φ)
  have hg (x : p.rootSet K) : (g x).val = φ x.val :=
    Gal.galActionHom_restrict p K φ x
  obtain ⟨a,b,c,d,hd,h⟩ := ht
  refine ⟨φ a, φ b, φ c, φ d, ?_, ?_⟩
  · simpa only [map_mul] using φ.injective.ne hd
  intro x
  obtain ⟨y, rfl⟩ := g.surjective x
  change φ c * (g y).val + φ d ≠ 0 ∧
    (g (t (g⁻¹ (g y)))).val = (φ a * (g y).val + φ b) / (φ c * (g y).val + φ d)
  have hy : g⁻¹ (g y) = y := g.symm_apply_apply y
  rw [hy, hg y, hg (t y)]
  constructor
  · simpa only [map_add, map_mul, map_zero] using φ.injective.ne (h y).1
  · rw [(h y).2, map_div₀, map_add, map_add, map_mul, map_mul]

private theorem bound {G H S : Type} [Group G] [Group H] [Finite G]
    (ρ : H →* G) (hi : Function.Injective ρ) (r : G → S)
    (hr : ∀ x y, r (x * ρ y) = r x) :
    Nat.card (Set.range r) * Nat.card H ≤ Nat.card G := by
  choose rep hrep using fun s : Set.range r => s.property
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective
    (fun z : Set.range r × H => rep z.1 * ρ z.2)
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  change rep x * ρ a = rep y * ρ b at h
  have e := congrArg r h
  rw [hr, hr, hrep, hrep] at e
  have : x = y := Subtype.ext e
  subst y
  exact Prod.ext rfl (hi (mul_left_cancel h))

theorem OMA.solution : type_of% @OMA.S_mo_282722_c2.main := by
  intro f _ p _
  let ρ := Gal.galActionHom p K
  have hn (σ : p.Gal) : relabel p (ρ σ) = symmetries p := by
    ext t
    change (ρ σ)⁻¹ * t * ρ σ ∈ symmetries p ↔ t ∈ symmetries p
    constructor
    · intro h
      have u := transport p σ _ h
      change ρ σ * ((ρ σ)⁻¹ * t * ρ σ) * (ρ σ)⁻¹ ∈ symmetries p at u
      simpa [mul_assoc] using u
    · intro h
      have u := transport p σ⁻¹ t h
      rwa [map_inv, inv_inv] at u
  refine ⟨hn, bound ρ (Gal.galActionHom_injective p K) (relabel p) ?_⟩
  intro x y
  ext t
  have e := Set.ext_iff.mp (hn y) (x⁻¹ * t * x)
  simpa only [relabel, Set.mem_ofPred_eq, mul_inv_rev, mul_assoc] using e
