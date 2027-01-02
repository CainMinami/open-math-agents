import OMAStatements.S_mo_455414_c2

open OMA.S_mo_455414_c2

namespace QuotientFiniteness

variable {G H : Type} [Group G] [Group H]

private theorem controlledHom (f : G →* H) : Controlled f := by
  intro A hA
  refine ⟨f '' A, hA.image f, fun x y h => ⟨x⁻¹ * y, h, ?_⟩⟩
  rw [map_mul, map_inv]

private theorem push {A : Set G} {B : Set H} (f : G → H)
    (hf : ∀ x y : G, x⁻¹ * y ∈ A → (f x)⁻¹ * f y ∈ B)
    {X : Type} [TopologicalSpace X] {p : X → (G → ℝ) → ℝ} (hp : RipsMap A p) :
    RipsMap B (fun x φ => p x (φ ∘ f)) := by
  obtain ⟨m, v, w, hc, hn, hu, hs, he⟩ := hp
  exact ⟨m, f ∘ v, w, hc, hn, hu,
    fun x i j hi hj => hf _ _ (hs x i j hi hj), fun x φ => he x (φ ∘ f)⟩

private theorem descend {n : ℕ} (hG : TypeF n G) (r : G →* H) (s : H → G)
    (hr : Function.RightInverse s r) (hs : Controlled s) : TypeF n H := by
  intro A hA h1
  obtain ⟨C, hC, hc⟩ := hs A hA
  obtain ⟨D, hD, _, fill⟩ := hG (insert 1 C) (hC.insert 1) (Set.mem_insert _ _)
  obtain ⟨E, hE, he⟩ := controlledHom r D hD
  refine ⟨A ∪ E, hA.union hE, Set.subset_union_left, ?_⟩
  intro k hk p hp
  have lift : RipsMap (insert 1 C) (fun x φ => p x (φ ∘ s)) :=
    push s (fun x y h => Set.mem_insert_of_mem _ (hc x y h)) hp
  obtain ⟨q, hq, hb⟩ := fill k hk _ lift
  refine ⟨fun x φ => q x (φ ∘ r), push r (fun x y h => Or.inr (he x y h)) hq, ?_⟩
  intro x
  funext φ
  change q (boundary x) (φ ∘ r) = p x φ
  rw [hb]
  exact congrArg (p x) (funext fun y => congrArg φ (hr y))

end QuotientFiniteness

open QuotientFiniteness

theorem OMA.solution : type_of% @OMA.S_mo_455414_c2.main := by
  intro n _ G _ N _ hG
  exact ⟨fun s hr hs => descend hG (QuotientGroup.mk' N) s hr hs,
    fun s hr => descend hG (QuotientGroup.mk' N) s hr (controlledHom s)⟩
