import OMAStatements.S_mo_351704_c2
import Mathlib

namespace W6f

variable {G : Type} [Group G] (N : Subgroup G) [N.Characteristic]

lemma cent {α : MulAut G} (h1 : ∀ x ∈ N, α x = x) (g : G) :
    g⁻¹ * α g ∈ Subgroup.centralizer (N : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hN : N.Normal := inferInstance
  have h := h1 _ (hN.conj_mem x hx g)
  rw [map_mul, map_mul, h1 x hx, map_inv] at h
  calc x * (g⁻¹ * α g) = g⁻¹ * (g * x * g⁻¹) * α g := by group
    _ = g⁻¹ * (α g * x * (α g)⁻¹) * α g := by rw [h]
    _ = g⁻¹ * α g * x := by group

lemma comm {α β : MulAut G} (h1 : ∀ x ∈ N, α x = x) (h2 : ∀ g, g⁻¹ * α g ∈ N)
    (k1 : ∀ x ∈ N, β x = x) (k2 : ∀ g, g⁻¹ * β g ∈ N) : α * β = β * α := by
  ext g
  rw [MulAut.mul_apply, MulAut.mul_apply]
  have e1 : α (β g) = α g * (g⁻¹ * β g) := by
    rw [← h1 _ (k2 g), ← map_mul]; group
  have e2 : β (α g) = β g * (g⁻¹ * α g) := by
    rw [← k1 _ (h2 g), ← map_mul]; group
  have e3 := Subgroup.mem_centralizer_iff.1 (cent N h1 g) _ (k2 g)
  rw [e1, e2]
  calc α g * (g⁻¹ * β g) = g * (g⁻¹ * α g * (g⁻¹ * β g)) := by group
    _ = g * (g⁻¹ * β g * (g⁻¹ * α g)) := by rw [e3]
    _ = β g * (g⁻¹ * α g) := by group

lemma map_eq (α : MulAut G) : N.map (α : G →* G) = N :=
  Subgroup.characteristic_iff_map_eq.1 inferInstance α

/-- the action on the quotient -/
def quo : MulAut G →* MulAut (G ⧸ N) where
  toFun α := QuotientGroup.congr N N α (map_eq N α)
  map_one' := by ext x; induction x using QuotientGroup.induction_on; rfl
  map_mul' α β := by ext x; induction x using QuotientGroup.induction_on; rfl

lemma res_ker {α : MulAut G} (h : MulAut.characteristic N α = 1) : ∀ x ∈ N, α x = x := by
  intro x hx
  exact congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : N))

lemma quo_ker {α : MulAut G} (h : quo N α = 1) (g : G) : g⁻¹ * α g ∈ N := by
  have h1 : ((α g : G) : G ⧸ N) = (g : G ⧸ N) := DFunLike.congr_fun h (g : G ⧸ N)
  exact QuotientGroup.eq.1 h1.symm

lemma solv_of_ker {A B : Type} [Group A] [Group B] (f : A →* B) (hB : Group.IsSolvable B)
    (h : ∀ a b : A, f a = 1 → f b = 1 → a * b = b * a) : Group.IsSolvable A := by
  have hK : Group.IsSolvable f.ker :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (h a b a.2 b.2)
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (by rw [Subgroup.range_subtype])

lemma two (h1 : Group.IsSolvable (MulAut N)) (h2 : Group.IsSolvable (MulAut (G ⧸ N))) :
    Group.IsSolvable (MulAut G) := by
  refine solv_of_ker ((MulAut.characteristic N).prod (quo N)) inferInstance fun a b ha hb => ?_
  have ha1 : MulAut.characteristic N a = 1 := congrArg Prod.fst ha
  have ha2 : quo N a = 1 := congrArg Prod.snd ha
  have hb1 : MulAut.characteristic N b = 1 := congrArg Prod.fst hb
  have hb2 : quo N b = 1 := congrArg Prod.snd hb
  exact comm N (res_ker N ha1) (quo_ker N ha2) (res_ker N hb1) (quo_ker N hb2)

lemma three (hc : Subgroup.centralizer (N : Set G) ≤ N) (h1 : Group.IsSolvable (MulAut N)) :
    Group.IsSolvable (MulAut G) :=
  solv_of_ker (MulAut.characteristic N) h1 fun _ _ ha hb =>
    comm N (res_ker N ha) (fun g => hc (cent N (res_ker N ha) g))
      (res_ker N hb) (fun g => hc (cent N (res_ker N hb) g))

lemma cyc {C : Type} [Group C] (h : IsCyclic C) : Group.IsSolvable (MulAut C) := by
  refine Group.isSolvable_of_comm fun a b => ?_
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hg (a g))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (b g))
  ext x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
  have : a (b g) = b (a g) := by
    rw [← hn, map_zpow, ← hm, map_zpow, ← hn, ← zpow_mul, ← zpow_mul, mul_comm]
  simp only [MulAut.mul_apply, map_zpow, this]

/-- permutations of the coordinates -/
def permAut (H : Type) [Group H] (n : ℕ) : Equiv.Perm (Fin n) →* MulAut (Fin n → H) where
  toFun σ :=
    { toFun := fun f i => f (σ⁻¹ i)
      invFun := fun f i => f (σ i)
      left_inv := fun f => by ext i; simp
      right_inv := fun f => by ext i; simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

lemma permAut_inj (H : Type) [Group H] [Nontrivial H] (n : ℕ) :
    Function.Injective (permAut H n) := by
  rw [injective_iff_map_eq_one]
  intro σ h
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  ext i
  have h1 := congrFun (DFunLike.congr_fun h (Pi.mulSingle i x : Fin n → H)) (σ i)
  change (Pi.mulSingle i x : Fin n → H) (σ⁻¹ (σ i)) = (Pi.mulSingle i x : Fin n → H) (σ i) at h1
  rw [show σ⁻¹ (σ i) = i from σ.symm_apply_apply i, Pi.mulSingle_eq_same] at h1
  by_contra hne
  have hne' : σ i ≠ i := fun h => hne (by rw [h]; rfl)
  rw [Pi.mulSingle_eq_of_ne hne'] at h1
  exact hx h1

end W6f

theorem OMA.solution : type_of% @OMA.S_mo_351704_c2.main := by
  refine ⟨fun G _ N _ => ⟨fun α β h1 h2 k1 k2 => W6f.comm N h1 h2 k1 k2, W6f.two N, W6f.three N,
    fun h1 h2 => W6f.two N (W6f.cyc h1) (W6f.cyc h2)⟩, fun H _ _ n hn hs => ?_⟩
  exact Equiv.Perm.not_isSolvable (Fin n) (by simpa using hn)
    (Group.isSolvable_of_isSolvable_injective (W6f.permAut_inj H n))
