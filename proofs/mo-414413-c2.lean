import OMAStatements.S_mo_414413_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_414413_c2

theorem block_ne {G : Type} [Group G] {K H : Subgroup G} (i : K ≤ H) (a b : G) :
    block i (a : G ⧸ K) ≠ block i (b : G ⧸ K) ↔ a⁻¹ * b ∉ H := by
  change ((a : G ⧸ H) ≠ (b : G ⧸ H)) ↔ _
  rw [Ne, QuotientGroup.eq]

theorem forward {G : Type} [Group G] {K H : Subgroup G} (i : K ≤ H) (g : G)
    (hg : ∀ x : G, x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v) :
    TwoByBlockTransitive i := by
  intro a b c d
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  induction c using QuotientGroup.induction_on with | H c => ?_
  induction d using QuotientGroup.induction_on with | H d => ?_
  intro hab hcd
  rw [block_ne] at hab hcd
  obtain ⟨u, hu, v, hv, h1⟩ := (hg _).resolve_left hab
  obtain ⟨u', hu', v', hv', h2⟩ := (hg _).resolve_left hcd
  have hb : b = a * (u * g * v) := by rw [← h1]; group
  have hd : d = c * (u' * g * v') := by rw [← h2]; group
  refine ⟨c * u' * u⁻¹ * a⁻¹, ?_, ?_⟩
  · change ((c * u' * u⁻¹ * a⁻¹ * a : G) : G ⧸ K) = (c : G ⧸ K)
    rw [QuotientGroup.eq]
    have : (c * u' * u⁻¹ * a⁻¹ * a)⁻¹ * c = u * u'⁻¹ := by group
    rw [this]
    exact K.mul_mem hu (K.inv_mem hu')
  · change ((c * u' * u⁻¹ * a⁻¹ * b : G) : G ⧸ K) = (d : G ⧸ K)
    rw [QuotientGroup.eq]
    have : (c * u' * u⁻¹ * a⁻¹ * b)⁻¹ * d = v⁻¹ * v' := by rw [hb, hd]; group
    rw [this]
    exact K.mul_mem (K.inv_mem hv) hv'

theorem backward {G : Type} [Group G] {K H : Subgroup G} (i : K ≤ H)
    (h : TwoByBlockTransitive i) (g : G) (hg : g ∉ H) (x : G) :
    x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v := by
  by_cases hx : x ∈ H
  · exact Or.inl hx
  right
  obtain ⟨t, h1, h2⟩ := h ((1 : G) : G ⧸ K) (g : G ⧸ K) ((1 : G) : G ⧸ K) (x : G ⧸ K)
    ((block_ne i 1 g).2 (by simpa using hg)) ((block_ne i 1 x).2 (by simpa using hx))
  change ((t * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) at h1
  change ((t * g : G) : G ⧸ K) = (x : G ⧸ K) at h2
  rw [QuotientGroup.eq] at h1 h2
  refine ⟨t, by simpa using h1, _, h2, by group⟩

theorem core_iff {G : Type} [Group G] (H : Subgroup G) :
    H.normalCore = ⊥ ↔ FaithfulSMul G (G ⧸ H) := by
  rw [Subgroup.normalCore_eq_ker, MonoidHom.ker_eq_bot_iff]
  constructor
  · intro h
    exact ⟨fun {a b} hab => h (Equiv.ext hab)⟩
  · intro h
    exact MulAction.toPerm_injective

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_414413_c2.main := by
  intro G _ H K hH h
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt hH
  refine ⟨⟨fun hA => OMA_Helpers.forward h.le g (hA g hg),
    fun hT g hg x => OMA_Helpers.backward h.le hT g hg x⟩,
    ⟨fun ⟨g, _, hA⟩ => OMA_Helpers.forward h.le g hA,
    fun hT => ⟨g, hg, OMA_Helpers.backward h.le hT g hg⟩⟩,
    OMA_Helpers.core_iff H⟩
