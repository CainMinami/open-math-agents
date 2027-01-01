import OMAStatements.S_mo_402775_c2

namespace OMA.S_mo_402775_c2

open Set
variable {G M : Type} [Group G] [MulAction G M]

private def upper (G : Type) [Group G] [MulAction G M] (S : Set M) : Subgroup G where
  carrier := {g | ∀ x, g • x ∈ S ↔ x ∈ S}
  one_mem' := fun x => by simp
  mul_mem' := fun ha hb x => by rw [mul_smul, ha, hb]
  inv_mem' := fun {a} ha x => by simpa using (ha (a⁻¹ • x)).symm

private theorem stable (S : Set M) : preserves S (upper G S) :=
  fun _ hg x hx => (hg x).mpr hx

private theorem largest {S : Set M} {H : Subgroup G} (h : preserves S H) :
    H ≤ upper G S := by
  intro g hg x
  exact ⟨fun hx => by simpa using h _ (H.inv_mem hg) _ hx, h g hg x⟩

private theorem criterion {S : Set M} {a : M} (ha : a ∈ S)
    (hf : ({g : G | g • a = a}).Finite) :
    hasPair G S ↔ ∃ H : Subgroup G, preserves S H ∧ covers S H := by
  classical
  constructor
  · rintro ⟨L, U, hle, hc, _, hu, _⟩
    exact ⟨L, fun g hg => hu g (hle hg), hc⟩
  rintro ⟨H, hp, hc⟩
  let fixers := fun K : Subgroup G => {g : G | g ∈ K ∧ g • a = a}
  have ex : ∃ n : ℕ, ∃ K : Subgroup G, preserves S K ∧ covers S K ∧
      (fixers K).ncard = n := ⟨_, H, hp, hc, rfl⟩
  obtain ⟨L, hl, hcov, hn⟩ := Nat.find_spec ex
  refine ⟨L, upper G S, largest hl, hcov, ?_, stable S, fun _ => largest⟩
  intro K hkl hk
  have hkp : preserves S K := fun g hg => hl g (hkl hg)
  have heq : fixers K = fixers L := by
    refine Set.eq_of_subset_of_ncard_le (fun _ h => ⟨hkl h.1, h.2⟩) ?_
      (hf.subset fun _ h => h.2)
    rw [hn]
    exact Nat.find_min' ex ⟨K, hkp, hk, rfl⟩
  intro g hg
  obtain ⟨k, hkK, hka⟩ := hk a ha _ (hl g hg a ha)
  have hm : k⁻¹ * g ∈ fixers L :=
    ⟨L.mul_mem (L.inv_mem (hkl hkK)) hg, by rw [mul_smul, ← hka, inv_smul_smul]⟩
  rw [← heq] at hm
  simpa using K.mul_mem hkK hm.1

private theorem component [TopologicalSpace M] [ContinuousConstSMul G M]
    [MulAction.IsPretransitive G M] {B : Set M} (hb : block G B) (a : M) :
    covers (connectedComponentIn B a) (upper G (connectedComponentIn B a)) := by
  let S := connectedComponentIn B a
  have sub : S ⊆ B := connectedComponentIn_subset _ _
  have transport (g : G) (x : M) (hx : x ∈ S) (hy : g • x ∈ S) :
      MapsTo (fun z => g • z) S S := by
    have hc : IsPreconnected S := isPreconnected_connectedComponentIn
    have hi := hc.image _ (continuous_const_smul g).continuousOn
    have hs : (fun z => g • z) '' S ⊆ connectedComponentIn B (g • x) := by
      refine hi.subset_connectedComponentIn (mem_image_of_mem _ hx) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hb g x (sub hx) (sub hy) z (sub hz)
    rw [← connectedComponentIn_eq hy] at hs
    exact fun z hz => hs (mem_image_of_mem _ hz)
  intro x hx y hy
  obtain ⟨g, he⟩ := MulAction.exists_smul_eq G x y
  refine ⟨g, ?_, he⟩
  intro z
  constructor
  · intro hz
    have hy' : g⁻¹ • y ∈ S := by rw [← he, inv_smul_smul]; exact hx
    simpa using transport g⁻¹ y hy hy' hz
  · exact fun hz => transport g x hx (by rw [he]; exact hy) hz

private theorem closed_of_isometries [EMetricSpace M] {S : Set M}
    [LocallyCompactSpace S] {a : M} (ha : a ∈ S)
    (hi : ∀ g : G, Isometry (fun x : M => g • x))
    {H : Subgroup G} (hp : preserves S H) (hc : covers S H) : IsClosed S := by
  obtain ⟨K, hK, hn⟩ := exists_compact_mem_nhds (⟨a, ha⟩ : S)
  obtain ⟨r, hr, hball⟩ := EMetric.mem_nhds_iff.mp hn
  have localClosed : Metric.eball a r ∩ closure S ⊆ S := by
    intro x hx
    have hm : x ∈ closure (Subtype.val '' K : Set M) := by
      apply mem_closure_iff.mpr
      intro U hU hu
      obtain ⟨y, ⟨hy, hyr⟩, hys⟩ := mem_closure_iff.mp hx.2
        _ (hU.inter Metric.isOpen_eball) ⟨hu, hx.1⟩
      exact ⟨y, hy, ⟨⟨y, hys⟩, hball hyr, rfl⟩⟩
    rw [(hK.image continuous_subtype_val).isClosed.closure_eq] at hm
    obtain ⟨y, _, rfl⟩ := hm
    exact y.property
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ := EMetric.mem_closure_iff.mp hx r hr
  obtain ⟨g, hg, hgy⟩ := hc y hy a ha
  have maps : MapsTo (fun z => g • z) S S := fun z => hp g hg z
  have hnear : g • x ∈ Metric.eball a r := by
    rw [Metric.mem_eball, ← hgy]
    exact ((hi g) x y).trans_lt hxy
  have hmem := localClosed ⟨hnear, maps.closure (hi g).continuous hx⟩
  simpa using hp _ (H.inv_mem hg) _ hmem

end OMA.S_mo_402775_c2

open OMA.S_mo_402775_c2
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_402775_c2.main := by
  intro E F D _ _ _ _ _ _ _ _ _ G M _ _ _ _ _ _ _ _ _ _ _ _ _ S _ _ he a ha
  constructor
  · intro hf
    have eqv := criterion ha hf
    refine ⟨eqv, ?_⟩
    intro B hb hs
    have : ContinuousSMul G M :=
      ContMDiffSMul.continuousSMul (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, F)) ∞
    apply eqv.mpr
    rw [hs]
    exact ⟨_, stable _, component hb a⟩
  · rintro hi ⟨H, hp, hc⟩
    have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace D S
    exact closed_of_isometries ha hi hp hc
