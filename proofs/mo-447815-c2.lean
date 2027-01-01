import OMAStatements.S_mo_447815_c2
import Mathlib

namespace P447815
open ContinuousMap OMA.S_mo_447815_c2
open scoped ContDiff unitInterval

/-- Two out of three: a map over B between spaces equivalent to B is an equivalence. -/
private lemma two_of_three {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] (a : HomotopyEquiv X B) (b : HomotopyEquiv Y B) (f : C(X, Y))
    (h : b.toFun.comp f = a.toFun) : ∃ e : HomotopyEquiv X Y, e.toFun = f := by
  refine ⟨⟨f, a.invFun.comp b.toFun, ?_, ?_⟩, rfl⟩
  · rw [ContinuousMap.comp_assoc, h]; exact a.left_inv
  · have h1 : ((b.invFun.comp b.toFun).comp (f.comp (a.invFun.comp b.toFun))).Homotopic
        ((ContinuousMap.id Y).comp (f.comp (a.invFun.comp b.toFun))) :=
      b.left_inv.comp (.refl _)
    have h2 : (b.invFun.comp b.toFun).comp (f.comp (a.invFun.comp b.toFun))
        = b.invFun.comp ((a.toFun.comp a.invFun).comp b.toFun) := by
      rw [← h]; rfl
    have h3 : (b.invFun.comp ((a.toFun.comp a.invFun).comp b.toFun)).Homotopic
        (b.invFun.comp ((ContinuousMap.id B).comp b.toFun)) :=
      (ContinuousMap.Homotopic.refl _).comp (a.right_inv.comp (.refl _))
    rw [h2] at h1
    exact (h1.symm.trans h3).trans b.left_inv

/-- The affine embedding with a given frame. -/
private noncomputable def aff {d m : ℕ} (p : Fr d m) : Emb d m :=
  ⟨fun x => p.1 + p.2.1 x, by
    have hd : ∀ x, fderiv ℝ (fun x => p.1 + p.2.1 x) x = p.2.1 := fun x => by
      rw [fderiv_const_add]; exact p.2.1.fderiv
    refine ⟨contDiff_const.add p.2.1.contDiff, ?_, fun x => by rw [hd]; exact p.2.2⟩
    have h1 : Topology.IsEmbedding p.2.1 :=
      (LinearMap.isClosedEmbedding_of_injective (f := (p.2.1 : Euc d →ₗ[ℝ] Euc m))
        (LinearMap.ker_eq_bot.2 p.2.2)).isEmbedding
    exact (Homeomorph.addLeft p.1).isEmbedding.comp h1⟩

private lemma frame_aff {d m : ℕ} (p : Fr d m) : frame (aff p) = p := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [frame, aff]
  · change fderiv ℝ (fun x => p.1 + p.2.1 x) 0 = p.2.1
    rw [fderiv_const_add]; exact p.2.1.fderiv

private noncomputable abbrev ind (d m : ℕ) : TopologicalSpace (Emb d m) :=
  TopologicalSpace.induced frame inferInstance

private lemma cont_iff {d m : ℕ} {Z : Type} [TopologicalSpace Z] (g : Z → Space (ind d m)) :
    Continuous g ↔ Continuous fun z => frame (g z) := continuous_induced_rng

private noncomputable def affS {d m : ℕ} : Fr d m → Space (ind d m) := aff

private lemma induced_reasonable (d m : ℕ) : Reasonable (ind d m) := by
  have hf : Continuous (fun f : Space (ind d m) => frame f) := (cont_iff id).1 continuous_id
  have hs : Continuous (affS (d := d) (m := m)) := by
    refine (cont_iff _).2 ?_
    have : (fun p : Fr d m => frame (affS p)) = id := funext frame_aff
    rw [this]; exact continuous_id
  refine ⟨⟨⟨_, hf⟩, ⟨_, hs⟩, ?_, ?_⟩, fun f => rfl⟩
  · classical
    let H : I × Space (ind d m) → Space (ind d m) := fun q =>
      if q.1 = 1 then q.2 else aff (frame q.2)
    have hH : Continuous H := by
      refine (cont_iff H).2 ?_
      have : (fun q => frame (H q)) = fun q => frame q.2 := by
        funext q
        by_cases h : q.1 = 1
        · rw [show H q = q.2 from if_pos h]
        · rw [show H q = aff (frame q.2) from if_neg h]; exact frame_aff _
      rw [this]; exact hf.comp continuous_snd
    exact ⟨⟨⟨H, hH⟩, fun x => if_neg zero_ne_one, fun x => if_pos rfl⟩⟩
  · have : (ContinuousMap.comp ⟨_, hf⟩ ⟨_, hs⟩ : C(Fr d m, Fr d m)) = ContinuousMap.id _ := by
      ext1 p; exact frame_aff p
    rw [this]

end P447815

open ContinuousMap in
theorem OMA.solution : type_of% @OMA.S_mo_447815_c2.main := by
  intro d m
  refine ⟨P447815.induced_reasonable d m, ?_, ?_⟩
  · rintro T ⟨a, ha⟩
    have h : @Continuous _ _ T _ (OMA.S_mo_447815_c2.frame (d := d) (m := m)) := by
      have := a.toFun.continuous
      rwa [show (a.toFun : _ → _) = OMA.S_mo_447815_c2.frame from funext ha] at this
    exact continuous_iff_le_induced.1 h
  · intro T T' a b ha hb
    constructor
    · refine ⟨a.trans b.symm, ?_⟩
      have := b.right_inv.comp (ContinuousMap.Homotopic.refl a.toFun)
      rw [ContinuousMap.id_comp] at this
      exact this
    · intro h
      let f : C(OMA.S_mo_447815_c2.Space T, OMA.S_mo_447815_c2.Space T') :=
        ⟨fun x => x, continuous_id_iff_le.2 h⟩
      obtain ⟨e, he⟩ := P447815.two_of_three a b f (by
        ext1 x; exact (hb x).trans (ha x).symm)
      exact ⟨e, fun x => by rw [he]; rfl⟩
