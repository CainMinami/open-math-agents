import OMAStatements.S_mo_176222_c2

noncomputable section
open OMA.S_mo_176222_c2

private theorem tabFinite (n : ℕ) (d : YoungDiagram) : Finite (Tab n d) := by
  induction n generalizing d with
  | zero => rw [Tab]; infer_instance
  | succ n ih =>
    rw [Tab]
    let : ∀ a : Parents d, Finite (Tab n a.val) := fun a => ih a.val
    infer_instance

private theorem inhabitedTab (n : ℕ) (d : YoungDiagram) (h : d.cells.card = n) :
    Nonempty (Tab n d) := by
  induction n generalizing d with
  | zero =>
    rw [Tab]
    exact ⟨⟨(), Finset.card_eq_zero.mp h⟩⟩
  | succ n ih =>
    obtain ⟨b, hb, hmax⟩ := Finset.exists_maximalFor id d.cells
      (Finset.card_pos.mp (by omega))
    let c : YoungDiagram := ⟨d.cells.erase b, by
      intro x y hxy hy
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_erase.mpr
      refine ⟨?_, d.isLowerSet hxy hmem⟩
      intro he
      subst y
      exact hne (le_antisymm (hmax hmem hxy) hxy)⟩
    have hc : c.cells.card = n := by
      change (d.cells.erase b).card = n
      rw [Finset.card_erase_of_mem hb, h, Nat.add_sub_cancel]
    have hs : Step c d := ⟨Finset.erase_subset _ _, by rw [hc, h]⟩
    rw [Tab]
    exact ⟨⟨⟨c, hs⟩, (ih c hc).some⟩⟩

private theorem countPaths (n : ℕ) (d : YoungDiagram) :
    (Nat.card (Tab n d) : ℚ) = (up ^ n) vacuum d := by
  induction n generalizing d with
  | zero =>
    rw [Tab, pow_zero, Module.End.one_apply]
    by_cases h : d.cells = ∅
    · simp [vacuum, h]
    · simp [vacuum, h]
  | succ n ih =>
    let : ∀ a : Parents d, Finite (Tab n a.val) := fun a => tabFinite n a.val
    rw [Tab, Nat.card_sigma, Nat.cast_sum, pow_succ', Module.End.mul_apply]
    exact Finset.sum_congr rfl fun a _ => ih a.val

private abbrev Blocks (n : ℕ) (d : YoungDiagram) := ∀ a : Parents d, V n a.val

private def splitTab (n : ℕ) (d : YoungDiagram) :
    V (n+1) d ≃ₗ[ℚ] Blocks n d :=
  LinearEquiv.piCurry ℚ (κ := fun a : Parents d => Tab n a.val) (fun _ _ => ℚ)

private def diagonal (n : ℕ) (d : YoungDiagram) :
    A n →ₐ[ℚ] Module.End ℚ (Blocks n d) where
  toFun x := LinearMap.pi fun a : Parents d =>
    (x a.val).comp (LinearMap.proj a)
  map_zero' := by apply LinearMap.ext; intro v; funext a t; rfl
  map_one' := by apply LinearMap.ext; intro v; funext a t; rfl
  map_add' x y := by apply LinearMap.ext; intro v; funext a t; rfl
  map_mul' x y := by apply LinearMap.ext; intro v; funext a t; rfl
  commutes' r := by apply LinearMap.ext; intro v; funext a t; rfl

private def branch (n : ℕ) : A n →ₐ[ℚ] A (n+1) :=
  AlgHom.pi fun d =>
    (LinearEquiv.conjAlgEquiv ℚ (splitTab n d).symm).toAlgHom.comp (diagonal n d)

theorem OMA.solution : type_of% @OMA.S_mo_176222_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨branch n, fun d => ⟨splitTab n d, ?_⟩⟩
    intro x v a
    change splitTab n d ((splitTab n d).symm
      (diagonal n d x (splitTab n d v))) a = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  · intro d
    let n := d.cells.card
    let : Nonempty (Tab n d) := inhabitedTab n d rfl
    let : Finite (Tab n d) := tabFinite n d
    refine ⟨inferInstance, ?_⟩
    constructor
    · exact ⟨⟨0, fun _ => 1, fun h =>
        zero_ne_one (congrFun h (Classical.choice ‹Nonempty (Tab n d)›))⟩⟩
    intro v hv w
    classical
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
    change v t ≠ 0 at ht
    let L : Module.End ℚ (V n d) :=
      (LinearMap.proj t).smulRight ((v t)⁻¹ • w)
    refine ⟨Function.update (0 : A n) d L, ?_⟩
    rw [Function.update_self]
    change v t • ((v t)⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
  · intro p hp
    have rank (k : ℕ) : (p k).cells.card = (p 0).cells.card + k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [(hp k).2, ih, Nat.add_assoc]
    constructor
    · apply congrArg PowerSeries.mk
      funext k
      rw [rank k]
      let : Finite (Tab ((p 0).cells.card + k) (p k)) := tabFinite _ _
      let : Fintype (Tab ((p 0).cells.card + k) (p k)) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Module.finrank_pi]
    · apply congrArg PowerSeries.mk
      funext k
      rw [countPaths, rank k, Nat.add_comm, pow_add, Module.End.mul_apply]

end
