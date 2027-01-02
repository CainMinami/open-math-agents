import OMAStatements.S_mo_383403_c2

open Filter Topology
open OMA.S_mo_383403_c2

namespace CycleExpansion

noncomputable section
open scoped Classical
variable {ι : Type} (w : ι → ℂ)

def term (D : ι →₀ ℕ) : ℂ := D.prod fun x m => w x ^ m

def part (S : Finset ι) (D : ι →₀ ℕ) : ℂ :=
  if D.support ⊆ S then term w D else 0

lemma bound (S : Finset ι) (D : ι →₀ ℕ) : ‖part w S D‖ ≤ ‖term w D‖ := by
  unfold part
  split <;> simp

lemma single (x : ι) (m : ℕ) : term w (Finsupp.single x m) = w x ^ m := by
  exact Finsupp.prod_single_index (pow_zero _)

variable {w} (h : Summable fun D => ‖term w D‖)
include h

lemma finiteExpansion (S : Finset ι) :
    ∏ x ∈ S, (1 - w x)⁻¹ = ∑' D, part w S D := by
  classical
  have hs (T : Finset ι) : Summable (part w T) :=
    Summable.of_norm_bounded h (bound w T)
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, tsum_eq_single 0]
    · simp [part, term]
    · intro D hD
      simp [part, hD]
  | @insert x S hx ih =>
    have hw : ‖w x‖ < 1 := by
      exact summable_geometric_iff_norm_lt_one.mp (by
        simpa only [Function.comp_def, single] using
          h.of_norm.comp_injective (Finsupp.single_injective x))
    have hn : 1 - w x ≠ 0 := sub_ne_zero.mpr (by
      intro e
      rw [← e, norm_one] at hw
      exact lt_irrefl _ hw)
    let T := insert x S
    let shift := fun D : ι →₀ ℕ => Finsupp.single x 1 + D
    have hi : Function.Injective shift := fun _ _ e => add_left_cancel e
    let g := fun D => part w T D - part w S D
    have hr : Function.support g ⊆ Set.range shift := by
      intro D hD
      have hxD : x ∈ D.support := by
        by_contra h0
        have eq : D.support ⊆ T ↔ D.support ⊆ S := by
          constructor
          · intro ht y hy
            exact (Finset.mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction)
          · exact fun ht => ht.trans (Finset.subset_insert _ _)
        exact hD (by simp [g, part, eq])
      have le : Finsupp.single x 1 ≤ D :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hxD))
      exact ⟨D - Finsupp.single x 1, add_tsub_cancel_of_le le⟩
    have step (D : ι →₀ ℕ) : g (shift D) = w x * part w T D := by
      have ht : term w (shift D) = w x * term w D := by
        unfold shift term
        rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        change term w (Finsupp.single x 1) * term w D = w x * term w D
        rw [single, pow_one]
      have he : (shift D).support = {x} ∪ D.support := by
        simp [shift, Finsupp.support_add_eq_union]
      have hm : x ∈ T := Finset.mem_insert_self _ _
      simp only [g, part, he, Finset.union_subset_iff, Finset.singleton_subset_iff,
        hm, hx, true_and, false_and, if_false, sub_zero, ht]
      split <;> simp
    have eq : w x * (∑' D, part w T D) =
        (∑' D, part w T D) - ∑' D, part w S D := by
      rw [← tsum_mul_left, ← (hs T).tsum_sub (hs S)]
      exact (tsum_congr fun D => (step D).symm).trans (hi.tsum_eq hr)
    rw [Finset.prod_insert hx, ih]
    change _ = ∑' D, part w T D
    have he : (∑' D, part w S D) = (1 - w x) * ∑' D, part w T D := by
      rw [sub_mul, one_mul, eq, sub_sub_cancel]
    rw [he, inv_mul_cancel_left₀ hn]

lemma expansion : HasProd (fun x => (1 - w x)⁻¹) (∑' D, term w D) := by
  have ht : Tendsto (fun S => ∑' D, part w S D) atTop (𝓝 (∑' D, term w D)) := by
    refine tendsto_tsum_of_dominated_convergence h (fun D => ?_)
      (Eventually.of_forall (bound w))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop D.support] with S hS
    exact (if_pos hS).symm
  exact ht.congr' (Eventually.of_forall fun S => (finiteExpansion h S).symm)

lemma subproduct {κ : Type} {i : κ → ι} (hi : Function.Injective i) :
    Multipliable (fun x => (1 - w (i x))⁻¹) := by
  apply (expansion (w := w ∘ i) _).multipliable
  have hs := h.comp_injective (Finsupp.mapDomain_injective (M := ℕ) hi)
  simpa only [Function.comp_def, term, Finsupp.prod_mapDomain_index_inj hi] using hs

end
end CycleExpansion

open CycleExpansion

theorem OMA.solution : type_of% @OMA.S_mo_383403_c2.main := by
  intro W _ s h
  let P : ℕ →* ℂ :=
    { toFun := fun n => (n : ℂ) ^ (-s)
      map_one' := by simp
      map_mul' := fun m n => by
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow] }
  let w := fun x => P (residueSize W x)
  have e (D : EffectiveCycle W) : (cycleNorm W D : ℂ) ^ (-s) = term w D := by
    change P (cycleNorm W D) = _
    simp only [cycleNorm, term, Finsupp.prod, map_prod, map_pow, w]
  simp_rw [e] at h ⊢
  apply (expansion h).sigma
  intro p
  exact (subproduct h (i := Sigma.mk p) sigma_mk_injective).hasProd
