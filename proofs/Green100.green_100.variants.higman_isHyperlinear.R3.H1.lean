import OMAReductions.R_Green100_green_100_variants_higman_isHyperlinear_R3
import Mathlib

/-! Finite model separation and mixing. -/

open Green100

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_Green100_green_100_variants_higman_isHyperlinear_R3.H1 := by
  classical
  intro I _ S hs hmix ht
  let m : (I → ℝ) × (I → ℝ) → I → ℝ := fun z i => (z.1 i + z.2 i) / 2
  have cm : Continuous m := by unfold m; fun_prop
  have closedMid (x y : I → ℝ) (hx : x ∈ closure S) (hy : y ∈ closure S) :
      m (x,y) ∈ closure S := by
    have hp : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
    exact (closure_minimal (t := m ⁻¹' closure S)
      (fun z hz => subset_closure (hmix _ hz.1 _ hz.2))
      (isClosed_closure.preimage cm)) hp
  have cv : Convex ℝ (closure S) := by
    intro x hx y hy a b ha hb hab
    let f : ℝ → I → ℝ := fun t => t • x + (1-t) • y
    have cf : Continuous f := by unfold f; fun_prop
    let K := f ⁻¹' closure S
    have ck : IsClosed K := isClosed_closure.preimage cf
    have pa : a ≤ 1 := by linarith
    have l : (Set.Icc 0 a ∩ K).Nonempty := ⟨0, ⟨le_rfl, ha⟩, by simpa [K, f] using hy⟩
    have r : (Set.Icc a 1 ∩ K).Nonempty := ⟨1, ⟨pa, le_rfl⟩, by simpa [K, f] using hx⟩
    obtain ⟨u, ⟨⟨hu, hua⟩, hku⟩, hmax⟩ :=
      (isCompact_Icc.inter_right ck).exists_isMaxOn l continuous_id.continuousOn
    obtain ⟨v, ⟨⟨hav, hv⟩, hkv⟩, hmin⟩ :=
      (isCompact_Icc.inter_right ck).exists_isMinOn r continuous_id.continuousOn
    have hm : (u+v)/2 ∈ K := by
      change f ((u+v)/2) ∈ closure S
      have he : f ((u+v)/2) = m (f u, f v) := by
        funext i
        simp only [m, f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he]
      exact closedMid _ _ hku hkv
    have heq : u = a := by
      rcases le_total ((u+v)/2) a with h | h
      · have e : (u+v)/2 ≤ u := isMaxOn_iff.mp hmax ((u+v)/2) ⟨⟨by linarith,h⟩,hm⟩
        linarith
      · have e : v ≤ (u+v)/2 := isMinOn_iff.mp hmin ((u+v)/2) ⟨⟨h,by linarith⟩,hm⟩
        linarith
    subst u
    rw [show b = 1 - a by linarith]
    exact hku
  let U : Set (I → ℝ) := Set.univ.pi (fun _ => Set.Iio 0)
  have op : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Iio
  have cu : Convex ℝ U := convex_pi (fun _ _ => convex_Iio 0)
  by_contra! hn
  have hd : Disjoint U (closure S) := by
    rw [Set.disjoint_left]
    intro x hx hxs
    obtain ⟨y, hy, hys⟩ := mem_closure_iff.mp hxs U op hx
    obtain ⟨i, hi⟩ := hn y hys
    exact hi.not_gt (hy i trivial)
  obtain ⟨L, t, hL, hS⟩ := geometric_hahn_banach_open cu op cv hd
  have hb : ∀ x : I → ℝ, (∀ i, x i ≤ 0) → L x ≤ t := by
    intro x hx
    have hmem : x ∈ closure U := by
      unfold U
      rw [closure_pi_set]
      intro i _
      rw [closure_Iio]
      exact hx i
    exact closure_minimal (t := {z | L z ≤ t}) (fun z hz => (hL z hz).le)
      (isClosed_le L.continuous continuous_const) hmem
  have ht0 : 0 ≤ t := by simpa using hb 0 (fun _ => le_rfl)
  let e : I → I → ℝ := fun i => Pi.single i 1
  let c : I → ℝ := fun i => L (e i)
  have rep (x : I → ℝ) : L x = ∑ i, c i * x i := by
    have hx : x = ∑ i, x i • e i := by
      funext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hnneg (i : I) : 0 ≤ c i := by
    by_contra! h
    let a := (t+1) / c i
    have ha : a < 0 := div_neg_of_pos_of_neg (by linarith) h
    have he : L (a • e i) ≤ t := hb _ fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg ha.le (by
        simp only [e, Pi.single_apply]
        split <;> norm_num)
    rw [map_smul, smul_eq_mul] at he
    change (t+1) / c i * c i ≤ t at he
    rw [div_mul_cancel₀ _ h.ne] at he
    linarith
  have hc : c ≠ 0 := by
    intro he
    obtain ⟨x,hx⟩ := hs
    have hx' := hS x (subset_closure hx)
    have hneg := hL (fun _ => -1) (fun _ _ => by change (-1 : ℝ) < 0; norm_num)
    rw [rep, he] at hx' hneg
    simp at hx' hneg
    linarith
  obtain ⟨x,hx,hv⟩ := ht c hnneg hc
  rw [← rep] at hv
  exact hv.not_ge (ht0.trans (hS x (subset_closure hx)))
