import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1_H1_R1
import Mathlib

/-! Triangle removal in the shadow of a linear triple system.
Credit: @djinyus for the formulation in terms of families on six points.
-/

open Filter Finset SimpleGraph

namespace LooseTriangles

variable {n : ℕ} (T : Finset (Finset (Fin n)))

private def shadow : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ A ∈ T, x ∈ A ∧ y ∈ A
  symm := by
    constructor
    rintro x y ⟨hne,A,hA,hx,hy⟩
    exact ⟨hne.symm,A,hA,hy,hx⟩
  loopless := by constructor; intro x h; exact h.1 rfl

private def families :=
  (T.powersetCard 3).filter fun F => (F.biUnion id).card = 6

private theorem cover
    (size : ∀ A ∈ T, A.card = 3)
    (lin : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    {D : Finset (Fin n)} (hD : (shadow T).IsNClique 3 D) (hout : D ∉ T) :
    ∃ F ∈ families T, D ⊆ F.biUnion id := by
  obtain ⟨hd,hc⟩ := hD
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
  obtain ⟨-,A,hA,xa,ya⟩ := hd (by simp : x ∈ ({x,y,z} : Finset _)) (by simp) hxy
  obtain ⟨-,B,hB,yb,zb⟩ := hd (by simp : y ∈ ({x,y,z} : Finset _)) (by simp) hyz
  obtain ⟨-,C,hC,xc,zc⟩ := hd (by simp : x ∈ ({x,y,z} : Finset _)) (by simp) hxz
  have a := size A hA
  have b := size B hB
  have c := size C hC
  have miss (U : Finset (Fin n)) (hu : U ∈ T) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) : False := by
    have e : ({x,y,z} : Finset _) = U :=
      eq_of_subset_of_card_le (by simp [insert_subset_iff, singleton_subset_iff, hx,hy,hz]) (by rw [size U hu,hc])
    exact hout (e.symm ▸ hu)
  have ab : A ≠ B := by rintro rfl; exact miss A hA xa ya zb
  have ac : A ≠ C := by rintro rfl; exact miss A hA xa ya zc
  have bc : B ≠ C := by rintro rfl; exact miss B hB xc yb zb
  have inter {U V : Finset (Fin n)} (hu : U ∈ T) (hv : V ∈ T) (hne : U ≠ V)
      {w : Fin n} (hw : w ∈ U) (hw' : w ∈ V) : U ∩ V = {w} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw,hw'⟩))
      (by rw [card_singleton]; exact lin U hu V hv hne)).symm
  have s := card_union_add_card_inter A B
  rw [inter hA hB ab ya yb, card_singleton] at s
  have r := card_union_add_card_inter (A ∪ B) C
  rw [union_inter_distrib_right, inter hA hC ac xa xc, inter hB hC bc zb zc] at r
  simp [hxz] at r
  refine ⟨{A,B,C}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨by simp [insert_subset_iff, singleton_subset_iff, hA,hB,hC],
    card_eq_three.mpr ⟨A,B,C,ab,ac,bc,rfl⟩⟩, ?_⟩, ?_⟩
  · simp
    omega
  · simp [insert_subset_iff, singleton_subset_iff, xa,ya,zc]

private theorem count (k : ℕ) (hk : 0 < k)
    (size : ∀ A ∈ T, A.card = 3)
    (lin : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card ≤ 1)
    (big : n^2 < k*T.card) :
    triangleRemovalBound (1/(k:ℝ)) * n^3 ≤ (T.card : ℝ) + (families T).card * 64 := by
  classical
  have sub : T ⊆ (shadow T).cliqueFinset 3 := by
    intro A hA
    exact mem_cliqueFinset_iff.mpr ⟨fun _ hx _ hy hne => ⟨hne,A,hA,hx,hy⟩,size A hA⟩
  have far : (shadow T).FarFromTriangleFree (1/(k:ℝ)) := by
    apply farFromTriangleFree_of_disjoint_triangles T sub
    · intro A hA B hB hab x hx y hy
      exact card_le_one.mp (lin A hA B hB hab) x (mem_inter.mpr hx) y (mem_inter.mpr hy)
    · rw [Fintype.card_fin, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast big.le
  have h := far.le_card_cliqueFinset
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  let f := fun F : Finset (Finset (Fin n)) => (F.biUnion id).powerset
  have incl : (shadow T).cliqueFinset 3 ⊆ T ∪ (families T).biUnion f := by
    intro D hd
    by_cases hD : D ∈ T
    · exact mem_union_left _ hD
    obtain ⟨F,hF,hs⟩ := cover T size lin (mem_cliqueFinset_iff.mp hd) hD
    exact mem_union_right _ (mem_biUnion.mpr ⟨F,hF,mem_powerset.mpr hs⟩)
  have bd := card_biUnion_le_card_mul (families T) f 64 (by
    intro F hF
    dsimp [f]
    rw [card_powerset, (mem_filter.mp hF).2]
    decide)
  exact_mod_cast (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left bd _))

end LooseTriangles

open LooseTriangles in
theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro k hk
  have hk0 : 0 < k := by omega
  let δ := triangleRemovalBound (1/(k:ℝ))
  have hd : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (1/δ)
  have he := (div_lt_iff₀ hd).mp hL
  refine ⟨128*L, ?_⟩
  filter_upwards [eventually_ge_atTop (2*L+1)] with n hn
  intro T size lin big upper
  refine ⟨families T, ?_, ?_⟩
  · have hb := count T k hk0 size lin big
    have hn0 : 0 < n := by omega
    have hc : (n:ℝ)^3 < L * ((T.card : ℝ) + (families T).card * 64) := by
      calc
        _ < (L * δ) * (n:ℝ)^3 := lt_mul_of_one_lt_left (by positivity) he
        _ = (L:ℝ) * (δ * n^3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
    have hnat : n^3 < L*(T.card + (families T).card * 64) := by exact_mod_cast hc
    have ht : T.card ≤ n^2 := by nlinarith
    have hsmall : 2*L*T.card ≤ n^3 := by
      rw [show n^3 = n*n^2 by ring]
      exact Nat.mul_le_mul (by omega) ht
    nlinarith
  · intro F hF
    obtain ⟨h,hc⟩ := mem_filter.mp hF
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,hc⟩

