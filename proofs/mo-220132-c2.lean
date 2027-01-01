import OMAStatements.S_mo_220132_c2

open OMA.S_mo_220132_c2 Topology TopologicalSpace
open scoped Quaternion
namespace DoubleCover

private theorem evenly (x : ℝ) : IsEvenlyCovered (Prod.fst : M → ℝ) x G := by
  refine ⟨inferInstance, Set.univ, trivial, isOpen_univ, by simp, ?_⟩
  let H : ↥((Prod.fst : M → ℝ) ⁻¹' (Set.univ : Set ℝ)) ≃ₜ ↥(Set.univ : Set ℝ) × G :=
    { toFun := fun p => (⟨p.val.1, trivial⟩, p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2), trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨H, fun _ => rfl⟩

theorem cover : ManifoldCover := by
  have h : IsCoveringMap (Prod.fst : M → ℝ) :=
    fun x => (evenly x).to_isEvenlyCovered_preimage
  choose e he _ using (show IsLocalHomeomorph (Prod.fst : M → ℝ) from h.isLocalHomeomorph)
  refine ⟨inferInstance, inferInstance, ⟨⟨Set.univ, e, he, fun _ => trivial⟩⟩,
    h, evenly, by simp [G, Fintype.card_perm], isQuotientMap_fst, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : G × G => p.1 * p.2) := continuous_of_discreteTopology
    exact continuous_snd.fst.prodMk (hc.comp (continuous_fst.prodMk continuous_snd.snd))
  · intro p
    simp [deck]
  · intro g k p
    simp [deck, mul_assoc]
  · rintro ⟨x,i⟩ ⟨y,j⟩
    change x = y ↔ _
    constructor
    · rintro rfl
      refine ⟨j * i⁻¹, by simp [deck], ?_⟩
      intro g hg
      exact (eq_mul_inv_iff_mul_eq).mpr (congrArg Prod.snd hg)
    · rintro ⟨g,hg,_⟩
      exact congrArg Prod.fst hg

private theorem act_mul {K : Type} (g h : G) (v : V K) :
    rho g (rho h v) = rho (g * h) v := rfl

private theorem act_one {K : Type} (v : V K) : rho 1 v = v := rfl

private def coord {K : Type} (i : G) (p : M × V K) : ℝ × V K :=
  (p.1.1, rho (transition i p.1.2) p.2)

private theorem descends {K : Type} (i : G) (p q : M × V K) (h : diagonal K p q) :
    coord i p = coord i q := by
  obtain ⟨g,rfl⟩ := h
  simp only [coord, deck, act_mul, transition, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

private theorem coord_cont (K : Type) [TopologicalSpace K] (i : G) :
    Continuous (coord (K := K) i) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h : Continuous (fun q : M × V K => (q.1.1, rho (transition i p.1.2) q.2)) :=
    continuous_fst.fst.prodMk (continuous_pi fun a =>
      (continuous_apply ((transition i p.1.2).symm a)).comp continuous_snd)
  apply h.continuousAt.congr
  have hs : IsOpen {q : M × V K | q.1.2 = p.1.2} :=
    (isOpen_discrete {p.1.2}).preimage continuous_fst.snd
  filter_upwards [hs.mem_nhds (show p ∈ {q : M × V K | q.1.2 = p.1.2} from rfl)] with q hq
  change q.1.2 = p.1.2 at hq
  simp only [coord, hq]

private def frame (K : Type) [TopologicalSpace K] (i : G) :
    Associated K ≃ₜ ℝ × V K where
  toFun := Quot.lift (coord i) (descends i)
  invFun := fun xv => Quot.mk _ ((xv.1,i),xv.2)
  left_inv := by
    intro p
    refine Quot.inductionOn p ?_
    rintro ⟨⟨x,j⟩,v⟩
    apply Quot.sound
    refine ⟨(transition i j)⁻¹, ?_⟩
    change ((x,j),v) = ((x,(transition i j)⁻¹ * i),rho _ (rho (transition i j) v))
    rw [act_mul, inv_mul_cancel, act_one]
    simp [transition, mul_assoc]
  right_inv := by
    rintro ⟨x,v⟩
    change (x,rho (transition i i) v) = (x,v)
    rw [transition, mul_inv_cancel, act_one]
  continuous_toFun := continuous_quot_lift _ (coord_cont K i)
  continuous_invFun :=
    continuous_quot_mk.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

theorem reduction (K : Type) [NormedDivisionRing K] : Reduction K := by
  constructor
  · intro g
    let L : V K ≃ₗ[K] V K :=
      { toFun := rho g
        invFun := rho g⁻¹
        left_inv := fun v => by rw [act_mul, inv_mul_cancel, act_one]
        right_inv := fun v => by rw [act_mul, mul_inv_cancel, act_one]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨L, fun v => ⟨rfl, g.symm.sum_comp (fun a => ‖v a‖ ^ 2)⟩⟩
  · refine ⟨frame K, fun i => i⁻¹, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro i j
      simp [transition, ← mul_assoc]
    · intro i j p
      refine Quot.inductionOn p ?_
      rintro ⟨⟨x,k⟩,v⟩
      change rho i⁻¹ (rho (transition i k) v) = rho j⁻¹ (rho (transition j k) v)
      simp [act_mul, transition, ← mul_assoc]

private abbrev swap : G := Equiv.swap 0 1

private theorem swap_ne : swap ≠ 1 := by
  intro h
  have e := DFunLike.congr_fun h 0
  simp [swap] at e

private theorem casesG (g : G) : g = 1 ∨ g = swap := by
  have h : ({swap, 1} : Finset G) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair swap_ne, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have hg : g ∈ ({swap, 1} : Finset G) := h.symm ▸ Finset.mem_univ g
  simpa [or_comm] using hg

theorem splits (K : Type) [NormedDivisionRing K] (h : (2 : K) ≠ 0) : Splits K := by
  have : NeZero (2 : K) := ⟨h⟩
  let D : V K ≃ₗ[K] K × K :=
    { toFun := fun v => (v 0 + v 1, v 0 - v 1)
      invFun := fun p => ![(p.1 + p.2) / 2, (p.1 - p.2) / 2]
      map_add' := by
        intro v w
        ext <;> simp <;> abel
      map_smul' := by
        intro a v
        ext <;> simp [mul_add, mul_sub]
      left_inv := by
        intro v
        funext i
        fin_cases i <;> simp
      right_inv := by
        rintro ⟨a,b⟩
        apply Prod.ext
        · change (a+b)/2 + (a-b)/2 = a
          rw [← add_div, div_eq_iff h, mul_two]
          abel
        · change (a+b)/2 - (a-b)/2 = b
          rw [← sub_div, div_eq_iff h, mul_two]
          abel }
  refine ⟨D, fun g v => ?_⟩
  rcases casesG g with rfl | rfl
  · rw [act_one, if_pos rfl]
  · rw [if_neg swap_ne]
    change (v 1 + v 0, v 1 - v 0) = (v 0 + v 1, -(v 0 - v 1))
    rw [add_comm, neg_sub]

theorem quaternion : QuaternionCoordinates := by
  let e : ℍ ≃+ ℂ × ℂ :=
    { toFun := fun q => (⟨q.re,q.imI⟩, ⟨q.imJ,q.imK⟩)
      invFun := fun p => ⟨p.1.re,p.1.im,p.2.re,p.2.im⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨e, fun z q => ?_⟩
  have formula (u : ℍ) : e u = (⟨u.re,u.imI⟩, ⟨u.imJ,u.imK⟩) := rfl
  rw [formula, formula]
  apply Prod.ext <;> apply Complex.ext <;> simp

theorem detBit (i j : G) :
    ((transition i j).permMatrix ℝ).det = (-1 : ℝ) ^ (liftSign i j) ∧
    ((transition i j).permMatrix ℂ).det = (-1 : ℂ) ^ (liftSign i j) := by
  unfold liftSign bit
  rcases casesG (transition i j) with h | h
  · simp [h]
  · rw [h, if_neg swap_ne]
    norm_num [Matrix.det_permutation, swap, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

theorem oddTransition : ∃ i j, ((transition i i).permMatrix ℝ).det = 1 ∧
    ((transition i j).permMatrix ℝ).det = -1 ∧
    ((transition i j).permMatrix ℂ).det = -1 := by
  refine ⟨swap, 1, ?_⟩
  simp [transition, swap, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

theorem representatives : NonzeroRepresentatives := by
  refine ⟨swap, 1, ?_⟩
  norm_num [q₁, c₁, w₁, liftSign, bit, transition, mul_inv_eq_one, swap_ne, Ne.symm swap_ne]

theorem two_ne : (2 : ℍ) ≠ 0 := by
  rw [← one_add_one_eq_two]
  intro h
  have hr := congrArg (fun q : ℍ => q.re) h
  change (1 : ℝ) + 1 = 0 at hr
  norm_num at hr

private theorem bockstein (i j k : G) :
    2 * c₁ i j k = liftSign j k - liftSign i k + liftSign i j := by
  simp only [c₁, liftSign, bit, transition, mul_inv_eq_one]
  rcases casesG i with rfl | rfl <;> rcases casesG j with rfl | rfl <;>
    rcases casesG k with rfl | rfl <;> norm_num [swap_ne, Ne.symm swap_ne]

private theorem closed (i j k l : G) :
    c₁ j k l - c₁ i k l + c₁ i j l - c₁ i j k = 0 := by
  linarith only [bockstein j k l, bockstein i k l, bockstein i j l, bockstein i j k]

theorem vanishing : ClassesVanish := by
  refine ⟨bockstein, ⟨w₁ 1, ?_⟩, ⟨c₁ 1, ?_⟩, ⟨q₁ 1, ?_⟩⟩
  · intro i j
    have h := congrArg (fun z : ℤ => (z : ZMod 2)) (bockstein 1 i j)
    have two : (2 : ZMod 2) = 0 := by decide
    simp only [Int.cast_mul, Int.cast_ofNat, two, zero_mul, Int.cast_add, Int.cast_sub] at h
    unfold w₁
    linear_combination -h
  · intro i j k
    linarith only [closed 1 i j k]
  · intro i j k l m
    unfold q₁
    linear_combination -(c₁ k l m) * closed 1 i j k - (c₁ 1 i j) * closed j k l m

end DoubleCover

open DoubleCover in
theorem OMA.solution : type_of% @OMA.S_mo_220132_c2.main :=
  ⟨cover, detBit, oddTransition, reduction ℝ, reduction ℂ, reduction ℍ,
    splits ℝ (by norm_num), splits ℂ (by norm_num), splits ℍ two_ne,
    quaternion, representatives, vanishing⟩
