import OMAStatements.S_mo_433993_c2

-- Source: https://mathoverflow.net/questions/433993 (AspiringMat)
-- Credit: @PythonProgrammer77
-- A fixed-weight vertex has squared norm k. Project zero onto the convex
-- hull. Its positive coefficients identify a tight affine span, so this
-- point occurs in the finite list of feet. The center inequality follows
-- by averaging the affine part of each squared distance.
-- For the combinatorial bound, a k-set with i common coordinates splits
-- injectively into an i-set inside the reference set and a (k-i)-set outside.
open OMA.S_mo_433993_c2 Finset
open scoped RealInnerProductSpace
namespace LayerBounds
variable {d k n : ℕ} {S : Family d} {s : Vertex d}

lemma dot (s t : Vertex d) : ⟪point s, point t⟫ = ((s ∩ t).card : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [point, WithLp.ofLp_toLp, Real.inner_apply]
  rw [← sum_boole (s := univ) (p := fun i => i ∈ s ∩ t) (R := ℝ) |>.trans
    (show ((univ.filter (fun i => i ∈ s ∩ t)).card : ℝ) = ((s ∩ t).card : ℝ) by rw [show univ.filter (fun i => i ∈ s ∩ t) = s ∩ t by ext; simp])]
  apply sum_congr rfl
  intro i _
  simp [mul_ite, ← ite_and, and_comm]

lemma dot_self (hs : s.card = k) : ‖point s‖ ^ 2 = (k : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, dot, inter_self, hs]

lemma overlap (hs : s.card = k) (hk : ∀ t ∈ S, t.card = k) (i : ℕ) :
    (S.filter fun t => (s ∩ t).card = i).card ≤ k.choose i * (d-k).choose (k-i) := by
  let T := powersetCard i s ×ˢ powersetCard (k-i) sᶜ
  have ht : T.card = k.choose i * (d-k).choose (k-i) := by
    simp [T, card_product, card_powersetCard, card_compl, hs]
  rw [← ht]
  apply card_le_card_of_injOn (fun t => (s ∩ t, t \ s))
  · intro t h
    obtain ⟨ht,hi⟩ := mem_filter.mp h
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨inter_subset_left,hi⟩, mem_powersetCard.mpr ⟨?_,?_⟩⟩
    · intro j hj
      exact mem_compl.mpr (mem_sdiff.mp hj).2
    · have h := card_sdiff_add_card_inter t s
      rw [inter_comm,hi,hk t ht] at h
      change (t \ s).card = k - i
      omega
  · intro t _ u _ h
    have e := Prod.mk.inj h
    ext j
    have h1 := Finset.ext_iff.mp e.1 j
    have h2 := Finset.ext_iff.mp e.2 j
    simp only [mem_inter,mem_sdiff] at h1 h2
    tauto

lemma over_sum (hs : s.card = k) (hk : ∀ t ∈ S, t.card = k) (r : ℕ) :
    ∑ t ∈ S, ⟪point s, point t⟫ ≤ S.card * (r : ℝ) + excess d k r := by
  let f := fun t : Vertex d => (s ∩ t).card
  let g := fun i : ℕ => max ((i : ℝ) - r) 0
  have h : ∀ t ∈ S, f t ∈ range (k+1) := fun t _ =>
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq hs))
  calc
    _ ≤ ∑ t ∈ S, ((r : ℝ) + g (f t)) := by
      apply sum_le_sum
      intro t _
      rw [dot]
      exact sub_le_iff_le_add'.mp (le_max_left _ _)
    _ = S.card * (r : ℝ) + ∑ i ∈ range (k+1), ∑ t ∈ S with f t = i, g (f t) := by
      rw [sum_fiberwise_of_maps_to h, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro i _
      rw [sum_congr (s₂ := S.filter fun t => f t = i) rfl
        (g := fun _ => g i) (fun t ht => congrArg g (mem_filter.mp ht).2), sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
      exact_mod_cast overlap hs hk i

lemma off_diag (hs : s ∈ S) (hk : ∀ t ∈ S, t.card = k) :
    ∑ t ∈ S, ⟪point s, point t⟫ ≤ (S.card : ℝ) * k - (S.card - 1 : ℝ) := by
  have h : ∑ t ∈ S, ⟪point s, point t⟫ ≤
      ∑ t ∈ S, ((k : ℝ) - 1 + if s = t then (1 : ℝ) else 0) := by
    apply sum_le_sum
    intro t ht
    rw [dot]
    by_cases e : s = t
    · simp [e,hk t ht]
    · have hlt : (s ∩ t).card < k := by
        have he : (s ∩ t).card ≤ s.card := card_le_card inter_subset_left
        by_contra! h
        have e₁ := eq_of_subset_of_card_le inter_subset_left ((hk s hs).le.trans h)
        have e₂ := eq_of_subset_of_card_le inter_subset_right ((hk t ht).le.trans h)
        exact e (e₁.symm.trans e₂)
      rw [if_neg e,add_zero,le_sub_iff_add_le]
      exact_mod_cast hlt
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hs] at h
  linarith

lemma mean_le (hS : S.card = n) (hn : 0 < n) (B : ℝ)
    (hB : ∀ s ∈ S, ∑ t ∈ S, ⟪point s, point t⟫ ≤ B) :
    ‖mean S‖ ^ 2 ≤ B / n := by
  have hn' : (0 : ℝ) < n := by positivity
  rw [← real_inner_self_eq_norm_sq, mean, real_inner_smul_left, sum_inner]
  simp_rw [real_inner_smul_right, inner_sum]
  rw [hS, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _s ∈ S, (n : ℝ)⁻¹ * B := sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_left (hB s hs) (by positivity)
    _ = B := by rw [sum_const,nsmul_eq_mul,hS,mul_inv_cancel_left₀ hn'.ne']

lemma mean_bounds (hS : S.card = n) (hn : 0 < n) (hk : ∀ t ∈ S, t.card = k) :
    ‖mean S‖ ^ 2 ≤ (k : ℝ) - ((n : ℝ)-1)/n ∧
    ∀ r : ℕ, ‖mean S‖ ^ 2 ≤ (r : ℝ) + excess d k r / n := by
  have hn' : (0 : ℝ) < n := by positivity
  constructor
  · have h := mean_le hS hn _ (fun _ hs => off_diag hs hk)
    rwa [hS, sub_div, mul_div_cancel_left₀ _ hn'.ne'] at h
  · intro r
    have h := mean_le hS hn _ (fun s hs => over_sum (hk s hs) hk r)
    rwa [hS, add_div, mul_div_cancel_left₀ _ hn'.ne'] at h

lemma center_data (hne : S.Nonempty) :
    ∃ c : V d, c ∈ candidates S ∧
      (∀ s ∈ S, ⟪c,c⟫ ≤ ⟪c,point s⟫) ∧
      (∀ (x : V d) (b : ℝ), (∀ s ∈ S, b ≤ ⟪x,point s⟫) → b ≤ ⟪x,c⟫) := by
  classical
  let P := S.image point
  let K := convexHull ℝ (P : Set (V d))
  have hP : (P : Set (V d)).Nonempty := by
    obtain ⟨s,hs⟩ := hne
    exact ⟨point s,mem_image_of_mem _ hs⟩
  have hK : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨c,hc,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (K := K) hP.convexHull ((P.finite_toSet.isCompact_convexHull ℝ).isComplete) hK 0
  have hcP (p : V d) (hp : p ∈ P) : ⟪c,c⟫ ≤ ⟪c,p⟫ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hK hc).mp hmin p
      (subset_convexHull ℝ (P : Set (V d)) hp)
    rwa [zero_sub,inner_neg_left,inner_sub_right,neg_nonpos,sub_nonneg] at h
  rw [show K = _ from P.convexHull_eq (R := ℝ)] at hc
  obtain ⟨w,hw,hw1,he⟩ := hc
  rw [centerMass_eq_of_sum_1 _ _ hw1] at he
  change ∑ p ∈ P, w p • p = c at he
  have hav (x : V d) : ∑ p ∈ P, w p * ⟪x,p⟫ = ⟪x,c⟫ := by
    rw [← he,inner_sum]
    simp only [real_inner_smul_right]
  refine ⟨c, ?_, fun s hs => hcP _ (mem_image_of_mem _ hs), ?_⟩
  · have ht (p : V d) (hp : p ∈ P) (hwp : w p ≠ 0) : ⟪c,p⟫ = ⟪c,c⟫ := by
      have hz : ∑ y ∈ P, w y * (⟪c,y⟫ - ⟪c,c⟫) = 0 := by
        simp_rw [mul_sub]
        rw [sum_sub_distrib, hav, ← sum_mul,hw1,one_mul,sub_self]
      have h := (sum_eq_zero_iff_of_nonneg (fun y hy =>
        mul_nonneg (hw y hy) (sub_nonneg.mpr (hcP y hy)))).mp hz p hp
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hwp)
    obtain ⟨p,hp,hwp⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    have hp' := ht p hp hwp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    let T := S.filter fun s => ⟪c,point s⟫ = ⟪c,c⟫
    let L := Submodule.span ℝ ((fun s => point s - point a) '' (T : Set (Vertex d)))
    have hL : point a - c ∈ L := by
      suffices c - point a ∈ L from by simpa using L.neg_mem this
      have h : c - point a = ∑ y ∈ P, w y • (y - point a) := by
        simp_rw [smul_sub]
        rw [sum_sub_distrib, he, ← sum_smul, hw1, one_smul]
      rw [h]
      apply L.sum_mem
      intro y hy
      by_cases e : w y = 0
      · rw [e,zero_smul]; exact L.zero_mem
      have hh := ht y hy e
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
      exact L.smul_mem _ (Submodule.subset_span ⟨s,mem_filter.mpr ⟨hs,hh⟩,rfl⟩)
    have hproj : L.starProjection (point a) = point a - c := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hL
      rw [sub_sub_cancel]
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨s,hs,rfl⟩ := hz
        rw [inner_sub_right,(mem_filter.mp hs).2,hp',sub_self]
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
      | smul t x _ hx => rw [real_inner_smul_right,hx,mul_zero]
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,T),mem_product.mpr
      ⟨ha,mem_powerset.mpr (filter_subset _ _)⟩, ?_⟩,fun s hs => hcP _ (mem_image_of_mem _ hs)⟩
    change point a - L.starProjection (point a) = c
    rw [hproj,sub_sub_cancel]
  · intro x b hb
    rw [← hav x]
    calc
      b = ∑ p ∈ P, w p * b := by rw [← sum_mul, hw1, one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (hw p hp)
        obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
        exact hb s hs

lemma geometry (hne : S.Nonempty) (hk : ∀ t ∈ S, t.card = k) (hd : 0 < d) :
    ∃ c : V d, Center S c ∧ (∀ x, Center S x → x = c) ∧
      scores S = {‖mean S - c‖ ^ 2} ∧
      ‖mean S - c‖ ^ 2 ≤ ‖mean S‖ ^ 2 - (k : ℝ)^2 / d := by
  classical
  obtain ⟨c,hcan,hc,havg⟩ := center_data hne
  have hball : ∀ s ∈ S, ‖point s - c‖^2 ≤ (k : ℝ) - ‖c‖^2 := by
    intro s hs
    rw [norm_sub_sq_real, dot_self (hk s hs), real_inner_comm]
    linarith [hc s hs,real_inner_self_eq_norm_sq c]
  have hlower (x : V d) (r : ℝ) (hr : ∀ s ∈ S, ‖point s - x‖^2 ≤ r) :
      k - ‖c‖^2 + ‖x-c‖^2 ≤ r := by
    have h : ((k : ℝ) + ‖x‖^2 - r)/2 ≤ ⟪x,c⟫ := by
      apply havg
      intro s hs
      have h := hr s hs
      rw [norm_sub_sq_real, dot_self (hk s hs), real_inner_comm] at h
      linarith
    rw [norm_sub_sq_real]
    linarith
  have hmax (p : V d) (hp : p ∈ candidates S) : ⟪p,p⟫ + ‖p-c‖^2 ≤ ⟪c,c⟫ := by
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    linarith [havg p ⟪p,p⟫ (mem_filter.mp hp).2]
  refine ⟨c,⟨_,hball,fun x r hr => le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (hlower x r hr)⟩,?_,?_,?_⟩
  · rintro x ⟨r,hr,hlo⟩
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith [hlo c _ hball, hlower x r hr, norm_nonneg (x-c)]
  · have hf : (candidates S).filter (fun p => ∀ q ∈ candidates S, ⟪q,q⟫ ≤ ⟪p,p⟫) =
        {c} := by
      ext p
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hp,hp'⟩
        apply sub_eq_zero.mp
        apply norm_eq_zero.mp
        nlinarith [hmax p hp, hp' c hcan, norm_nonneg (p-c)]
      · rintro rfl
        exact ⟨hcan, fun q hq => by linarith [hmax q hq,sq_nonneg ‖q-p‖]⟩
    unfold scores
    simp only [hf,image_singleton]
  · let u : V d := point univ
    have hu : (k : ℝ) ≤ ⟪u,c⟫ := by
      apply havg
      intro s hs
      simp [u,dot,hk s hs]
    have hd' : 0 < (d : ℝ) := by positivity
    have hb : (k : ℝ)^2 / d ≤ ‖c‖^2 := by
      rw [div_le_iff₀ hd']
      have hx : ⟪u,u⟫ = (d : ℝ) := by unfold u; rw [dot]; simp
      have hy := real_inner_mul_inner_self_le u c
      rw [hx, real_inner_self_eq_norm_sq] at hy
      nlinarith [show 0 ≤ (k : ℝ) by positivity]
    have ha : ⟪c,c⟫ ≤ ⟪mean S,c⟫ := by
      rw [mean,real_inner_smul_left,sum_inner]
      have hn' : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hne
      rw [← div_eq_inv_mul,le_div_iff₀ hn',mul_comm]
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := S)
        (f := fun _ => ⟪c,c⟫) (g := fun s => ⟪point s,c⟫)
        (fun s hs => (hc s hs).trans_eq (real_inner_comm _ _))
    rw [norm_sub_sq_real]
    linarith [real_inner_self_eq_norm_sq c]

lemma one_card (hk : ∀ t ∈ S, t.card = k) (j : Fin d) :
    (S.filter (fun t => j ∈ t)).card ≤ (d-1).choose (k-1) := by
  have e : (powersetCard (k-1) (univ.erase j)).card = (d-1).choose (k-1) := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  rw [← e]
  apply card_le_card_of_injOn (fun t => t.erase j)
  · intro t ht
    obtain ⟨hs,hj⟩ := mem_filter.mp ht
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · exact erase_subset_erase _ (subset_univ _)
    · change (t.erase j).card = k - 1
      rw [card_erase_of_mem hj,hk t hs]
  · intro t ht u hu he
    simpa only [insert_erase (mem_filter.mp ht).2, insert_erase (mem_filter.mp hu).2]
      using congrArg (insert j) he

lemma full (hc : S.card = d.choose k) (hn : 0 < S.card) (hd : 0 < d)
    (hk : ∀ t ∈ S, t.card = k) : ‖mean S‖ ^ 2 ≤ (k : ℝ)^2 / d := by
  have hB : ∀ s ∈ S, ∑ t ∈ S, ⟪point s,point t⟫ ≤
      (k : ℝ) * ((d-1).choose (k-1) : ℝ) := by
    intro s hs
    have h (t : Vertex d) : ⟪point s,point t⟫ =
        ∑ j ∈ s, if j ∈ t then (1 : ℝ) else 0 := by
      rw [dot, sum_boole, show s.filter (fun j => j ∈ t) = s ∩ t by ext; simp]
    simp_rw [h]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j ∈ s, ((d-1).choose (k-1) : ℝ) := by
        apply sum_le_sum
        intro j _
        rw [sum_boole]
        exact_mod_cast one_card hk j
      _ = _ := by rw [sum_const,nsmul_eq_mul,hk s hs]
  have hh := mean_le rfl hn _ hB
  have he : d * (d-1).choose (k-1) * k = d.choose k * k * k := by
    cases d with
    | zero => omega
    | succ d =>
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, Nat.add_one_mul_choose_eq]
  have hr : (d : ℝ) * ((d-1).choose (k-1) : ℝ) * k = (S.card : ℝ) * k * k := by
    rw [hc]; exact_mod_cast he
  have hS : (0 : ℝ) < S.card := by positivity
  have hD : (0 : ℝ) < d := by positivity
  apply hh.trans_eq
  rw [div_eq_div_iff hS.ne' hD.ne']
  linarith

lemma layer_card (d k : ℕ) : (layer d k).card = d.choose k := by
  simp [layer, card_powersetCard]

lemma layer_iff : S ∈ powersetCard n (layer d k) ↔
    S.card = n ∧ ∀ t ∈ S, t.card = k := by
  rw [mem_powersetCard,and_comm]
  simp [layer,Finset.subset_iff]

lemma optimum (hk : k < d) (hn : 0 < n) (hle : n ≤ d.choose k) :
    ∃ S : Family d, S ∈ powersetCard n (layer d k) ∧ bound d k n ∈ scores S := by
  classical
  let W := powersetCard n (layer d k)
  let B := insert 0 (W.biUnion scores)
  have h : bound d k n ∈ B := max'_mem _ _
  rcases mem_insert.mp h with e|e
  · have hw : W.Nonempty := powersetCard_nonempty.mpr (by rwa [layer_card])
    obtain ⟨S,hS⟩ := hw
    obtain ⟨hc,hs⟩ := layer_iff.mp hS
    obtain ⟨c,_,_,he,_⟩ := geometry (card_pos.mp (hc.symm ▸ hn)) hs (by omega)
    have hh : ‖mean S - c‖^2 ∈ B := mem_insert_of_mem (mem_biUnion.mpr
      ⟨S,hS,by rw [he]; exact mem_singleton_self _⟩)
    have hh' : ‖mean S - c‖^2 ≤ bound d k n := le_max' _ _ hh
    refine ⟨S,hS,?_⟩
    rw [he, mem_singleton]
    exact le_antisymm (e.trans_le (sq_nonneg _)) hh'
  · exact mem_biUnion.mp e

end LayerBounds
open LayerBounds

theorem OMA.solution : type_of% @OMA.S_mo_433993_c2.main := by
  classical
  intro d k n hk hn hle
  have hd : 0 < d := by omega
  have hd' : (0 : ℝ) < d := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  constructor
  · intro S hS hs
    obtain ⟨c,hc,hu,he,_⟩ := geometry (card_pos.mp (by omega)) hs hd
    refine ⟨⟨c,hc,hu⟩,?_⟩
    intro x hx
    rw [hu x hx]
    apply le_max'
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    exact ⟨S,layer_iff.mpr ⟨hS,hs⟩,by rw [he]; exact mem_singleton_self _⟩
  obtain ⟨S,hS,hb⟩ := optimum hk hn hle
  obtain ⟨hcard,hs⟩ := layer_iff.mp hS
  have hp : 0 < S.card := by omega
  obtain ⟨c,hc,_,he,hdist⟩ := geometry (card_pos.mp hp) hs hd
  rw [he,mem_singleton] at hb
  obtain ⟨hb₁,hb₂⟩ := mean_bounds hcard hn hs
  have rest : (k : ℝ) - (k : ℝ)^2/d = (k : ℝ)*(d-(k : ℝ))/d := by
    field_simp
  have h₁ : bound d k n ≤ (k : ℝ) * (d - (k : ℝ)) / d - ((n : ℝ) - 1) / n := by
    linarith
  refine ⟨⟨S,c,hcard,hs,hc,hb.symm⟩,h₁,?_,?_,?_⟩
  · intro r
    linarith [hb₂ r]
  · intro en
    have h := full (hcard.trans en) hp hd hs
    linarith [sq_nonneg ‖mean S - c‖]
  · intro hk'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnon : 0 ≤ ((n : ℝ) - 1) / n := div_nonneg (sub_nonneg.mpr hn1) hn'.le
    apply lt_of_le_of_lt (h₁.trans (sub_le_self _ hnon))
    rw [div_lt_div_iff₀ hd' (by positivity)]
    have h := mul_nonneg (sub_nonneg.mpr hk1) hd'.le
    nlinarith [mul_nonneg (show (0:ℝ) ≤ k by positivity) h]
