import OMAStatements.S_mo_381772_c2

namespace OMA.S_mo_381772_c2
noncomputable section

variable {a b c d t : ℂ} {e : Frame} {u v : V} {x y : W}

private def P (a b c d t : ℂ) := (t-a)*(t-d) - b*c

private lemma roots (hD : (a-d)^2 + 4*b*c ≠ 0) :
    ∃ r s : ℂ, r ≠ s ∧ ∀ t, P a b c d t = 0 ↔ t = r ∨ t = s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a-d)^2 + 4*b*c) (n := 2) (by decide)
  refine ⟨(a+d+z)/2, (a+d-z)/2, ?_, fun t => ?_⟩
  · intro h
    have hz0 : z = 0 := by linear_combination h
    exact hD (by rw [← hz, hz0]; norm_num)
  · have hf : P a b c d t = (t-(a+d+z)/2)*(t-(a+d-z)/2) := by
      unfold P
      linear_combination hz / 4
    rw [hf, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma simpleRoot (hD : (a-d)^2 + 4*b*c ≠ 0) (hp : P a b c d t = 0) :
    2*t-a-d ≠ 0 := by
  intro h
  apply hD
  unfold P at hp
  linear_combination (2*t-a-d)*h - 4*hp

private lemma first_ne (hb : b ≠ 0) (hx : x ≠ 0) (he : matrixMap a b c d x = t • x) :
    x.1 ≠ 0 := by
  intro h
  have h₁ : a*x.1 + b*x.2 = t*x.1 := congrArg Prod.fst he
  rw [h, mul_zero, zero_add, mul_zero] at h₁
  exact hx (Prod.ext h ((mul_eq_zero.mp h₁).resolve_left hb))

private lemma root_of_eigen (hb : b ≠ 0) (hx : x ≠ 0)
    (he : matrixMap a b c d x = t • x) : P a b c d t = 0 := by
  have h₁ : a*x.1 + b*x.2 = t*x.1 := congrArg Prod.fst he
  have h₂ : c*x.1 + d*x.2 = t*x.2 := congrArg Prod.snd he
  apply mul_left_cancel₀ (first_ne hb hx he)
  unfold P
  linear_combination -(t-d)*h₁ - b*h₂

private lemma proportional (hb : b ≠ 0) (hx : x ≠ 0)
    (he : matrixMap a b c d x = t • x) (hf : matrixMap a b c d y = t • y) :
    ∃ r : ℂ, y = r • x := by
  have h₁ : a*x.1 + b*x.2 = t*x.1 := congrArg Prod.fst he
  have h₂ : a*y.1 + b*y.2 = t*y.1 := congrArg Prod.fst hf
  let r := y.1 / x.1
  have hr : r*x.1 = y.1 := div_mul_cancel₀ _ (first_ne hb hx he)
  refine ⟨r, Prod.ext hr.symm ?_⟩
  change y.2 = r*x.2
  apply mul_left_cancel₀ hb
  linear_combination h₂ - r*h₁ + (a-t)*hr

private lemma tangent (hb : b ≠ 0) (hD : (a-d)^2 + 4*b*c ≠ 0)
    (hx : x ≠ 0) (he : matrixMap a b c d x = t • x) {s : ℂ}
    (hf : matrixMap a b c d y = t • y + s • x) :
    s = 0 ∧ ∃ r : ℂ, y = r • x := by
  have hp := root_of_eigen hb hx he
  have hn := simpleRoot hD hp
  have h₀ : a*x.1 + b*x.2 = t*x.1 := congrArg Prod.fst he
  have h₁ : a*y.1 + b*y.2 = t*y.1 + s*x.1 := congrArg Prod.fst hf
  have h₂ : c*y.1 + d*y.2 = t*y.2 + s*x.2 := congrArg Prod.snd hf
  have hs : s = 0 := by
    apply mul_right_cancel₀ (first_ne hb hx he)
    apply mul_right_cancel₀ hn
    unfold P at hp
    linear_combination -(t-d)*h₁ - b*h₂ - y.1*hp - s*h₀
  rw [hs, zero_smul, add_zero] at hf
  exact ⟨hs, proportional hb hx he hf⟩

private def leftPt (e : Frame) (x : W) : V := e.symm (x, 0)
private def rightPt (e : Frame) (x : W) : V := e.symm (0, x)

private lemma normal (hu : u ∈ lines e a b c d 0) (hv : v ∈ lines e a b c d 1)
    (huv : u + v ∈ lines e a b c d 2) :
    ∃ x, u = leftPt e x ∧ v = rightPt e x := by
  change (e u).2 = 0 at hu
  change (e v).1 = 0 at hv
  change (e (u+v)).2 - (e (u+v)).1 = 0 at huv
  simp only [map_add, Prod.snd_add, Prod.fst_add, hu, hv, zero_add, add_zero,
    sub_eq_zero] at huv
  refine ⟨(e u).1, e.injective ?_, e.injective ?_⟩
  · rw [leftPt, e.apply_symm_apply]
    exact Prod.ext rfl hu
  · rw [rightPt, e.apply_symm_apply]
    exact Prod.ext hv huv

private lemma degree (e : Frame) (x : W) :
    DegreeOne (leftPt e x) (rightPt e x) ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst x
    have h0 := h 1 0 (by simp [leftPt, show ((0 : W), (0 : W)) = (0 : V) from rfl])
    exact one_ne_zero h0.1
  · intro hx z w h
    have he := congrArg e h
    simp only [leftPt, rightPt, map_zero, map_add, map_smul, e.apply_symm_apply] at he
    simpa [Prod.ext_iff, smul_eq_zero, hx] using he

private lemma last_eval (e : Frame) (a b c d t : ℂ) (x : W) :
    leftPt e x + t • rightPt e x ∈ lines e a b c d 3 ↔
      matrixMap a b c d x = t • x := by
  change (e _).2 - matrixMap a b c d (e _).1 = 0 ↔ _
  rw [sub_eq_zero, eq_comm]
  simp [leftPt, rightPt]

private lemma radial (e : Frame) (x : W) (r : ℂ) :
    leftPt e (r • x) = r • leftPt e x ∧ rightPt e (r • x) = r • rightPt e x := by
  simp [leftPt, rightPt, ← map_smul, Prod.smul_mk]

private lemma regular (e : Frame) (hb : b ≠ 0) (hD : (a-d)^2 + 4*b*c ≠ 0) :
    Transverse (lines e a b c d) := by
  intro u v t hdeg _ _ hi du dv s hu hv huv hlast
  obtain ⟨x, rfl, rfl⟩ := normal hi.1 hi.2.1 hi.2.2.1
  obtain ⟨y, rfl, rfl⟩ := normal hu hv huv
  have he := (last_eval e a b c d t x).mp hi.2.2.2
  have hf : matrixMap a b c d y = t • y + s • x := by
    change (e _).2 - matrixMap a b c d (e _).1 = 0 at hlast
    rw [sub_eq_zero] at hlast
    simpa [leftPt, rightPt] using hlast.symm
  obtain ⟨hs, r, rfl⟩ := tangent hb hD ((degree e x).mp hdeg) he hf
  exact ⟨hs, r, radial e x r⟩

private def eigenPt (a b t : ℂ) : W := (b,t-a)

private lemma eigen (hp : P a b c d t = 0) :
    matrixMap a b c d (eigenPt a b t) = t • eigenPt a b t := by
  refine Prod.ext ?_ ?_
  · change a*b + b*(t-a) = t*b
    ring
  · change c*b + d*(t-a) = t*(t-a)
    unfold P at hp
    linear_combination -hp

private def point (e : Frame) (a b t : ℂ) : Submodule ℂ (V × V) × ℂ :=
  let x := eigenPt a b t
  (Submodule.span ℂ {(leftPt e x, rightPt e x)}, t)

private lemma unique_point (hb : b ≠ 0) (hx : x ≠ 0)
    (he : matrixMap a b c d x = t • x) (e : Frame) :
    (Submodule.span ℂ {(leftPt e x, rightPt e x)}, t) = point e a b t := by
  have hn : eigenPt a b t ≠ 0 := fun h => hb (congrArg Prod.fst h)
  obtain ⟨r, hr⟩ := proportional hb hn (eigen (root_of_eigen hb hx he)) he
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hr
    exact hx hr
  obtain ⟨h₁,h₂⟩ := radial e (eigenPt a b t) r
  rw [hr, h₁, h₂]
  exact congrArg (fun p => (p,t)) (Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr hr0) (leftPt e (eigenPt a b t), rightPt e (eigenPt a b t)))

private lemma nontrivialMarks (h₀ : a*d - b*c ≠ 0) (h₁ : (a-1)*(d-1) - b*c ≠ 0)
    (hp : P a b c d t = 0) : t ≠ 0 ∧ t ≠ 1 := by
  unfold P at hp
  constructor
  · rintro rfl
    apply h₀
    linear_combination hp
  · rintro rfl
    apply h₁
    linear_combination hp

private lemma realize (e : Frame) (hb : b ≠ 0)
    (h₀ : a*d - b*c ≠ 0) (h₁ : (a-1)*(d-1) - b*c ≠ 0)
    (hp : P a b c d t = 0) : point e a b t ∈ MarkedFiber (lines e a b c d) := by
  let x := eigenPt a b t
  have hx : x ≠ 0 := fun h => hb (congrArg Prod.fst h)
  obtain ⟨ht, ht'⟩ := nontrivialMarks h₀ h₁ hp
  refine ⟨leftPt e x, rightPt e x, t, (degree e x).mpr hx, ht, ht', ?_, rfl⟩
  refine ⟨?_, ?_, ?_, (last_eval e a b c d t x).mpr (eigen hp)⟩
  · change (e (leftPt e x)).2 = 0
    simp [leftPt]
  · change (e (rightPt e x)).1 = 0
    simp [rightPt]
  · change (e _).2 - (e _).1 = 0
    simp [leftPt, rightPt]

private lemma skew (e : Frame) (hb : b ≠ 0) (h₀ : a*d - b*c ≠ 0)
    (h₁ : (a-1)*(d-1) - b*c ≠ 0) :
    Pairwise (fun i j => Disjoint (lines e a b c d i) (lines e a b c d j)) := by
  let L := lines e a b c d
  have vanish (z : V) (h : (e z).1 = 0) (k : (e z).2 = 0) : z = 0 :=
    e.injective ((Prod.ext h k : e z = 0).trans (map_zero e).symm)
  have diag (z : V) (h : z ∈ L 2) : (e z).2 = (e z).1 :=
    sub_eq_zero.mp h
  have graph (z : V) (h : z ∈ L 3) : (e z).2 = matrixMap a b c d (e z).1 :=
    sub_eq_zero.mp h
  have h01 : Disjoint (L 0) (L 1) :=
    Submodule.disjoint_def.mpr fun z h k => vanish z k h
  have h02 : Disjoint (L 0) (L 2) :=
    Submodule.disjoint_def.mpr fun z h k => vanish z ((diag z k).symm.trans h) h
  have h03 : Disjoint (L 0) (L 3) := by
    refine Submodule.disjoint_def.mpr fun z h k => vanish z ?_ h
    by_contra hn
    have he : matrixMap a b c d (e z).1 = (0 : ℂ) • (e z).1 :=
      (graph z k).symm.trans (Eq.trans h (zero_smul ℂ _).symm)
    exact (nontrivialMarks h₀ h₁ (root_of_eigen hb hn he)).1 rfl
  have h12 : Disjoint (L 1) (L 2) :=
    Submodule.disjoint_def.mpr fun z h k => vanish z h ((diag z k).trans h)
  have h13 : Disjoint (L 1) (L 3) := by
    refine Submodule.disjoint_def.mpr fun z h k => vanish z h ?_
    change (e z).1 = 0 at h
    rw [graph z k, h, map_zero]
  have h23 : Disjoint (L 2) (L 3) := by
    refine Submodule.disjoint_def.mpr fun z h k => ?_
    have hz : (e z).1 = 0 := by
      by_contra hn
      have he : matrixMap a b c d (e z).1 = (1 : ℂ) • (e z).1 := by
        rw [← graph z k, diag z h, one_smul]
      exact (nontrivialMarks h₀ h₁ (root_of_eigen hb hn he)).2 rfl
    exact vanish z hz ((diag z h).trans hz)
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact h01
  · exact h02
  · exact h03
  · exact h01.symm
  · exact h12
  · exact h13
  · exact h02.symm
  · exact h12.symm
  · exact h23
  · exact h03.symm
  · exact h13.symm
  · exact h23.symm

private lemma generic (e : Frame) (a b d : ℂ) (hb : b ≠ 0) :
    {c : ℂ | ¬ General (lines e a b c d)}.Finite := by
  have hf : ({a*d/b, (a-1)*(d-1)/b, -(a-d)^2/(4*b)} : Set ℂ).Finite :=
    (Set.finite_singleton _).insert _ |>.insert _
  refine hf.subset fun c hc => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra! h
  apply hc
  refine ⟨e, a, b, c, d, rfl, hb, ?_, ?_, ?_⟩
  · intro h₀
    apply h.1
    apply (eq_div_iff hb).mpr
    linear_combination -h₀
  · intro h₁
    apply h.2.1
    apply (eq_div_iff hb).mpr
    linear_combination -h₁
  · intro hD
    apply h.2.2
    apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hb)).mpr
    linear_combination hD

private lemma forget_rep (u v : V) (t : ℂ) :
    forgetMarks (Submodule.span ℂ {(u,v)}, t) = Submodule.span ℂ {u,v} := by
  simp [forgetMarks, Submodule.map_span, Submodule.span_insert]

private lemma degree_ne (h : DegreeOne u v) (r : ℂ) : u + r • v ≠ 0 := by
  intro hz
  exact one_ne_zero (h 1 r (by simpa using hz)).1

private lemma degree_rank (h : DegreeOne u v) :
    Module.finrank ℂ (Submodule.span ℂ {u,v}) = 2 := by
  have hi : LinearIndependent ℂ ![u,v] := by
    apply linearIndependent_fin2.mpr
    change v ≠ 0 ∧ ∀ r : ℂ, r • v ≠ u
    constructor
    · intro hv
      exact one_ne_zero (h 0 1 (by simp [hv])).2
    · intro r hr
      apply degree_ne h (-r)
      rw [neg_smul, hr, add_neg_cancel]
  have hrange : Set.range ![u,v] = ({u,v} : Set V) := by
    ext w
    simp [eq_comm, or_comm]
  rw [← hrange]
  exact (finrank_span_eq_card hi).trans (Fintype.card_fin 2)

private lemma basis_pair {p : Submodule ℂ V} (hp : Module.finrank ℂ p = 2)
    (hu : u ∈ p) (hv : v ∈ p) (h : DegreeOne u v) :
    Submodule.span ℂ {u,v} = p :=
  Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.pair_subset hu hv)) ((degree_rank h).trans hp.symm)

private lemma independent {A B : Submodule ℂ V} (hd : Disjoint A B)
    (hu : u ∈ A) (hv : v ∈ B) (hu0 : u ≠ 0) (hv0 : v ≠ 0) : DegreeOne u v := by
  intro r s he
  have hr : r • u = 0 :=
    Submodule.disjoint_def.mp hd _ (A.smul_mem r hu)
      (by rw [eq_neg_of_add_eq_zero_left he]; exact B.neg_mem (B.smul_mem s hv))
  rw [hr, zero_add] at he
  exact ⟨(smul_eq_zero.mp hr).resolve_right hu0, (smul_eq_zero.mp he).resolve_right hv0⟩

private lemma image_eq (L : Lines) (hd : Pairwise (fun i j => Disjoint (L i) (L j))) :
    forgetMarks '' MarkedFiber L = Transversals L := by
  ext p
  constructor
  · rintro ⟨m, ⟨u,v,t,h,_,_,hi,rfl⟩, rfl⟩
    rw [forget_rep]
    have hu : u ∈ Submodule.span ℂ {u,v} := Submodule.subset_span (by simp)
    have hv : v ∈ Submodule.span ℂ {u,v} := Submodule.subset_span (by simp)
    refine ⟨degree_rank h, ?_⟩
    intro i
    fin_cases i
    · exact ⟨u, by simpa using degree_ne h 0, hu, hi.1⟩
    · exact ⟨v, fun hz => one_ne_zero (h 0 1 (by simp [hz])).2, hv, hi.2.1⟩
    · exact ⟨u+v, by simpa using degree_ne h 1, Submodule.add_mem _ hu hv, hi.2.2.1⟩
    · exact ⟨u+t • v, degree_ne h t, Submodule.add_mem _ hu (Submodule.smul_mem _ t hv),
        hi.2.2.2⟩
  · rintro ⟨hp, hmeet⟩
    obtain ⟨u, hu0, hu, h0⟩ := hmeet 0
    obtain ⟨v, hv0, hv, h1⟩ := hmeet 1
    obtain ⟨w, hw0, hw, h2⟩ := hmeet 2
    obtain ⟨z, hz0, hz, h3⟩ := hmeet 3
    have h := independent (hd (by decide : (0 : Fin 4) ≠ 1)) h0 h1 hu0 hv0
    rw [← basis_pair hp hu hv h, Submodule.mem_span_pair] at hw
    obtain ⟨r,s,hrs⟩ := hw
    have hr : r • u ≠ 0 := by
      intro hru
      rw [hru, zero_add] at hrs
      exact hw0 (Submodule.disjoint_def.mp (hd (by decide : (1 : Fin 4) ≠ 2)) w
        (hrs ▸ (L 1).smul_mem s h1) h2)
    have hs : s • v ≠ 0 := by
      intro hsv
      rw [hsv, add_zero] at hrs
      exact hw0 (Submodule.disjoint_def.mp (hd (by decide : (0 : Fin 4) ≠ 2)) w
        (hrs ▸ (L 0).smul_mem r h0) h2)
    have h0' := (L 0).smul_mem r h0
    have h1' := (L 1).smul_mem s h1
    have h2' : r • u + s • v ∈ L 2 := hrs.symm ▸ h2
    have h' := independent (hd (by decide : (0 : Fin 4) ≠ 1)) h0' h1' hr hs
    have hb := basis_pair hp (p.smul_mem r hu) (p.smul_mem s hv) h'
    rw [← hb, Submodule.mem_span_pair] at hz
    obtain ⟨k,l,hkl⟩ := hz
    have hk : k ≠ 0 := by
      rintro rfl
      rw [zero_smul, zero_add] at hkl
      exact hz0 (Submodule.disjoint_def.mp (hd (by decide : (1 : Fin 4) ≠ 3)) z
        (hkl ▸ (L 1).smul_mem l h1') h3)
    let t := k⁻¹ * l
    have h3' : r • u + t • (s • v) ∈ L 3 := by
      have hmem := (L 3).smul_mem k⁻¹ h3
      rw [← hkl, smul_add, smul_smul, inv_mul_cancel₀ hk, one_smul, smul_smul] at hmem
      exact hmem
    have ht0 : t ≠ 0 := by
      intro ht
      rw [ht, zero_smul, add_zero] at h3'
      exact hr (Submodule.disjoint_def.mp (hd (by decide : (0 : Fin 4) ≠ 3)) _ h0' h3')
    have ht1 : t ≠ 1 := by
      intro ht
      rw [ht, one_smul] at h3'
      exact hw0 (hrs ▸ Submodule.disjoint_def.mp (hd (by decide : (2 : Fin 4) ≠ 3)) _ h2' h3')
    exact ⟨_, ⟨_,_,t,h',ht0,ht1,⟨h0',h1',h2',h3'⟩,rfl⟩, (forget_rep _ _ t).trans hb⟩

private lemma distinct_images (e : Frame) (a : ℂ) (hb : b ≠ 0) {r s : ℂ} (hrs : r ≠ s) :
    forgetMarks (point e a b r) ≠ forgetMarks (point e a b s) := by
  intro h
  simp only [point, forget_rep] at h
  have hm : leftPt e (eigenPt a b r) ∈
      Submodule.span ℂ {leftPt e (eigenPt a b s), rightPt e (eigenPt a b s)} := by
    rw [← h]
    exact Submodule.subset_span (by simp)
  obtain ⟨k,l,hkl⟩ := Submodule.mem_span_pair.mp hm
  have he := congrArg e hkl
  simp only [leftPt, rightPt, map_add, map_smul, e.apply_symm_apply] at he
  have hfst : k • eigenPt a b s = eigenPt a b r := by
    simpa using congrArg Prod.fst he
  have hk : k*b = b := congrArg Prod.fst hfst
  have hk1 := mul_right_cancel₀ hb (hk.trans (one_mul b).symm)
  rw [hk1, one_smul] at hfst
  have hsr : s-a = r-a := congrArg Prod.snd hfst
  apply hrs
  linear_combination -hsr

private lemma count (e : Frame) (hb : b ≠ 0)
    (h₀ : a*d - b*c ≠ 0) (h₁ : (a-1)*(d-1) - b*c ≠ 0)
    (hD : (a-d)^2 + 4*b*c ≠ 0) :
    (MarkedFiber (lines e a b c d)).ncard = 2 ∧
    (forgetMarks '' MarkedFiber (lines e a b c d)).ncard = 2 := by
  obtain ⟨r, s, hrs, hroots⟩ := roots hD
  have hf : MarkedFiber (lines e a b c d) = {point e a b r, point e a b s} := by
    ext m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, v, t, hdeg, _, _, hi, rfl⟩
      obtain ⟨x, rfl, rfl⟩ := normal hi.1 hi.2.1 hi.2.2.1
      have hx := (degree e x).mp hdeg
      have he := (last_eval e a b c d t x).mp hi.2.2.2
      rw [unique_point hb hx he e]
      rcases (hroots t).mp (root_of_eigen hb hx he) with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · rintro (rfl | rfl)
      · exact realize e hb h₀ h₁ ((hroots r).mpr (.inl rfl))
      · exact realize e hb h₀ h₁ ((hroots s).mpr (.inr rfl))
  rw [hf]
  constructor
  · exact Set.ncard_pair (fun h => hrs (congrArg Prod.snd h))
  · rw [Set.image_insert_eq, Set.image_singleton]
    exact Set.ncard_pair (distinct_images e a hb hrs)

end
end OMA.S_mo_381772_c2

open OMA.S_mo_381772_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_381772_c2.main := by
  refine ⟨generic, ?_⟩
  rintro L ⟨e, a, b, c, d, rfl, hb, h₀, h₁, hD⟩
  have hd := skew e hb h₀ h₁
  have him := image_eq _ hd
  obtain ⟨hm, hl⟩ := count e hb h₀ h₁ hD
  rw [him] at hl
  exact ⟨hd, regular e hb hD, hm, him, hl⟩
