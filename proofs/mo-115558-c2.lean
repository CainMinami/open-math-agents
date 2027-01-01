import OMAStatements.S_mo_115558_c2

open Set OMA.S_mo_115558_c2
set_option maxHeartbeats 800000 in

private lemma upper {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hu : x ≤ c)
    (hy : 0 ≤ y) (e r : ℝ) : plane c e r x y ≤ x / (c+y) + e := by
  unfold plane
  have hp := add_pos_of_pos_of_nonneg hc hy
  field_simp
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [mul_nonneg hx (sq_nonneg (c-r*(c+y))),
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg r)) hy) hp.le]

set_option maxHeartbeats 800000 in
private lemma dominate {c e a b d : ℝ} (hc : 0 < c)
    (h : ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
      a*x+b*y+d ≤ x/(c+y)+e) :
    ∃ r ∈ Icc (0:ℝ) 1, ∀ x y : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y →
      a*x+b*y+d ≤ plane c e r x y := by
  have hd : d ≤ e := by simpa using h 0 0 le_rfl hc.le le_rfl
  have hb : b ≤ 0 := by
    by_contra! bp
    have hh := h 0 ((e-d+1)/b) le_rfl hc.le (div_nonneg (by linarith) bp.le)
    rw [mul_div_cancel₀ _ bp.ne'] at hh
    simp at hh
    linarith
  suffices ∃ r ∈ Icc (0:ℝ) 1, a*c+d ≤ 2*r-r^2+e ∧ b*c ≤ -r^2 by
    obtain ⟨r,hr,ha,hs⟩ := this
    refine ⟨r,hr,?_⟩
    intro x y hx hu hy
    unfold plane
    field_simp
    linear_combination x * ha + y * hs + (c-x) * hd
  have h1 : a*c+d ≤ 1+e := by
    simpa [div_self hc.ne'] using h c 0 hc.le le_rfl le_rfl
  by_cases hs : b*c ≤ -1
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by linarith,by linarith⟩
  let r := Real.sqrt (-b*c)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have eq : r^2 = -b*c := Real.sq_sqrt (mul_nonneg (neg_nonneg.mpr hb) hc.le)
  have ru : r ≤ 1 := by nlinarith
  refine ⟨r,⟨hr,ru⟩,?_,by linarith⟩
  rcases hr.eq_or_lt with hz | hp
  · have bz : b = 0 := by
      have : b*c = 0 := by rw [← hz] at eq; linarith
      exact (mul_eq_zero.mp this).resolve_right hc.ne'
    rw [← hz]
    by_contra! hn
    let t := a*c+d-e
    have ht : 0 < t := by unfold t; linarith
    have hh := h c (c/t) hc.le le_rfl (div_nonneg hc.le ht.le)
    rw [bz, zero_mul, add_zero] at hh
    have hlt : c/(c+c/t) < t := by
      apply (div_lt_iff₀ (by positivity : 0 < c+c/t)).mpr
      rw [mul_add, mul_div_cancel₀ _ ht.ne']
      linarith [mul_pos ht hc]
    unfold t at hlt
    linarith
  · have hy : 0 ≤ c/r-c := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by nlinarith))
    have hh := h c (c/r-c) hc.le le_rfl hy
    have hq : c/(c+(c/r-c)) = r := by
      rw [add_sub_cancel]
      field_simp
    have hm : b*(c/r-c) = -r+r^2 := by
      field_simp
      linear_combination (1-r) * eq
    rw [hq,hm] at hh
    linarith

private lemma realize {c e : ℝ} {k : ℕ} (hc : 0 < c) (hk : 0 < k)
    {r : Fin k → ℝ} (hr : Covers c e r) :
    ∃ g : ℝ → ℝ → ℝ,
      (∀ x y, IsGreatest (Set.range fun i => plane c e (r i) x y) (g x y)) ∧
      Pieces k g ∧ Fits c e g := by
  have hm (x y : ℝ) : ∃ m, IsGreatest (Set.range fun i => plane c e (r i) x y) m := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun i => plane c e (r i) x y) ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    refine ⟨_,⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact hi j (Finset.mem_univ _)
  choose g hg using hm
  refine ⟨g,hg,⟨fun i => (2*r i-(r i)^2)/c,fun i => -(r i)^2/c,fun _ => e,hg⟩,?_⟩
  intro x y hx hu hy
  obtain ⟨i,hi⟩ := hr x y hx hu hy
  obtain ⟨j,hj⟩ := (hg x y).1
  exact ⟨hi.trans ((hg x y).2 ⟨i,rfl⟩),hj ▸ upper hc hx hu hy e (r j)⟩

private lemma closedCover (c : ℝ) (k : ℕ) :
    IsClosed {p : ℝ × (Fin k → ℝ) | Covers c p.1 p.2} := by
  let S := fun (x y : ℝ) (i : Fin k) =>
    {p : ℝ × (Fin k → ℝ) | x/(c+y) ≤ plane c p.1 (p.2 i) x y}
  have he : {p : ℝ × (Fin k → ℝ) | Covers c p.1 p.2} =
      ⋂ (x : ℝ) (y : ℝ) (_ : 0 ≤ x) (_ : x ≤ c) (_ : 0 ≤ y), ⋃ i, S x y i := by
    ext p
    simp [Covers,S]
  rw [he]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => ?_
  exact isClosed_le continuous_const (by unfold plane; fun_prop)

theorem OMA.solution : type_of% @OMA.S_mo_115558_c2.main := by
  intro c hc k hk
  have reduce (e : ℝ) (g : ℝ → ℝ → ℝ) (hg : Pieces k g) (hf : Fits c e g) :
      ∃ r : Fin k → ℝ, r ∈ Icc 0 1 ∧ Covers c e r := by
    obtain ⟨a,b,d,hm⟩ := hg
    have aux (i : Fin k) := dominate (a := a i) (b := b i) (d := d i) (e := e) hc
      (fun x y hx hu hy => ((hm x y).2 ⟨i,rfl⟩).trans (hf x y hx hu hy).2)
    choose r hr hd using aux
    refine ⟨r,⟨fun i => (hr i).1, fun i => (hr i).2⟩,?_⟩
    intro x y hx hu hy
    obtain ⟨i,hi⟩ := (hm x y).1
    refine ⟨i,(hf x y hx hu hy).1.trans ?_⟩
    rw [← hi]
    exact hd i x y hx hu hy
  constructor
  · intro e
    constructor
    · rintro ⟨g,hg,hf⟩
      exact reduce e g hg hf
    · rintro ⟨r,_,hr⟩
      obtain ⟨g,_,hg,hf⟩ := realize hc hk hr
      exact ⟨g,hg,hf⟩
  let K := (Icc (0:ℝ) 1 ×ˢ Icc (0:Fin k → ℝ) 1) ∩
    {p : ℝ × (Fin k → ℝ) | Covers c p.1 p.2}
  have compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (closedCover c k)
  have ne : K.Nonempty := by
    refine ⟨(1,0),⟨⟨zero_le_one,le_rfl⟩,⟨le_rfl,fun i => zero_le_one⟩⟩,?_⟩
    change Covers c 1 (0 : Fin k → ℝ)
    intro x y hx hu hy
    refine ⟨⟨0,hk⟩,?_⟩
    simp [plane, sq]
    exact (div_le_iff₀ (by positivity : 0 < c+y)).mpr (by linarith)
  obtain ⟨⟨e,r⟩,⟨⟨he,hr⟩,hcov⟩,hmin⟩ :=
    compact.exists_isMinOn ne continuous_fst.continuousOn
  obtain ⟨g,hm,hg,hf⟩ := realize hc hk (show Covers c e r from hcov)
  refine ⟨e,r,g,he,hr,hm,hg,hf,?_⟩
  intro t h hh ht
  by_cases h1 : t ≤ 1
  · obtain ⟨s,hs,hs'⟩ := reduce t h hh ht
    have h0 : 0 ≤ t := by
      obtain ⟨ha,hb⟩ := ht 0 0 le_rfl hc.le le_rfl
      linarith
    exact hmin (show (t,s) ∈ K from ⟨⟨⟨h0,h1⟩,hs⟩,hs'⟩)
  · exact he.2.trans (le_of_not_ge h1)
