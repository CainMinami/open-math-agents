import OMAStatements.S_mo_410392_c2

open OMA.S_mo_410392_c2 Polynomial Set
open scoped Classical
noncomputable section
namespace PackingSearch

variable {R : Type} [CommRing R]

/- 每一步保留一组多项式的完整符号信息，包括零。 -/
def Same (u v : ℝ) := (u < 0 ↔ v < 0) ∧ (0 < u ↔ 0 < v)
def Weak (u v : ℝ) := (u < 0 → v ≤ 0) ∧ (0 < u → 0 ≤ v)
def Bt (u v x : ℝ) := (u < x ∧ x < v) ∨ (v < x ∧ x < u)

theorem Same.eq {x y} (h : Same x y) : x = 0 ↔ y = 0 := by unfold Same at h; grind
theorem Same.refl (x) : Same x x := ⟨Iff.rfl, Iff.rfl⟩
theorem Same.trans {x y z} (h : Same x y) (k : Same y z) : Same x z :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩
theorem Same.symm {x y} (h : Same x y) : Same y x := ⟨h.1.symm, h.2.symm⟩
theorem Bt.swap {x y z} (h : Bt x y z) : Bt y x z := Or.symm h

def Match {S : Type} [CommRing S] (F : Finset S) (a b : S →+* ℝ) :=
  ∀ q ∈ F, Same (a q) (b q)

theorem sp (a : R →+* ℝ) (t : ℝ) (q : R[X]) :
    specialize a t q = eval t (q.map a) := rfl

theorem spC (a : R →+* ℝ) (t : ℝ) (r : R) : specialize a t (C r) = a r := by
  rw [sp, map_C, eval_C]

theorem spX (a : R →+* ℝ) (t : ℝ) : specialize a t X = t := by
  rw [sp, map_X, eval_X]

theorem iv (p : ℝ[X]) {u v s : ℝ} (h : Bt (eval u p) (eval v p) s) :
    ∃ z, Bt u v z ∧ eval z p = s := by
  rcases le_total u v with huv | hvu
  · have H : s ∈ (fun t => eval t p) '' Ioo u v :=
      h.elim (fun h₁ => intermediate_value_Ioo huv p.continuous.continuousOn h₁)
        (fun h₂ => intermediate_value_Ioo' huv p.continuous.continuousOn h₂)
    obtain ⟨z, hz, ez⟩ := H
    exact ⟨z, Or.inl hz, ez⟩
  · have H : s ∈ (fun t => eval t p) '' Ioo v u :=
      h.elim (fun h₁ => intermediate_value_Ioo' hvu p.continuous.continuousOn h₁)
        (fun h₂ => intermediate_value_Ioo hvu p.continuous.continuousOn h₂)
    obtain ⟨z, hz, ez⟩ := H
    exact ⟨z, Or.inr hz, ez⟩

theorem strictAux (p : ℝ[X]) {u v x : ℝ} (hu : u < x) (hv : x < v)
    (h : ∀ z ∈ Ioo u v, ∀ w ∈ Ioo u v,
      Same (eval z p.derivative) (eval w p.derivative) ∧ eval z p.derivative ≠ 0) :
    Bt (eval u p) (eval v p) (eval x p) := by
  have mv : ∀ {a b : ℝ}, a < b → ∃ z ∈ Ioo a b,
      eval z p.derivative = (eval b p - eval a p) / (b - a) :=
    fun hab => exists_hasDerivAt_eq_slope (fun t => eval t p) (fun t => eval t p.derivative)
      hab p.continuous.continuousOn (fun z _ => p.hasDerivAt z)
  obtain ⟨z, ⟨hz, hz'⟩, ez⟩ := mv hu
  obtain ⟨w, ⟨hw, hw'⟩, ew⟩ := mv hv
  obtain ⟨hs, hn⟩ := h z ⟨hz, hz'.trans hv⟩ w ⟨hu.trans hw, hw'⟩
  rw [ez, ew] at hs
  rw [ez] at hn
  rcases lt_or_gt_of_ne hn with h₁ | h₁
  · have h₂ := hs.1.mp h₁
    rw [div_lt_iff₀ (sub_pos.mpr hu), zero_mul, sub_neg] at h₁
    rw [div_lt_iff₀ (sub_pos.mpr hv), zero_mul, sub_neg] at h₂
    exact Or.inr ⟨h₂, h₁⟩
  · have h₂ := hs.2.mp h₁
    rw [lt_div_iff₀ (sub_pos.mpr hu), zero_mul, sub_pos] at h₁
    rw [lt_div_iff₀ (sub_pos.mpr hv), zero_mul, sub_pos] at h₂
    exact Or.inl ⟨h₁, h₂⟩

theorem strictBt (p : ℝ[X]) {u v x : ℝ} (hx : Bt u v x)
    (h : ∀ z, Bt u v z → ∀ w, Bt u v w →
      Same (eval z p.derivative) (eval w p.derivative) ∧ eval z p.derivative ≠ 0) :
    Bt (eval u p) (eval v p) (eval x p) := by
  rcases hx with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact strictAux p hu hv fun z hz w hw => h z (Or.inl hz) w (Or.inl hw)
  · exact (strictAux p hv hu fun z hz w hw => h z (Or.inr hz) w (Or.inr hw)).swap

theorem constEval {p : ℝ[X]} (h : p.derivative = 0) (u v : ℝ) : eval u p = eval v p := by
  rw [eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h), eval_C, eval_C]

/- 相邻切分点之间无根，每个符号向量只需采样一次。 -/
variable {F : Finset R[X]} {a b : R →+* ℝ} {x l r : ℝ}

theorem bracket (hx : x ∈ Icc (0 : ℝ) 1) (hn : x ∉ cuts F a) :
    ∃ l ∈ cuts F a, ∃ r ∈ cuts F a, l ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1 ∧
      x ∈ Ioo l r ∧ ∀ z ∈ Ioo l r, z ∉ cuts F a := by
  let L := (cuts F a).filter (· ≤ x)
  let U := (cuts F a).filter (x ≤ ·)
  have hl : (0 : ℝ) ∈ L := Finset.mem_filter.mpr ⟨by simp [cuts], hx.1⟩
  have hu : (1 : ℝ) ∈ U := Finset.mem_filter.mpr ⟨by simp [cuts], hx.2⟩
  let l := L.max' ⟨0, hl⟩
  let r := U.min' ⟨1, hu⟩
  obtain ⟨ml, el⟩ := Finset.mem_filter.mp (L.max'_mem ⟨0, hl⟩)
  obtain ⟨mr, er⟩ := Finset.mem_filter.mp (U.min'_mem ⟨1, hu⟩)
  have lx : l < x := lt_of_le_of_ne el fun h => hn (h ▸ ml)
  have xr : x < r := lt_of_le_of_ne er fun h => hn (h.symm ▸ mr)
  refine ⟨l, ml, r, mr, ⟨Finset.le_max' _ _ hl, el.trans hx.2⟩,
    ⟨hx.1.trans er, Finset.min'_le _ _ hu⟩, ⟨lx, xr⟩, ?_⟩
  intro z hz h
  rcases le_total z x with hz' | hz'
  · exact hz.1.not_ge (Finset.le_max' L z (Finset.mem_filter.mpr ⟨h, hz'⟩))
  · exact hz.2.not_ge (Finset.min'_le U z (Finset.mem_filter.mpr ⟨h, hz'⟩))

def Free (F : Finset R[X]) (a : R →+* ℝ) (x : ℝ) :=
  ∀ q ∈ F, q.map a ≠ 0 → specialize a x q ≠ 0

theorem free_of_gap (hn : x ∉ cuts F a) : Free F a x := by
  intro q hq hne he
  apply hn
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨q, hq, Multiset.mem_toFinset.mpr ((mem_roots hne).mpr he)⟩))

theorem weakGap (gap : ∀ z ∈ Ioo l r, z ∉ cuts F a) (hx : x ∈ Ioo l r)
    {y} (hy : y ∈ Icc l r) {q} (hq : q ∈ F) :
    Weak (specialize a x q) (specialize a y q) := by
  by_cases hq0 : q.map a = 0
  · simp [Weak, sp, hq0]
  have h : ¬ Bt (specialize a x q) (specialize a y q) 0 := by
    intro hz
    obtain ⟨z, hb, he⟩ := iv (q.map a) hz
    have hzr : z ∈ Ioo l r := by
      rcases hx with ⟨_, _⟩
      rcases hy with ⟨_, _⟩
      unfold Bt at hb
      constructor <;> grind
    exact free_of_gap (gap z hzr) q hq hq0 he
  unfold Bt at h
  unfold Weak
  grind

theorem sameGap (gap : ∀ z ∈ Ioo l r, z ∉ cuts F a) (hx : x ∈ Ioo l r)
    {y} (hy : y ∈ Ioo l r) : Match F (specialize a x) (specialize a y) := by
  intro q hq
  by_cases hq0 : q.map a = 0
  · simp [Same, sp, hq0]
  have h₁ := weakGap gap hx (Ioo_subset_Icc_self hy) hq
  have h₂ := weakGap gap hy (Ioo_subset_Icc_self hx) hq
  have h₃ := free_of_gap (gap x hx) q hq hq0
  have h₄ := free_of_gap (gap y hy) q hq hq0
  unfold Same
  unfold Weak at *
  grind

theorem sampleExists (F : Finset R[X]) (a : R →+* ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ samples F a, t ∈ Icc (0 : ℝ) 1 ∧ Match F (specialize a x) (specialize a t) := by
  by_cases hn : x ∈ cuts F a
  · exact ⟨x, Finset.mem_union_left _ hn, hx, fun _ _ => Same.refl _⟩
  obtain ⟨l, ml, r, mr, hl, hr, h, gap⟩ := bracket hx hn
  have hm : (l + r) / 2 ∈ Ioo l r := by
    have := h.1.trans h.2
    constructor <;> linarith
  exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(l,r), Finset.mem_product.mpr ⟨ml, mr⟩, rfl⟩),
    ⟨hl.1.trans hm.1.le, hm.2.le.trans hr.2⟩, sameGap gap h hm⟩


/- 投影的代数部分。只用首项消去，所以系数环不必是域，也不会除以特化后为零的数。 -/
def Rem (p q s : R[X]) : Prop :=
  ∀ (a b : R →+* ℝ) (x y : ℝ), specialize a x q = 0 → specialize b y q = 0 →
    a q.leadingCoeff ≠ 0 → Same (a q.leadingCoeff) (b q.leadingCoeff) →
    Same (specialize a x s) (specialize b y s) →
    Same (specialize a x p) (specialize b y p)

theorem cancelSign {u v s t : ℝ} (hn : u ≠ 0) (h : Same u v)
    (hm : Same (u * s) (v * t)) : Same s t := by
  simp only [Same, mul_neg_iff, mul_pos_iff] at *
  grind

theorem remainder (q : R[X]) (hq : 0 < q.natDegree) (p : R[X]) :
    ∃ s : R[X], s.natDegree < q.natDegree ∧ Rem p q s := by
  induction p using WellFounded.induction (measure (fun p : R[X] => p.natDegree)).wf with
  | h p ih =>
    by_cases hd : p.natDegree < q.natDegree
    · exact ⟨p, hd, fun _ _ _ _ _ _ _ _ hs => hs⟩
    have le := le_of_not_gt hd
    obtain ⟨s, hs, hr⟩ := ih (q.cancelLeads p)
      (natDegree_cancelLeads_lt_of_natDegree_le_natDegree le (hq.trans_le le))
    refine ⟨s, hs, ?_⟩
    intro a b x y hx hy hn hc hm
    have H := hr a b x y hx hy hn hc hm
    simp only [cancelLeads, Nat.sub_eq_zero_of_le le, pow_zero, mul_one,
      map_sub, map_mul, spC, hx, hy, mul_zero, sub_zero] at H
    exact cancelSign hn hc H

def ClosedFor (p : R[X]) (F : Finset R[X]) : Prop :=
  ∀ q ∈ F, 0 < q.natDegree →
    q.derivative ∈ F ∧ q.eraseLead ∈ F ∧ ∃ s ∈ F, Rem p q s

theorem ClosedFor.union {p : R[X]} {G : Finset R[X]}
    (hF : ClosedFor p F) (hG : ClosedFor p G) : ClosedFor p (F ∪ G) := by
  intro q hq hd
  rcases Finset.mem_union.mp hq with h | h
  · obtain ⟨h₁,h₂,s,h₃,e⟩ := hF q h hd
    exact ⟨Finset.mem_union_left _ h₁, Finset.mem_union_left _ h₂, s, Finset.mem_union_left _ h₃, e⟩
  · obtain ⟨h₁,h₂,s,h₃,e⟩ := hG q h hd
    exact ⟨Finset.mem_union_right _ h₁, Finset.mem_union_right _ h₂, s, Finset.mem_union_right _ h₃, e⟩

theorem closeOne (p q : R[X]) : ∃ G : Finset R[X], q ∈ G ∧ ClosedFor p G ∧
    ∀ t ∈ G, t = q ∨ t.natDegree < q.natDegree := by
  induction q using WellFounded.induction (measure (fun q : R[X] => q.natDegree)).wf with
  | h q ih =>
    by_cases hd : 0 < q.natDegree
    · obtain ⟨s, hs, hr⟩ := remainder q hd p
      have hd₁ := natDegree_derivative_lt hd.ne'
      have hd₂ : q.eraseLead.natDegree < q.natDegree :=
        lt_of_le_of_lt q.eraseLead_natDegree_le (Nat.sub_lt hd one_pos)
      obtain ⟨D, md, cd, bd⟩ := ih _ hd₁
      obtain ⟨E, me, ce, be⟩ := ih _ hd₂
      obtain ⟨S, ms, cs, bs⟩ := ih _ hs
      let G := D ∪ E ∪ S
      have cg : ClosedFor p G := (cd.union ce).union cs
      refine ⟨insert q G, Finset.mem_insert_self _ _, ?_, ?_⟩
      · intro t mt dt
        rcases Finset.mem_insert.mp mt with rfl | h
        · exact ⟨by simp [G, md], by simp [G, me], s, by simp [G, ms], hr⟩
        · obtain ⟨u,v,r,w,e⟩ := cg t h dt
          exact ⟨Finset.mem_insert_of_mem u, Finset.mem_insert_of_mem v, r,
            Finset.mem_insert_of_mem w, e⟩
      · intro t ht
        simp only [G, Finset.mem_insert, Finset.mem_union] at ht
        rcases ht with h | ((h | h) | h)
        · exact Or.inl h
        · rcases bd t h with rfl | h'
          · exact Or.inr hd₁
          · exact Or.inr (h'.trans hd₁)
        · rcases be t h with rfl | h'
          · exact Or.inr hd₂
          · exact Or.inr (h'.trans hd₂)
        · rcases bs t h with rfl | h'
          · exact Or.inr hs
          · exact Or.inr (h'.trans hs)
    · refine ⟨{q}, by simp, ?_, by simp⟩
      intro t mt dt
      rw [Finset.mem_singleton.mp mt] at dt
      exact (hd dt).elim

theorem closeFamily (p : R[X]) (F : Finset R[X]) :
    ∃ G : Finset R[X], F ⊆ G ∧ ClosedFor p G ∧
      ∀ t ∈ G, t ∈ F ∨ ∃ q ∈ F, t.natDegree < q.natDegree := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp [ClosedFor], by simp⟩
  | @insert q F _ ih =>
    obtain ⟨G, sub, cg, bg⟩ := ih
    obtain ⟨D, md, cd, bd⟩ := closeOne p q
    refine ⟨D ∪ G, ?_, cd.union cg, ?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | h
      · exact Finset.mem_union_left _ md
      · exact Finset.mem_union_right _ (sub h)
    · intro t ht
      rcases Finset.mem_union.mp ht with h | h
      · rcases bd t h with rfl | h'
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr ⟨q, Finset.mem_insert_self _ _, h'⟩
      · rcases bg t h with h' | ⟨u,hu,d⟩
        · exact Or.inl (Finset.mem_insert_of_mem h')
        · exact Or.inr ⟨u, Finset.mem_insert_of_mem hu, d⟩

/- 各项系数的符号识别零多项式和降次情形。端点另行记录。 -/
def tests (F : Finset R[X]) : Finset R :=
  F.biUnion fun q => insert (eval 0 q) (insert (eval 1 q) (q.support.image q.coeff))

theorem coeffMatch (ht : Match (tests F) a b) {q} (hq : q ∈ F) (i : ℕ) :
    Same (a (q.coeff i)) (b (q.coeff i)) := by
  by_cases hz : q.coeff i = 0
  · rw [hz, map_zero, map_zero]; exact Same.refl _
  exact ht _ (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, mem_support_iff.mpr hz, rfl⟩))⟩)

theorem zeroMatch (ht : Match (tests F) a b) {q} (hq : q ∈ F) :
    q.map a = 0 ↔ q.map b = 0 := by
  constructor
  · intro h
    ext i
    rw [coeff_map, coeff_zero, ← (coeffMatch ht hq i).eq, ← coeff_map, h, coeff_zero]
  · intro h
    ext i
    rw [coeff_map, coeff_zero, (coeffMatch ht hq i).eq, ← coeff_map, h, coeff_zero]

theorem endMatch (ht : Match (tests F) a b) (hx : x = 0 ∨ x = 1) :
    Match F (specialize a x) (specialize b x) := by
  intro q hq
  rcases hx with rfl | rfl
  · have e : ∀ c : R →+* ℝ, specialize c 0 q = c (eval 0 q) := by
      intro c
      simpa only [sp, eval_map, map_zero] using (eval₂_at_apply (p := q) c 0)
    rw [e, e]
    exact ht _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_insert_self _ _⟩)
  · have e : ∀ c : R →+* ℝ, specialize c 1 q = c (eval 1 q) := by
      intro c
      simpa only [sp, eval_map, map_one] using (eval₂_at_apply (p := q) c 1)
    rw [e, e]
    exact ht _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩)

theorem eraseSpec {q : R[X]} (h : a q.leadingCoeff = 0) :
    q.eraseLead.map a = q.map a := by
  have he := congrArg (fun t : R[X] => t.map a) q.eraseLead_add_C_mul_X_pow
  simpa only [Polynomial.map_add, Polynomial.map_mul, map_C, h, map_zero, zero_mul, add_zero] using he

theorem atRoot {p : R[X]} (hc : ClosedFor p F) (ht : Match (tests F) a b)
    {y : ℝ} (hm : Match F (specialize a x) (specialize b y))
    (q : R[X]) (hq : q ∈ F) (hn : q.map a ≠ 0) (he : specialize a x q = 0) :
    Same (specialize a x p) (specialize b y p) := by
  induction q using WellFounded.induction (measure (fun q : R[X] => q.natDegree)).wf with
  | h q ih =>
    have hd : 0 < q.natDegree := by
      by_contra! hd
      have h := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
      rw [h, spC] at he
      apply hn
      rw [h, map_C, he, map_zero]
    obtain ⟨_, me, s, ms, hr⟩ := hc q hq hd
    have hs : Same (a q.leadingCoeff) (b q.leadingCoeff) := coeffMatch ht hq q.natDegree
    by_cases hz : a q.leadingCoeff = 0
    · have hh := eraseSpec (q := q) hz
      exact ih q.eraseLead (lt_of_le_of_lt q.eraseLead_natDegree_le (Nat.sub_lt hd one_pos)) me
        (hh.symm ▸ hn) (by rw [sp, hh]; exact he)
    · exact hr a b x y he ((hm q hq).eq.mp he) hz hs (hm s ms)


/- 若一端符号严格，另一端只满足相应弱不等式，就能沿开线段移动。
   对导数归纳，用中值定理保证中间值严格处于两个端值之间。 -/
theorem stay {p : R[X]} (hc : ClosedFor p F) {y u : ℝ}
    (hy : Free F b y) (hw : ∀ q ∈ F, Weak (specialize b y q) (specialize b u q))
    (q : R[X]) (hq : q ∈ F) (z : ℝ) (hz : Bt y u z) :
    Same (specialize b y q) (specialize b z q) := by
  induction q using WellFounded.induction (measure (fun q : R[X] => q.natDegree)).wf
      generalizing z with
  | h q ih =>
    by_cases h0 : (q.map b).derivative = 0
    · rw [sp, sp, constEval h0 y z]
      exact Same.refl _
    have hd : 0 < q.natDegree := by
      by_contra! hd
      apply h0
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd), map_C, derivative_C]
    have md := (hc q hq hd).1
    have dn : q.derivative.map b ≠ 0 := by rwa [← derivative_map]
    have hy' := hy _ md dn
    have HH := ih _ (natDegree_derivative_lt hd.ne') md
    have hb : Bt (specialize b y q) (specialize b u q) (specialize b z q) := by
      apply strictBt (q.map b) hz
      intro t ht w hw'
      rw [derivative_map]
      exact ⟨(HH t ht).symm.trans (HH w hw'), mt (HH t ht).eq.mpr hy'⟩
    have hn := hy _ hq (fun he => h0 (by rw [he, derivative_zero]))
    have hweak := hw q hq
    unfold Weak at hweak
    unfold Bt at hb
    unfold Same
    grind

def Lift (F : Finset R[X]) (a b : R →+* ℝ) :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, Match F (specialize a x) (specialize b y)

theorem matchInsert {p : R[X]} {a b : R[X] →+* ℝ} (hm : Match F a b)
    (hs : Same (a p) (b p)) : Match (insert p F) a b := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | h
  · exact hs
  · exact hm q h

theorem matchSub {S : Type} [CommRing S] {G H : Finset S} {c e : S →+* ℝ}
    (hm : Match H c e) (hs : G ⊆ H) : Match G c e := fun q hq => hm q (hs hq)

variable {p : R[X]}

theorem cutLift (hc : ClosedFor p F) (ht : Match (tests F) a b)
    (he : Match (tests (insert p F)) a b) (hl : Lift F a b)
    (hx : x ∈ Icc (0 : ℝ) 1) (hm : x ∈ cuts F a) :
    ∃ y ∈ Icc (0 : ℝ) 1, Match (insert p F) (specialize a x) (specialize b y) := by
  simp only [cuts, Finset.mem_insert, Finset.mem_biUnion, Multiset.mem_toFinset] at hm
  rcases hm with h | h | ⟨q,hq,hr⟩
  · exact ⟨x,hx,endMatch he (Or.inl h)⟩
  · exact ⟨x,hx,endMatch he (Or.inr h)⟩
  · obtain ⟨y,hy,hh⟩ := hl x hx
    have hn : q.map a ≠ 0 := by
      intro h
      simp [h] at hr
    exact ⟨y,hy,matchInsert hh (atRoot hc ht hh q hq hn ((mem_roots hn).mp hr))⟩

theorem chooseEnd {s t u v : ℝ} (h : Bt s t u) (hn : ¬ Same u v) :
    (s ≠ 0 ∧ ((s < 0 ∧ u ≤ 0 ∧ 0 ≤ v) ∨ (0 < s ∧ 0 ≤ u ∧ v ≤ 0))) ∨
    (t ≠ 0 ∧ ((t < 0 ∧ u ≤ 0 ∧ 0 ≤ v) ∨ (0 < t ∧ 0 ≤ u ∧ v ≤ 0))) := by
  unfold Bt at h
  unfold Same at hn
  grind

theorem insideValue {s u v w : ℝ} (h : Same s w) (hn : ¬ Same u v)
    (hd : (s < 0 ∧ u ≤ 0 ∧ 0 ≤ v) ∨ (0 < s ∧ 0 ≤ u ∧ v ≤ 0)) :
    ∃ z, Bt v w z ∧ Same u z := by
  unfold Same at *
  by_cases hu : u = 0
  · refine ⟨0, ?_, ?_⟩
    · unfold Bt; grind
    · grind
  · refine ⟨w / 2, ?_, ?_⟩
    · unfold Bt
      rcases hd with ⟨hs,_,hv⟩ | ⟨hs,_,hv⟩
      · have := h.1.mp hs
        exact Or.inr ⟨by linarith, by linarith⟩
      · have := h.2.mp hs
        exact Or.inl ⟨by linarith, by linarith⟩
    · simp only [div_neg_iff, div_pos_iff]
      grind

theorem gapLift (hc : ClosedFor p F) (md : p.derivative ∈ F)
    (ht : Match (tests F) a b) (he : Match (tests (insert p F)) a b)
    (hl : Lift F a b) (hx : x ∈ Icc (0 : ℝ) 1) (hn : x ∉ cuts F a)
    (hd : p.derivative.map a ≠ 0) :
    ∃ y ∈ Icc (0 : ℝ) 1, Match (insert p F) (specialize a x) (specialize b y) := by
  obtain ⟨y,hy,hm⟩ := hl x hx
  by_cases ok : Same (specialize a x p) (specialize b y p)
  · exact ⟨y,hy,matchInsert hm ok⟩
  obtain ⟨l, ml, r, mr, hl', hr', hx', gap⟩ := bracket hx hn
  have mid : Bt (specialize a l p) (specialize a r p) (specialize a x p) := by
    apply strictBt (p.map a) (Or.inl hx')
    intro z hz w hw
    have sub : ∀ t, Bt l r t → t ∈ Ioo l r := by
      have := hx'.1.trans hx'.2
      intro t ht
      unfold Bt at ht
      constructor <;> grind
    rw [derivative_map]
    exact ⟨sameGap gap (sub z hz) (sub w hw) _ md, free_of_gap (gap z (sub z hz)) _ md hd⟩
  have step : ∀ t ∈ cuts F a, t ∈ Icc (0 : ℝ) 1 → t ∈ Icc l r →
      ((specialize a t p < 0 ∧ specialize a x p ≤ 0 ∧ 0 ≤ specialize b y p) ∨
       (0 < specialize a t p ∧ 0 ≤ specialize a x p ∧ specialize b y p ≤ 0)) →
      ∃ z ∈ Icc (0 : ℝ) 1, Match (insert p F) (specialize a x) (specialize b z) := by
    intro t mcut ht' ht'' dir
    obtain ⟨u,hu,mu⟩ := cutLift hc ht he hl ht' mcut
    obtain ⟨s,hb,hs⟩ := insideValue (mu p (Finset.mem_insert_self _ _)) ok dir
    obtain ⟨z,hz,ez⟩ := iv (p.map b) hb
    have free : Free F b y := by
      intro q hq hne
      exact mt (hm q hq).eq.mpr (free_of_gap hn _ hq (mt (zeroMatch ht hq).mp hne))
    have weak : ∀ q ∈ F, Weak (specialize b y q) (specialize b u q) := by
      intro q hq
      have h₁ := weakGap gap hx' ht'' hq
      have h₂ := hm q hq
      have h₃ := mu q (Finset.mem_insert_of_mem hq)
      unfold Same at h₂ h₃
      unfold Weak at *
      grind
    refine ⟨z, ?_, matchInsert (fun q hq => (hm q hq).trans (stay hc free weak q hq z hz)) ?_⟩
    · rcases hy with ⟨_,_⟩
      rcases hu with ⟨_,_⟩
      unfold Bt at hz
      constructor <;> grind
    · rw [sp b, ez]
      exact hs
  rcases chooseEnd mid ok with ⟨_,dir⟩ | ⟨_,dir⟩
  · exact step l ml hl' ⟨le_rfl, (hx'.1.trans hx'.2).le⟩ dir
  · exact step r mr hr' ⟨(hx'.1.trans hx'.2).le, le_rfl⟩ dir

theorem extendLift (hc : ClosedFor p F) (md : p.derivative ∈ F)
    (ht : Match (tests F) a b) (he : Match (tests (insert p F)) a b)
    (hl : Lift F a b) : Lift (insert p F) a b := by
  intro x hx
  by_cases hd : p.derivative.map a = 0
  · obtain ⟨y,hy,hm⟩ := hl x hx
    have hd' := (zeroMatch ht md).mp hd
    rw [← derivative_map] at hd hd'
    refine ⟨y,hy,matchInsert hm ?_⟩
    rw [sp, sp, constEval hd x 0, constEval hd' y 0]
    exact endMatch he (Or.inl rfl) p (Finset.mem_insert_self _ _)
  by_cases hn : x ∈ cuts F a
  · exact cutLift hc ht he hl hx hn
  · exact gapLift hc md ht he hl hx hn hd


/- 按最高次数和该次数的多项式个数归纳。加入的导数、去首项式和余式
   均低于被处理的最高次数。 -/
def Projects (F : Finset R[X]) :=
  ∃ T : Finset R, ∀ a b : R →+* ℝ, Match T a b → Lift F a b

theorem Projects.sub {G : Finset R[X]} (h : Projects F) (hs : G ⊆ F) : Projects G := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T, fun a b hab x hx => ?_⟩
  obtain ⟨y,hy,hm⟩ := hT a b hab x hx
  exact ⟨y,hy,matchSub hm hs⟩

theorem Projects.add (hp : Projects F) (hc : ClosedFor p F) (md : p.derivative ∈ F) :
    Projects (insert p F) := by
  obtain ⟨T,hT⟩ := hp
  refine ⟨T ∪ tests F ∪ tests (insert p F), fun a b h => extendLift hc md ?_ ?_ (hT a b ?_)⟩
  · exact matchSub h (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  · exact matchSub h Finset.subset_union_right
  · exact matchSub h (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)

theorem projectDegree (d : ℕ) (F : Finset R[X]) (bound : ∀ q ∈ F, q.natDegree ≤ d) :
    Projects F := by
  induction d generalizing F with
  | zero =>
    refine ⟨tests F, fun a b ht x hx => ⟨x, hx, ?_⟩⟩
    intro q hq
    have hc := coeffMatch ht hq 0
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (bound q hq)), spC, spC]
    exact hc
  | succ d ih =>
    suffices aux : ∀ A : Finset R[X], (∀ q ∈ A, q.natDegree ≤ d + 1) →
        ∀ B : Finset R[X], (∀ q ∈ B, q.natDegree ≤ d) → Projects (A ∪ B) by
      simpa using aux F bound ∅ (by simp)
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _ B hb
      simpa using ih B hb
    | @insert p A _ inner =>
      intro ha B hb
      have hA : ∀ q ∈ A, q.natDegree ≤ d + 1 := fun q hq => ha q (Finset.mem_insert_of_mem hq)
      have hD : p.derivative.natDegree ≤ d := by
        have := ha p (Finset.mem_insert_self _ _)
        have := natDegree_derivative_le p
        omega
      let H := insert p.derivative (A ∪ B)
      obtain ⟨G,sub,cg,bg⟩ := closeFamily p H
      have small : ∀ q ∈ G \ A, q.natDegree ≤ d := by
        intro q hq
        obtain ⟨mg,na⟩ := Finset.mem_sdiff.mp hq
        rcases bg q mg with h | ⟨t, mt, ht⟩
        · simp only [H, Finset.mem_insert, Finset.mem_union] at h
          rcases h with e | h | h
          · exact e.symm ▸ hD
          · exact (na h).elim
          · exact hb _ h
        · have bt : t.natDegree ≤ d + 1 := by
            simp only [H, Finset.mem_insert, Finset.mem_union] at mt
            rcases mt with rfl | h | h
            · exact hD.trans (Nat.le_succ _)
            · exact hA _ h
            · exact (hb _ h).trans (Nat.le_succ _)
          omega
      have pg : Projects G := (inner hA _ small).sub (by
        intro q mq
        by_cases h : q ∈ A
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mq,h⟩))
      apply (pg.add cg (sub (Finset.mem_insert_self _ _))).sub
      intro q hq
      simp only [Finset.mem_union, Finset.mem_insert] at hq
      rcases hq with (rfl | h) | h
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
      · exact Finset.mem_insert_of_mem (sub (Finset.mem_insert_of_mem (Finset.mem_union_right _ h)))

theorem project (F : Finset R[X]) : Projects F :=
  projectDegree (F.sup natDegree) F fun _ h => Finset.le_sup (f := natDegree) h


/- 几何约束的有限符号表。 -/
variable {m n : ℕ}

def pt (a : R →+* ℝ) (w : Pt R) : Pt ℝ := fun k => a (w k)
def pts {j : ℕ} (a : R →+* ℝ) (w : Fin j → Pt R) : Fin j → Pt ℝ :=
  fun i => pt a (w i)

/-- 包围盒的半边长。对每个顶点坐标 u 都有 |u| ≤ 1 + u²。 -/
def radius {m : ℕ} {R : Type} [CommRing R] (v : Fin m → Pt R) : R :=
  1 + ∑ i, ((v i false)^2 + (v i true)^2)

/- 包围盒只用于把搜索变量缩放至单位区间。直接从射线规则证明界限。
   若所有顶点都在点的右边，每次穿越恰对应一次上下状态的切换。
   闭环的切换次数必为偶数。 -/
theorem vertexBound (v : Fin m → Pt ℝ) (i : Fin m) (k : Bool) :
    -radius v ≤ v i k ∧ v i k ≤ radius v := by
  have h : (v i false)^2 + (v i true)^2 ≤ ∑ j, ((v j false)^2 + (v j true)^2) :=
    Finset.single_le_sum (f := fun j => (v j false)^2 + (v j true)^2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  have b : (v i k)^2 ≤ (v i false)^2 + (v i true)^2 := by
    cases k
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  unfold radius
  constructor <;> nlinarith [sq_nonneg (v i k + 1), sq_nonneg (v i k - 1), sq_nonneg (v i k)]

theorem turnRev (u v p : Pt ℝ) : turn v u p = -turn u v p := by
  unfold turn
  ring

theorem turnSide {u v p : Pt ℝ} (hy : u true ≤ p true) (hy' : p true < v true) :
    (p false < u false → p false < v false → 0 < turn u v p) ∧
    (u false < p false → v false < p false → turn u v p < 0) := by
  have e : turn u v p = (v false - p false) * (p true - u true) +
      (u false - p false) * (v true - p true) := by unfold turn; ring
  rw [e]
  constructor
  · intro hu hv
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv.le) (sub_nonneg.mpr hy))
      (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hy'))
  · intro hu hv
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hv.le) (sub_nonneg.mpr hy)) (mul_neg_of_neg_of_pos
        (sub_neg.mpr hu) (sub_pos.mpr hy'))

theorem leftEven (v : Fin m → Pt ℝ) (p : Pt ℝ) (h : ∀ i, p false < v i false) :
    ¬ Odd (Finset.univ.filter fun i => crosses (v i) (v (finRotate m i)) p).card := by
  let f := finRotate m
  let up (i : Fin m) : ℕ := if p true < v i true then 1 else 0
  let both (i : Fin m) := up i * up (f i)
  have count (i : Fin m) :
      (if crosses (v i) (v (f i)) p then 1 else 0 : ℕ) + 2 * both i =
        up i + up (f i) := by
    have e : crosses (v i) (v (f i)) p ↔
        (v i true ≤ p true ∧ p true < v (f i) true) ∨
        (v (f i) true ≤ p true ∧ p true < v i true) := by
      constructor
      · rintro (⟨a,b,_⟩ | ⟨a,b,_⟩)
        · exact Or.inl ⟨a,b⟩
        · exact Or.inr ⟨a,b⟩
      · rintro (⟨a,b⟩ | ⟨a,b⟩)
        · exact Or.inl ⟨a,b,(turnSide a b).1 (h i) (h (f i))⟩
        · have ht := (turnSide a b).1 (h (f i)) (h i)
          rw [turnRev] at ht
          exact Or.inr ⟨a,b,neg_pos.mp ht⟩
    by_cases h₁ : p true < v i true <;> by_cases h₂ : p true < v (f i) true <;>
      simp [e, both, up, ← not_lt, h₁, h₂]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => count i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.sum_comp f up, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one] at total
  rintro ⟨k,hk⟩
  dsimp [f] at total
  omega

theorem polygonBound {v : Fin m → Pt ℝ} {p : Pt ℝ} (hp : inPolygon v p) (k : Bool) :
    -radius v ≤ p k ∧ p k ≤ radius v := by
  rcases hp with ⟨i,_,he⟩ | odd
  · have hi := vertexBound v i k
    have hj := vertexBound v (finRotate m i) k
    have h := he k
    constructor
    · by_contra! hn
      exact (mul_pos_of_neg_of_neg (sub_neg.mpr (hn.trans_le hi.1))
        (sub_neg.mpr (hn.trans_le hj.1))).not_ge h
    · by_contra! hn
      exact (mul_pos (sub_pos.mpr (hi.2.trans_lt hn))
        (sub_pos.mpr (hj.2.trans_lt hn))).not_ge h
  · have pos : 0 < (Finset.univ.filter fun i => crosses (v i) (v (finRotate m i)) p).card :=
      by obtain ⟨t,ht⟩ := odd; omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    have he := (Finset.mem_filter.mp hi).2
    have hu := vertexBound v i k
    have hv := vertexBound v (finRotate m i) k
    cases k
    · constructor
      · by_contra! hn
        exact leftEven v p (fun j => hn.trans_le (vertexBound v j false).1) odd
      · by_contra! hn
        have h₁ := hu.2.trans_lt hn
        have h₂ := hv.2.trans_lt hn
        rcases he with ⟨a,b,c⟩ | ⟨a,b,c⟩
        · exact (turnSide a b).2 h₁ h₂ |>.not_ge c.le
        · have h := (turnSide a b).2 h₂ h₁
          rw [turnRev] at h
          exact (neg_neg_iff_pos.mp h).not_ge c.le
    · rcases he with ⟨a,b,_⟩ | ⟨a,b,_⟩
      · exact ⟨hu.1.trans a, b.le.trans hv.2⟩
      · exact ⟨hv.1.trans a, b.le.trans hu.2⟩

theorem mapRadius (a : R →+* ℝ) (v : Fin m → Pt R) :
    a (radius v) = radius (pts a v) := by
  simp only [radius, map_add, map_one, map_sum, map_pow, pts, pt]

def area2 (u v w : Pt R) : R :=
  (v false - u false) * (w true - u true) - (v true - u true) * (w false - u false)

def edgeTests (u v w : Pt R) : Finset R :=
  insert (u true - w true) (insert (v true - w true) (insert (area2 u v w)
    (Finset.univ.image fun k => (w k - u k) * (w k - v k))))

theorem edgeOK (u v w : Pt R) (h : Match (edgeTests u v w) a b) :
    (onEdge (pt a u) (pt a v) (pt a w) ↔ onEdge (pt b u) (pt b v) (pt b w)) ∧
    (crosses (pt a u) (pt a v) (pt a w) ↔ crosses (pt b u) (pt b v) (pt b w)) := by
  have h₁ := h (u true - w true) (by simp [edgeTests])
  have h₂ := h (v true - w true) (by simp [edgeTests])
  have h₃ : Same (turn (pt a u) (pt a v) (pt a w)) (turn (pt b u) (pt b v) (pt b w)) := by
    simpa only [area2, map_sub, map_mul, turn, pt] using h (area2 u v w) (by simp [edgeTests])
  constructor
  · unfold onEdge
    refine and_congr h₃.eq (forall_congr' fun k => ?_)
    have hk := h ((w k - u k) * (w k - v k)) (by
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩))))
    simpa only [map_mul, map_sub, pt, not_lt] using not_congr hk.2
  · have e₁ : pt a u true ≤ pt a w true ↔ pt b u true ≤ pt b w true := by
      simpa only [pt, map_sub, sub_pos, not_lt] using not_congr h₁.2
    have e₂ : pt a v true ≤ pt a w true ↔ pt b v true ≤ pt b w true := by
      simpa only [pt, map_sub, sub_pos, not_lt] using not_congr h₂.2
    unfold crosses
    rw [← not_le (a := pt a v true) (b := pt a w true),
      ← not_le (a := pt a u true) (b := pt a w true), e₁, e₂, h₃.1, h₃.2, not_le, not_le]

def polyTests (v : Fin m → Pt R) (w : Pt R) : Finset R :=
  Finset.univ.biUnion fun i => edgeTests (v i) (v (finRotate m i)) w

theorem polyOK (v : Fin m → Pt R) (w : Pt R) (h : Match (polyTests v w) a b) :
    inPolygon (pts a v) (pt a w) ↔ inPolygon (pts b v) (pt b w) := by
  have e := fun i => edgeOK (a := a) (b := b) (v i) (v (finRotate m i)) w
    (matchSub h (fun _ hq => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))
  have ec : (Finset.univ.filter fun i => crosses (pts a v i) (pts a v (finRotate m i)) (pt a w)) =
      (Finset.univ.filter fun i => crosses (pts b v i) (pts b v (finRotate m i)) (pt b w)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (e i).2
  unfold inPolygon
  rw [ec]
  exact or_congr (exists_congr fun i => (e i).1) Iff.rfl

def packTests (v : Fin m → Pt R) (d : R) (w : Fin n → Pt R) : Finset R :=
  insert d ((Finset.univ.biUnion fun i => polyTests v (w i)) ∪
    (Finset.univ.biUnion fun i => Finset.univ.image fun j =>
      d^2 - ((w i false - w j false)^2 + (w i true - w j true)^2)))

theorem packOK (v : Fin m → Pt R) (d : R) (w : Fin n → Pt R)
    (h : Match (packTests v d w) a b) :
    packing (pts a v) (a d) (pts a w) ↔ packing (pts b v) (b d) (pts b w) := by
  unfold packing
  refine and_congr (forall_congr' fun i => polyOK v (w i) (matchSub h ?_))
    (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_)
  · intro q hq
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, hq⟩))
  · have he := h (d^2 - ((w i false - w j false)^2 + (w i true - w j true)^2))
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)))
    have hd := (h d (Finset.mem_insert_self _ _)).2
    by_cases ha : 0 < a d
    · rw [Real.le_sqrt' ha, Real.le_sqrt' (hd.mp ha)]
      simpa only [map_sub, map_add, map_pow, sub_pos, not_lt, pts, pt] using not_congr he.2
    · exact iff_of_true ((le_of_not_gt ha).trans (Real.sqrt_nonneg _))
        ((le_of_not_gt (mt hd.mpr ha)).trans (Real.sqrt_nonneg _))


/- s 是尚未指定的坐标。其余坐标由 w 给定。一次展开只增加一个实变量。 -/
def Feasible (s : Finset (Fin n × Bool)) (v : Fin m → Pt R) (d : R)
    (w : Fin n → Pt R) (a : R →+* ℝ) : Prop :=
  ∃ z : Fin n → Pt ℝ, packing (pts a v) (a d) z ∧
    ∀ j : Fin n × Bool, j ∉ s → z j.1 j.2 = a (w j.1 j.2)

theorem noVars (v : Fin m → Pt R) (d : R) (w : Fin n → Pt R) (a : R →+* ℝ) :
    Feasible ∅ v d w a ↔ packing (pts a v) (a d) (pts a w) := by
  constructor
  · rintro ⟨z,hz,he⟩
    have e : z = pts a w := by
      funext i k
      exact he (i,k) (by simp)
    exact e ▸ hz
  · exact fun h => ⟨pts a w, h, fun _ _ => rfl⟩

def constPts (v : Fin m → Pt R) : Fin m → Pt R[X] := fun i k => C (v i k)

theorem specializePts (v : Fin m → Pt R) (a : R →+* ℝ) (t : ℝ) :
    pts (specialize a t) (constPts v) = pts a v := by
  funext i k
  exact spC _ _ _

def fixVar (j : Fin n × Bool) (v : Fin m → Pt R) (w : Fin n → Pt R) : Fin n → Pt R[X] :=
  fun i k => if (i,k) = j then C (radius v) * (X + X - 1) else C (w i k)

theorem spanBox (v : Fin m → Pt ℝ) {z : ℝ} (hl : -radius v ≤ z) (hr : z ≤ radius v) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = radius v * (t + t - 1) := by
  have hp : 0 < radius v := by
    unfold radius
    positivity
  refine ⟨(z + radius v) / (2 * radius v), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity : 0 < 2 * radius v)]
    linarith
  · field_simp
    ring

theorem oneVar (j : Fin n × Bool) (s : Finset (Fin n × Bool))
    (v : Fin m → Pt R) (d : R) (w : Fin n → Pt R) (a : R →+* ℝ) :
    Feasible (insert j s) v d w a ↔ ∃ t ∈ Icc (0 : ℝ) 1,
      Feasible s (constPts v) (C d) (fixVar j v w) (specialize a t) := by
  simp only [Feasible, specializePts, spC]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨hl,hr⟩ := polygonBound (hz.1 j.1) j.2
    obtain ⟨t,ht,et⟩ := spanBox _ hl hr
    refine ⟨t,ht,z,hz,?_⟩
    intro k hk
    by_cases e : k = j
    · subst k
      simpa only [fixVar, Prod.mk.eta, if_true, map_mul, spC, map_sub, map_add, spX, map_one,
        mapRadius] using et
    · rw [fixVar, if_neg (show (k.1,k.2) ≠ j from e), spC]
      exact he k (by simp [e,hk])
  · rintro ⟨t,_,z,hz,he⟩
    refine ⟨z,hz,?_⟩
    intro k hk
    simp only [Finset.mem_insert, not_or] at hk
    have h := he k hk.2
    rw [fixVar, if_neg (show (k.1,k.2) ≠ j from hk.1), spC] at h
    exact h

/-- 同时构造有限搜索和用于上层投影的有限符号表。 -/
theorem build (s : Finset (Fin n × Bool)) :
    ∀ {S : Type} [CommRing S] (v : Fin m → Pt S) (d : S) (w : Fin n → Pt S),
    ∃ (T : Finset S) (candidates : (S →+* ℝ) → Finset (Fin n → Pt ℝ)),
      Search n candidates ∧
      (∀ a b, Match T a b → Feasible s v d w a → Feasible s v d w b) ∧
      ∀ a, Feasible s v d w a → ∃ z ∈ candidates a, packing (pts a v) (a d) z := by
  induction s using Finset.induction_on with
  | empty =>
    intro S inst v d w
    refine ⟨packTests v d w, _, Search.output w, ?_, ?_⟩
    · intro a b h ha
      exact (noVars _ _ _ _).mpr ((packOK v d w h).mp ((noVars _ _ _ _).mp ha))
    · intro a ha
      exact ⟨pts a w, Finset.mem_singleton_self _, (noVars _ _ _ _).mp ha⟩
  | @insert j s _ ih =>
    intro S inst v d w
    obtain ⟨F, next, rules, transfer, complete⟩ := ih (constPts v) (C d) (fixVar j v w)
    obtain ⟨T, ht⟩ := project F
    refine ⟨T, _, Search.branch F rules, ?_, ?_⟩
    · intro a b hab ha
      obtain ⟨x,hx,hs⟩ := (oneVar j s v d w a).mp ha
      obtain ⟨y,hy,hm⟩ := ht a b hab x hx
      exact (oneVar j s v d w b).mpr ⟨y,hy,transfer _ _ hm hs⟩
    · intro a ha
      obtain ⟨x,hx,hs⟩ := (oneVar j s v d w a).mp ha
      obtain ⟨t,mt,_,hm⟩ := sampleExists F a hx
      obtain ⟨z,mz,hz⟩ := complete _ (transfer _ _ hm hs)
      rw [specializePts, spC] at hz
      exact ⟨z,Finset.mem_biUnion.mpr ⟨t,mt,mz⟩,hz⟩

end PackingSearch

open PackingSearch

theorem OMA.solution : type_of% @OMA.S_mo_410392_c2.main := by
  intro m n
  let V : Fin m → Pt (Inputs m) := fun i k => MvPolynomial.X (some (i,k))
  let D : Inputs m := MvPolynomial.X none
  obtain ⟨_,pool,program,_,complete⟩ :=
    build (m := m) (n := n) Finset.univ V D (fun _ _ => 0)
  refine ⟨pool,program,?_⟩
  intro v d _
  have hv : pts (readInput v d) V = v := by
    funext i k
    simp [pts, pt, readInput, V]
  have hd : readInput v d D = d := by simp [readInput, D]
  refine ⟨fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  constructor
  · rintro hempty ⟨p,hp⟩
    have hs : Feasible Finset.univ V D (fun (_ : Fin n) _ => 0) (readInput v d) := by
      exact ⟨p,by rwa [hv,hd],fun i h => (h (Finset.mem_univ i)).elim⟩
    obtain ⟨z,mz,hz⟩ := complete _ hs
    rw [hv,hd] at hz
    have mem : z ∈ solutions pool v d := Finset.mem_filter.mpr ⟨mz,hz⟩
    rw [hempty] at mem
    exact Finset.notMem_empty _ mem
  · intro hn
    exact Finset.eq_empty_iff_forall_notMem.mpr fun z h => hn ⟨z,(Finset.mem_filter.mp h).2⟩

end
