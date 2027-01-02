import OMAStatements.S_oeis_a304321_c2

/-!
对每张转移表，称最小非空闭集为 Sink。不同的 Sink 互不相交。
w 对 r 个 Sink 的并赋权 (-1)^r，对其余子集赋权 0。
先固定转移表求子集权重之和，得到容斥消去。再固定子集对转移表求和，
利用子集内外的转移行可独立选择，得到倒数级数的递推和系数消失条件。
-/

open Finset OMA.S_oeis_a304321_c2
open scoped Classical
noncomputable section
namespace Automata
variable {m n : ℕ}
abbrev Table (m n : ℕ) := Fin m → Fin n → Fin m
abbrev States (m : ℕ) := Finset (Fin m)

def Closed (f : Table m n) (s : States m) := ∀ i ∈ s, ∀ a, f i a ∈ s

def Sink (f : Table m n) (s : States m) :=
  s.Nonempty ∧ Closed f s ∧ ∀ t ⊆ s, t.Nonempty → Closed f t → t = s

variable {f g : Table m n} {s t c d : States m}

lemma uniqueSink (hc : Sink f c) (hd : Sink f d) {x} (hx : x ∈ c) (hy : x ∈ d) :
    c = d := by
  have h : Closed f (c ∩ d) := by
    intro i hi a
    exact mem_inter.mpr ⟨hc.2.1 i (mem_inter.mp hi).1 a, hd.2.1 i (mem_inter.mp hi).2 a⟩
  have ne : (c ∩ d).Nonempty := ⟨x, mem_inter.mpr ⟨hx, hy⟩⟩
  exact (hc.2.2 _ inter_subset_left ne h).symm.trans (hd.2.2 _ inter_subset_right ne h)

lemma hasSink (f : Table m n) (hm : 1 ≤ m) : ∃ c ⊆ univ, Sink f c := by
  let a := univ.filter (fun t : States m => t.Nonempty ∧ Closed f t)
  have ha : a.Nonempty := ⟨univ, mem_filter.mpr
    ⟨mem_univ _, ⟨⟨0, hm⟩, mem_univ _⟩, fun _ _ _ => mem_univ _⟩⟩
  obtain ⟨c, hc, hc'⟩ := exists_min_image a Finset.card ha
  exact ⟨c, subset_univ _, (mem_filter.mp hc).2.1, (mem_filter.mp hc).2.2,
    fun t ht hne hcl => eq_of_subset_of_card_le ht
      (hc' t (mem_filter.mpr ⟨mem_univ _, hne, hcl⟩))⟩

/-- 按最小状态所在的 Sink 递归计算带符号权重。 -/
def w (f : Table m n) (s : States m) : ℚ :=
  if h : s.Nonempty then
    -∑ t ∈ (s.erase (s.min' h)).powerset.attach,
      if Sink f (s \ t.val) then w f t.val else 0
  else 1
termination_by s.card
decreasing_by
  exact lt_of_le_of_lt (card_le_card (mem_powerset.mp t.property))
    (card_erase_lt_of_mem (min'_mem s h))

@[simp] lemma w_empty (f : Table m n) : w f ∅ = 1 := by rw [w]; simp

lemma peel {x} (hx : x ∈ s) (hl : ∀ y ∈ s, x ≤ y) :
    w f s = -∑ t ∈ (s.erase x).powerset, if Sink f (s \ t) then w f t else 0 := by
  rw [w, dif_pos (show s.Nonempty from ⟨x,hx⟩), (min'_eq_iff _ _ _).mpr ⟨hx,hl⟩]
  exact congrArg Neg.neg (sum_attach _ (fun t => if Sink f (s \ t) then w f t else 0))

lemma w_congr (h : ∀ i ∈ s, f i = g i) : w f s = w g s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have hx := min'_mem s hs
      rw [peel hx (min'_le _), peel (f := g) hx (min'_le _)]
      congr 1
      refine sum_congr rfl fun t ht => ?_
      have sub := mem_powerset.mp ht
      have ts := sub.trans (erase_subset _ _)
      have aux : ∀ u ⊆ s, Closed f u ↔ Closed g u := by
        intro u hu
        unfold Closed
        exact forall_congr' fun i => forall_congr' fun hi => by rw [h i (hu hi)]
      have he : Sink f (s \ t) ↔ Sink g (s \ t) := by
        unfold Sink
        rw [aux _ sdiff_subset]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          forall_congr' fun u => forall_congr' fun hu => by rw [aux u (hu.trans sdiff_subset)]
      rw [he, ih t (show t ⊂ s from ⟨ts, fun h' => notMem_erase _ _ (sub (h' hx))⟩) (fun i hi => h i (ts hi))]
    · simp [not_nonempty_iff_eq_empty.mp hs]

def total (f : Table m n) (s : States m) := ∑ t ∈ s.powerset, w f t

lemma splitTotal {x} (hx : x ∈ s) (hl : ∀ y ∈ s, x ≤ y) :
    total f s = total f (s.erase x) -
      ∑ u ∈ (s.erase x).powerset, ∑ t ∈ u.powerset,
        if Sink f (insert x u \ t) then w f t else 0 := by
  unfold total
  conv => lhs; arg 1; rw [← insert_erase hx]
  rw [sum_powerset_insert (notMem_erase _ _), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro u hu
  have sub := mem_powerset.mp hu
  have hn : x ∉ u := fun h => notMem_erase _ _ (sub h)
  have lo : ∀ y ∈ insert x u, x ≤ y := by
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · exact le_rfl
    · exact hl y (mem_erase.mp (sub h)).2
  rw [peel (mem_insert_self _ _) lo, erase_insert hn]

lemma removeSink {x} (hx : x ∈ s) (hl : ∀ y ∈ s, x ≤ y)
    (hc : Sink f c) (cs : c ⊆ s) (xc : x ∈ c) :
    total f s = total f (s.erase x) - total f (s \ c) := by
  rw [splitTotal hx hl]
  congr 1
  unfold total
  rw [sum_sigma' _ _ (fun u t => if Sink f (insert x u \ t) then w f t else 0),
    ← sum_filter]
  refine sum_bij' (fun p _ => p.2) (fun t _ => ⟨c.erase x ∪ t, t⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u,t⟩ h
    simp only [mem_filter, mem_sigma, mem_powerset] at h
    obtain ⟨⟨hu, ht⟩, he⟩ := h
    have eq := uniqueSink hc he xc (by grind)
    rw [mem_powerset]
    grind
  · intro t ht
    simp only [mem_filter, mem_sigma, mem_powerset] at *
    have eq : insert x (c.erase x ∪ t) \ t = c := by ext; grind
    rw [eq]
    grind
  · rintro ⟨u,t⟩ h
    simp only [mem_filter, mem_sigma, mem_powerset] at h
    obtain ⟨⟨hu, ht⟩, he⟩ := h
    have eq := uniqueSink hc he xc (by grind)
    have eu : c.erase x ∪ t = u := by ext; grind
    simp only [eu]
  · intros; rfl
  · intros; rfl

lemma total_eq (f : Table m n) (s : States m) :
    total f s = if ∃ c ⊆ s, Sink f c then 0 else 1 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let x := s.min' hs
      have hx : x ∈ s := min'_mem _ _
      have hl : ∀ y ∈ s, x ≤ y := min'_le _
      have he := ih _ (erase_ssubset hx)
      by_cases h : ∃ c ⊆ s, Sink f c ∧ x ∈ c
      · obtain ⟨c, cs, hc, xc⟩ := h
        have heq : (∃ d ⊆ s.erase x, Sink f d) ↔ ∃ d ⊆ s \ c, Sink f d := by
          constructor
          · rintro ⟨d, hd, hd'⟩
            refine ⟨d, ?_, hd'⟩
            intro y hy
            refine mem_sdiff.mpr ⟨(mem_erase.mp (hd hy)).2, fun yc => ?_⟩
            have eq := uniqueSink hc hd' yc hy
            exact notMem_erase _ _ (hd (eq ▸ xc))
          · rintro ⟨d, hd, hd'⟩
            exact ⟨d, by grind, hd'⟩
        have lt : s \ c ⊂ s := ⟨sdiff_subset, fun h' => (mem_sdiff.mp (h' hx)).2 xc⟩
        rw [removeSink hx hl hc cs xc, he, ih _ lt, if_pos (show ∃ d ⊆ s, Sink f d from ⟨c, cs, hc⟩)]
        simp only [heq, sub_self]
      · have heq : (∃ d ⊆ s.erase x, Sink f d) ↔ ∃ d ⊆ s, Sink f d := by
          grind
        rw [splitTotal hx hl, he]
        simp only [heq, sub_eq_self]
        refine sum_eq_zero fun u hu => sum_eq_zero fun t ht => if_neg ?_
        rw [mem_powerset] at hu ht
        intro h'
        exact h ⟨_, by grind, h', by grind⟩
    · have hn : ¬ ∃ c ⊆ s, Sink f c := by
        rintro ⟨c, cs, hc⟩
        exact hs (hc.1.mono cs)
      rw [if_neg hn, not_nonempty_iff_eq_empty.mp hs]
      simp [total]


/-- 将转移表的状态重标号到指定子集。 -/
abbrev SC (n k : ℕ) := {δ : Table k n // Strong δ}

def rows (e : Fin c.card ≃ ↥c) (δ : SC n c.card) (i : ↥c) (a : Fin n) : Fin m :=
  (e (δ.val (e.symm i) a)).val

lemma rows_inj (e : Fin c.card ≃ ↥c) : Function.Injective (rows (n := n) e) := by
  intro p q h
  apply Subtype.ext
  funext i a
  apply e.injective
  apply Subtype.ext
  simpa [rows] using congrFun (congrFun h (e i)) a

lemma sink_iff (e : Fin c.card ≃ ↥c) (hc : c.Nonempty) (f : Table m n) :
    Sink f c ↔ ∃ δ : SC n c.card, rows e δ = (fun i : ↥c => f i.val) := by
  let ι := fun i => (e i).val
  have inj : Function.Injective ι := fun _ _ h => e.injective (Subtype.ext h)
  have cover : ∀ y ∈ c, ∃ i, ι i = y := by
    intro y hy
    exact ⟨e.symm ⟨y,hy⟩, by simp [ι]⟩
  constructor
  · intro hf
    let δ : Table c.card n := fun i a => e.symm ⟨f (ι i) a, hf.2.1 _ (e i).property a⟩
    have step : ∀ i a, ι (δ i a) = f (ι i) a := by simp [δ, ι]
    have hδ : Strong δ := by
      intro t ht hcl
      have h : Closed f (t.image ι) := by
        intro y hy a
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨δ i a, hcl i hi a, step i a⟩
      have eq := hf.2.2 (t.image ι) (by
        intro y hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        exact (e i).property) (ht.image _) h
      apply eq_univ_of_forall
      intro i
      have hi : ι i ∈ t.image ι := by rw [eq]; exact (e i).property
      obtain ⟨j,hj,he⟩ := mem_image.mp hi
      exact inj he ▸ hj
    exact ⟨⟨δ,hδ⟩, by funext i a; simp [rows, δ, ι]⟩
  · rintro ⟨δ, hδ⟩
    have step : ∀ i a, ι (δ.val i a) = f (ι i) a := by
      intro i a
      simpa [rows, ι] using congrFun (congrFun hδ (e i)) a
    refine ⟨hc, ?_, ?_⟩
    · intro y hy a
      obtain ⟨i,rfl⟩ := cover y hy
      rw [← step]
      exact (e _).property
    · intro t ht hne hcl
      let u := univ.filter (fun i => ι i ∈ t)
      obtain ⟨y,hy⟩ := hne
      obtain ⟨i,rfl⟩ := cover y (ht hy)
      have hu : u = univ := δ.property u ⟨i, mem_filter.mpr ⟨mem_univ _,hy⟩⟩ (by
        intro j hj a
        exact mem_filter.mpr ⟨mem_univ _, by rw [step]; exact hcl _ (mem_filter.mp hj).2 a⟩)
      apply Subset.antisymm ht
      intro z hz
      obtain ⟨j,rfl⟩ := cover z hz
      exact (mem_filter.mp (show j ∈ u by rw [hu]; exact mem_univ _)).2


/-- 将 c 内外的转移行分开，只有外部的行影响 t 的权重。 -/
lemma separate (n : ℕ) (hc : c.Nonempty) (ht : ∀ i ∈ t, i ∉ c) :
    ((m : ℚ)^n)^c.card * (∑ f : Table m n, if Sink f c then w f t else 0) =
      (OMA.S_oeis_a304321_c2.count n c.card : ℚ) * ∑ f : Table m n, w f t := by
  let e : Fin c.card ≃ ↥c := (Fintype.equivFinOfCardEq (Fintype.card_coe c)).symm
  let E := Equiv.piEquivPiSubtypeProd (fun i => i ∈ c) (fun _ => Fin n → Fin m)
  let good := univ.image (rows (n := n) e)
  have hg : good.card = OMA.S_oeis_a304321_c2.count n c.card := by
    unfold good OMA.S_oeis_a304321_c2.count
    rw [card_image_of_injective _ (rows_inj e), card_univ, Nat.card_eq_fintype_card]
  have eq : ∀ p, Sink (E.symm p) c ↔ p.1 ∈ good := by
    intro p
    rw [sink_iff e hc]
    change (∃ δ : SC n c.card, rows e δ = (E (E.symm p)).1) ↔ _
    rw [E.apply_symm_apply]
    simp [good]
  rw [← Equiv.sum_comp E.symm (fun f => if Sink f c then w f t else 0),
    ← Equiv.sum_comp E.symm (fun f => w f t), Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [sum_comm, sum_comm (f := fun r u => w (E.symm (r,u)) t), mul_sum, mul_sum]
  apply sum_congr rfl
  intro u _
  let z : ↥c → Fin n → Fin m := fun i _ => i.val
  have hw : ∀ r, w (E.symm (r,u)) t = w (E.symm (z,u)) t := by
    intro r
    apply w_congr
    intro i hi
    have h := congrFun (congrArg Prod.snd (E.apply_symm_apply (r,u))) ⟨i, ht i hi⟩
    exact h.trans (congrFun (congrArg Prod.snd (E.apply_symm_apply (z,u))) ⟨i, ht i hi⟩).symm
  simp_rw [eq, hw]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, sum_const, hg, card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
  ring

/-- 倒数级数的指数生成函数系数，尚未除以阶乘。 -/
def b (n : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 => -∑ j ∈ (range (k+1)).attach,
      (k.choose j.val : ℚ) * (OMA.S_oeis_a304321_c2.count n (k-j.val+1) : ℚ) * b n j.val
termination_by k => k
decreasing_by exact mem_range.mp j.property

lemma b_succ (n k : ℕ) : b n (k+1) =
    -∑ j ∈ range (k+1), (k.choose j : ℚ) * (OMA.S_oeis_a304321_c2.count n (k-j+1) : ℚ) * b n j := by
  rw [b]
  exact congrArg Neg.neg (sum_attach _ (fun j => (k.choose j : ℚ) *
    (OMA.S_oeis_a304321_c2.count n (k-j+1) : ℚ) * b n j))


lemma sum_by_size (s : States m) (a : ℕ → ℚ) :
    ∑ t ∈ s.powerset, a t.card =
      ∑ j ∈ range (s.card+1), (s.card.choose j : ℚ) * a j := by
  rw [sum_powerset]
  exact sum_congr rfl fun j _ => by rw [sum_powersetCard, nsmul_eq_mul]

/-- 固定子集，对全部转移表求权重之和。每个外部状态贡献一行任意转移。 -/
lemma sum_w (n : ℕ) (hm : 1 ≤ m) (s : States m) :
    ∑ f : Table m n, w f s = b n s.card * ((m : ℚ)^n)^(m-s.card) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let x := s.min' hs
      let u := s.erase x
      have hx : x ∈ s := min'_mem _ _
      have hl : ∀ y ∈ s, x ≤ y := min'_le _
      have hsize : s.card = u.card+1 := (card_erase_add_one hx).symm
      have hm' : s.card ≤ m := by simpa using card_le_univ s
      let P := (m : ℚ)^n
      let a := fun j => (OMA.S_oeis_a304321_c2.count n (u.card-j+1) : ℚ) * b n j
      have aux : ∀ t ∈ u.powerset,
          (∑ f : Table m n, if Sink f (s \ t) then w f t else 0) =
            a t.card * P^(m-s.card) := by
        intro t ht
        have hu := mem_powerset.mp ht
        have ts : t ⊆ s := hu.trans (erase_subset _ _)
        have xt : x ∉ t := fun h => notMem_erase _ _ (hu h)
        have ne : (s \ t).Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,xt⟩⟩
        have htu := card_le_card hu
        have hcard : (s \ t).card = u.card-t.card+1 := by
          rw [card_sdiff_of_subset ts]; omega
        have hpow : P^(m-t.card) = P^(s \ t).card * P^(m-s.card) := by
          rw [← pow_add]; congr 1; omega
        have hP : P ≠ 0 := by unfold P; positivity
        apply mul_left_cancel₀ (pow_ne_zero (s \ t).card hP)
        rw [separate n ne (fun i hi h => (mem_sdiff.mp h).2 hi),
          ih _ ⟨ts,fun h => xt (h hx)⟩]
        change _ * (b n t.card * P^(m-t.card)) = _
        rw [hpow, hcard]
        unfold a
        ring
      simp_rw [peel hx hl]
      rw [sum_neg_distrib, sum_comm]
      change -(∑ t ∈ u.powerset, ∑ f : Table m n, if Sink f (s \ t) then w f t else 0) =
        b n s.card * P^(m-s.card)
      rw [sum_congr rfl aux, ← sum_mul, sum_by_size u a, hsize, b_succ, neg_mul]
      simp only [a, mul_assoc]
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [b, Table]

lemma vanish (n m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range (m+1), (m.choose j : ℚ) * (b n j * ((m : ℚ)^n)^(m-j)) = 0 := by
  have h : ∑ f : Table m n, total f univ = 0 := by
    exact sum_eq_zero fun f _ => by rw [total_eq, if_pos (hasSink f hm)]
  unfold total at h
  rw [sum_comm] at h
  simp_rw [sum_w n hm] at h
  rw [sum_by_size univ (fun j => b n j * ((m : ℚ)^n)^(m-j)), card_univ, Fintype.card_fin] at h
  exact h


open PowerSeries

def egf (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun j => a j / j.factorial)

lemma egf_mul (a d : ℕ → ℚ) (k : ℕ) :
    (k.factorial : ℚ) * coeff k (egf a * egf d) =
      ∑ j ∈ range (k+1), (k.choose j : ℚ) * (a j * d (k-j)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (egf a) * coeff j (egf d)), mul_sum]
  apply sum_congr rfl
  intro j hj
  have he : (k.choose j : ℚ) * j.factorial * (k-j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hj))
  simp only [egf, coeff_mk]
  rw [← he]
  have hj' : (j.factorial : ℚ) ≠ 0 := by positivity
  have hk' : ((k-j).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma egf_deriv (a : ℕ → ℚ) (k : ℕ) :
    (k.factorial : ℚ) * coeff k (-(derivative ℚ (egf a))) = -a (k+1) := by
  rw [map_neg, coeff_derivative, egf, coeff_mk, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp

end Automata

open Automata PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a304321_c2.main := by
  intro n _
  refine ⟨egf (b n), ?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff, egf, coeff_mk]
    simp [b]
  · intro m hm
    change coeff m (egf (b n) * egf (fun j => ((m : ℚ)^n)^j)) = 0
    apply mul_left_cancel₀ (show (m.factorial : ℚ) ≠ 0 by positivity)
    rw [egf_mul, mul_zero]
    exact vanish n m hm
  · change -(derivative ℚ (egf (b n))) =
      egf (b n) * egf (fun k => (OMA.S_oeis_a304321_c2.count n (k+1) : ℚ))
    ext k
    apply mul_left_cancel₀ (show (k.factorial : ℚ) ≠ 0 by positivity)
    rw [egf_deriv, egf_mul, b_succ, neg_neg]
    apply sum_congr rfl
    intro j _
    ring

