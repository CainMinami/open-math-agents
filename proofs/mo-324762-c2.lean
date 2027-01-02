import OMAStatements.S_mo_324762_c2

namespace OMA.S_mo_324762_c2
open MvPolynomial
noncomputable section

variable {σ K : Type} [Field K]

lemma stopNow {α : Type} {s : α → Option α} {x : α} (h : s x = none) : Stops s x x :=
  ⟨0, rfl, h⟩

lemma takeStep {α : Type} {s : α → Option α} {x y z : α} (h : s x = some y)
    (t : Stops s y z) : Stops s x z := by
  obtain ⟨k, hk, he⟩ := t
  refine ⟨k+1, ?_, he⟩
  rw [Function.iterate_succ_apply]
  simpa only [h, Option.getD_some] using hk

/-- 有界表示记录每个单项式倍数在消去之前的次数。 -/
inductive BoundedSum (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (B : M.syn → Prop) : MvPolynomial σ K → Prop
  | zero : BoundedSum M G B 0
  | term {b : MvPolynomial σ K} (hb : b ∈ G) (hn : b ≠ 0) (u : σ →₀ ℕ) (a : K)
      (hu : B (M.toSyn (u + M.degree b))) : BoundedSum M G B (monomial u a * b)
  | add {p q : MvPolynomial σ K} : BoundedSum M G B p → BoundedSum M G B q → BoundedSum M G B (p + q)

variable {M : MonomialOrder σ} {G : List (MvPolynomial σ K)} {p q : MvPolynomial σ K} {B D : M.syn → Prop}

def generated (G : List (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) := Ideal.span {b | b ∈ G}

lemma BoundedSum.mem (h : BoundedSum M G B p) : p ∈ generated G := by
  induction h with
  | zero => exact zero_mem _
  | term hb _ _ _ _ => exact Ideal.mul_mem_left _ _ (Ideal.subset_span hb)
  | add _ _ i j => exact add_mem i j

lemma BoundedSum.weaken (h : BoundedSum M G B p) (f : ∀ d, B d → D d) : BoundedSum M G D p := by
  induction h with
  | zero => exact .zero
  | term hb hn u a hu => exact .term hb hn u a (f _ hu)
  | add _ _ i j => exact .add i j

lemma BoundedSum.shift (h : BoundedSum M G B p) (v : σ →₀ ℕ) (c : K)
    (f : ∀ d, B d → D (M.toSyn v + d)) : BoundedSum M G D (monomial v c * p) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | term hb hn u a hu =>
    rw [← mul_assoc, monomial_mul]
    exact .term hb hn _ _ (by rw [add_assoc, map_add M.toSyn v]; exact f _ hu)
  | add _ _ i j => rw [mul_add]; exact .add i j

lemma BoundedSum.scale (h : BoundedSum M G B p) (a : K) : BoundedSum M G B (C a * p) := by
  simpa only [monomial_zero'] using
    (h.shift (D := B) 0 a (by simp))

def Normal (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (p : MvPolynomial σ K) : Prop :=
  p ≠ 0 → ∀ b ∈ G, b ≠ 0 → ¬ M.degree b ≤ M.degree p

def Reduced (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (p r : MvPolynomial σ K) : Prop :=
  Stops (inner M G) p r ∧ Normal M G r ∧ BoundedSum M G (· ≤ M.toSyn (M.degree p)) (p - r)

lemma innerExists (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) (p : MvPolynomial σ K) :
    ∃ r, Reduced M G p r := by
  classical
  induction p using (InvImage.wf (fun p : MvPolynomial σ K => M.toSyn (M.degree p)) wellFounded_lt).induction with
  | h p ih =>
    by_cases hp : p = 0
    · subst p
      exact ⟨0, stopNow (by simp [inner]), fun h => (h rfl).elim, by rw [sub_self]; exact .zero⟩
    cases hd : divisor M G p with
    | none =>
      refine ⟨p, stopNow (by simp [inner, hp, hd]), ?_, by rw [sub_self]; exact .zero⟩
      intro _ b hb hn hle
      exact List.find?_eq_none.mp hd b hb (decide_eq_true ⟨hn, hle⟩)
    | some b =>
      unfold divisor at hd
      have hb : b ∈ G := List.mem_of_find?_eq_some hd
      obtain ⟨hn, hle⟩ : b ≠ 0 ∧ M.degree b ≤ M.degree p :=
        by simpa using List.find?_some hd
      have hs : inner M G p = some (cancelHead M p b) := by rw [inner, if_neg hp, divisor, hd]; rfl
      by_cases hz : M.degree p = 0
      · have hbz : M.degree b = 0 := le_bot_iff.mp (hz ▸ hle : M.degree b ≤ 0)
        rw [cancelHead, if_pos hz] at hs
        refine ⟨0, takeStep hs (stopNow (by simp [inner])), fun h => (h rfl).elim, ?_⟩
        rw [sub_zero]
        have hu := M.leadingCoeff_ne_zero_iff.mpr hn
        have ht : monomial 0 (M.leadingCoeff p / M.leadingCoeff b) * b = p := by
          calc
            _ = C (M.leadingCoeff p / M.leadingCoeff b) * C (M.leadingCoeff b) := by
              rw [monomial_zero', ← M.eq_C_of_degree_eq_zero hbz]
            _ = p := by rw [← map_mul, div_mul_cancel₀ _ hu, ← M.eq_C_of_degree_eq_zero hz]
        have hrep := (BoundedSum.term (M := M) (B := (· ≤ M.toSyn (M.degree p))) hb hn 0
          (M.leadingCoeff p / M.leadingCoeff b) (by simp [hbz, hz]))
        rw [ht] at hrep
        exact hrep
      have hu := M.isUnit_leadingCoeff.mpr hn
      have hlt : M.toSyn (M.degree (cancelHead M p b)) < M.toSyn (M.degree p) := by
        simpa only [cancelHead, if_neg hz, MonomialOrder.reduce, Units.val_inv_eq_inv_val,
          IsUnit.unit_spec] using MonomialOrder.degree_reduce_lt hu hle hz
      obtain ⟨r, hr, hnr, hrep⟩ := ih (cancelHead M p b) hlt
      refine ⟨r, takeStep hs hr, hnr, ?_⟩
      have ht : BoundedSum M G (· ≤ M.toSyn (M.degree p)) (p - cancelHead M p b) := by
        rw [cancelHead, if_neg hz, sub_sub_cancel]
        exact .term hb hn _ _ (by rw [tsub_add_cancel_of_le hle])
      simpa only [sub_add_sub_cancel] using ht.add (hrep.weaken (fun _ h => h.trans hlt.le))

def Closed (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) : Prop :=
  ∀ b ∈ G, ∀ c ∈ G, BoundedSum M G (· < M.toSyn (M.degree b ⊔ M.degree c)) (M.sPolynomial b c)

def initial (M : MonomialOrder σ) (G : List (MvPolynomial σ K)) : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun d => monomial d (1 : K)) '' (M.degree '' {b | b ∈ G ∧ b ≠ 0}))

lemma grows (hn : p ≠ 0) (hr : Normal M G p) : initial M G < initial M (p :: G) := by
  classical
  apply lt_of_le_not_ge
  · apply Ideal.span_mono
    exact Set.image_mono (Set.image_mono (fun b hb => ⟨List.mem_cons_of_mem _ hb.1, hb.2⟩))
  intro h
  have hx : monomial (M.degree p) (1 : K) ∈ initial M G :=
    h (Ideal.subset_span ⟨_, ⟨p, ⟨List.mem_cons_self, hn⟩, rfl⟩, rfl⟩)
  obtain ⟨_, ⟨b, ⟨hb, hb0⟩, rfl⟩, hle⟩ :=
    mem_ideal_span_monomial_image.mp hx (M.degree p) (by simp)
  exact hr hn b hb hb0 hle

lemma outerExists [Finite σ] (M : MonomialOrder σ) (H : Reducer σ K)
    (hH : ∀ G p, Reduced M G p (H G p)) (G : List (MvPolynomial σ K)) :
    ∃ F, Stops (outer M H) G F ∧ generated F = generated G ∧ Closed M F := by
  classical
  induction G using (InvImage.wf (initial (K := K) M) wellFounded_gt).induction with
  | h G ih =>
    cases hd : (remainders M H G).find? (fun p => decide (p ≠ 0)) with
    | none =>
      refine ⟨G, stopNow (by rw [outer, hd]; rfl), rfl, ?_⟩
      intro b hb c hc
      have hm : H G (M.sPolynomial b c) ∈ remainders M H G :=
        List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
      have hz : H G (M.sPolynomial b c) = 0 := by
        by_contra hn
        exact List.find?_eq_none.mp hd _ hm (decide_eq_true hn)
      by_cases hs : M.sPolynomial b c = 0
      · rw [hs]; exact .zero
      have hr := (hH G (M.sPolynomial b c)).2.2
      rw [hz, sub_zero] at hr
      exact hr.weaken fun _ h => h.trans_lt (M.degree_sPolynomial_lt_sup_degree hs)
    | some p =>
      have hn : p ≠ 0 := by simpa using List.find?_some hd
      obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hd)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      obtain ⟨_, hr, hrep⟩ := hH G (M.sPolynomial b c)
      obtain ⟨F, ht, heq, hclosed⟩ := ih _ (grows hn hr)
      refine ⟨F, takeStep (by rw [outer, hd]; rfl) ht, heq.trans ?_, hclosed⟩
      have hs : M.sPolynomial b c ∈ generated G :=
        MonomialOrder.sPolynomial_mem_ideal (Ideal.subset_span hb) (Ideal.subset_span hc)
      have hm := sub_mem hs hrep.mem
      rw [sub_sub_cancel] at hm
      apply le_antisymm
      · apply Ideal.span_le.mpr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hm
        · exact Ideal.subset_span hx
      · exact Ideal.span_mono (fun _ h => List.mem_cons_of_mem _ h)

lemma unrestricted (M : MonomialOrder σ) (h : p ∈ generated G) :
    BoundedSum M G (fun _ => True) p := by
  induction h using Submodule.span_induction with
  | mem b hb =>
    by_cases hn : b = 0
    · rw [hn]; exact .zero
    simpa using (BoundedSum.term (M := M) (G := G) (B := fun _ => True) hb hn 0 1 trivial)
  | zero => exact .zero
  | add _ _ _ _ i j => exact .add i j
  | smul a b _ i =>
    rw [smul_eq_mul]
    induction a using MvPolynomial.induction_on' with
    | monomial u c => exact i.shift u c (fun _ _ => trivial)
    | add x y ix iy => rw [add_mul]; exact .add ix iy

lemma maxBound (h : BoundedSum M G B p) :
    p = 0 ∨ ∃ d : M.syn, B d ∧ BoundedSum M G (· ≤ d) p := by
  induction h with
  | zero => exact .inl rfl
  | term hb hn u a hu => exact .inr ⟨_, hu, .term hb hn u a le_rfl⟩
  | @add x y _ _ i j =>
    rcases i with rfl | ⟨d, hd, hx⟩
    · simpa only [zero_add] using j
    rcases j with rfl | ⟨e, he, hy⟩
    · exact .inr ⟨_, hd, by rwa [add_zero]⟩
    rcases le_total d e with h | h
    · exact .inr ⟨_, he, .add (hx.weaken fun _ ht => ht.trans h) hy⟩
    · exact .inr ⟨_, hd, .add hx (hy.weaken fun _ ht => ht.trans h)⟩

/-- 在同一次数上固定一个消元多项式。其余最高次项与它配对，
差是某个 S 多项式的单项式倍数。 -/
lemma pivot (hG : Closed M G) {d : σ →₀ ℕ} {c : MvPolynomial σ K}
    (hc : c ∈ G) (hle : M.degree c ≤ d)
    (h : BoundedSum M G (· ≤ M.toSyn d) p) :
    BoundedSum M G (· < M.toSyn d)
      (C (M.leadingCoeff c) * p - monomial (d - M.degree c) (coeff d p) * c) := by
  classical
  induction h with
  | zero => simp; exact .zero
  | add _ _ i j =>
    rw [mul_add, coeff_add, map_add, add_mul, add_sub_add_comm]
    exact .add i j
  | @term b hb hn u a hu =>
    rcases lt_or_eq_of_le hu with ht | ht
    · have hz : coeff d (monomial u a * b) = 0 := by
        apply M.coeff_eq_zero_of_lt
        apply lt_of_le_of_lt M.degree_mul_le
        apply lt_of_le_of_lt _ ht
        rw [map_add, map_add M.toSyn u]
        exact add_le_add (M.degree_monomial_le a) le_rfl
      rw [hz, map_zero, zero_mul, sub_zero]
      exact (BoundedSum.term (M := M) (B := (· < M.toSyn d)) hb hn u a ht).scale _
    have he := M.toSyn.injective ht
    have hb' : M.degree b ≤ d := he ▸ self_le_add_left _ _
    have hl : M.degree b ⊔ M.degree c ≤ d := sup_le hb' hle
    have ha : coeff d (monomial u a * b) = a * M.leadingCoeff b := by
      rw [← he, M.coeff_mul_of_add_of_degree_le (M.degree_monomial_le a) le_rfl]
      simp [coeff_monomial, MonomialOrder.leadingCoeff]
    have hr := (hG b hb c hc).shift (D := (· < M.toSyn d)) (d - (M.degree b ⊔ M.degree c)) a
      (by
        intro x hx
        apply lt_of_lt_of_eq (add_lt_add_of_le_of_lt le_rfl hx)
        rw [← map_add, tsub_add_cancel_of_le hl])
    rw [M.sPolynomial_def, mul_sub, ← mul_assoc, ← mul_assoc _ _ c, monomial_mul, monomial_mul,
      tsub_add_tsub_cancel hl le_sup_left, tsub_add_tsub_cancel hl le_sup_right] at hr
    rw [ha, ← mul_assoc, C_mul_monomial, mul_comm (M.leadingCoeff c)]
    rwa [show d - M.degree b = u by rw [← he, add_tsub_cancel_right]] at hr

lemma lowerBound (hG : Closed M G) {d : σ →₀ ℕ}
    (h : BoundedSum M G (· ≤ M.toSyn d) p) (hlt : M.toSyn (M.degree p) < M.toSyn d) :
    BoundedSum M G (· < M.toSyn d) p := by
  by_cases he : ∃ c ∈ G, c ≠ 0 ∧ M.degree c ≤ d
  · obtain ⟨c, hc, hn, hle⟩ := he
    have hr := (pivot hG hc hle h).scale (M.leadingCoeff c)⁻¹
    rw [M.coeff_eq_zero_of_lt hlt, map_zero, zero_mul, sub_zero, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (M.leadingCoeff_ne_zero_iff.mpr hn), map_one, one_mul] at hr
    exact hr
  clear hlt
  induction h with
  | zero => exact .zero
  | add _ _ i j => exact .add i j
  | @term b hb hn u a hu =>
    apply BoundedSum.term hb hn u a
    refine lt_of_le_of_ne hu fun hh => he ⟨b, hb, hn, ?_⟩
    rw [← M.toSyn.injective hh]
    exact self_le_add_left _ _

/-- 对表示中出现的最大次数作良基归纳，消去所有超出目标次数的项。 -/
lemma standardRep (hG : Closed M G) (h : p ∈ generated G) :
    BoundedSum M G (· ≤ M.toSyn (M.degree p)) p := by
  by_cases hz : p = 0
  · subst p; exact .zero
  obtain ⟨d, _, hd⟩ := (maxBound (unrestricted M h)).resolve_left hz
  induction d using (wellFounded_lt (α := M.syn)).induction with
  | h d ih =>
    rcases le_or_gt d (M.toSyn (M.degree p)) with he | he
    · exact hd.weaken fun _ h => h.trans he
    obtain ⟨v, rfl⟩ := M.toSyn.surjective d
    obtain ⟨e, he', he''⟩ := (maxBound (lowerBound hG hd he)).resolve_left hz
    exact ih e he' he''

section Elimination
variable {n m r : ℕ}

open MonomialOrder in
lemma lexDown {u v : V n m →₀ ℕ} (h : lex.toSyn u ≤ lex.toSyn v)
    (hv : ∀ i : Fin n, v (xi i) = 0) : ∀ i : Fin n, u (xi i) = 0 := by
  rcases h.eq_or_lt with h | h
  · rwa [lex.toSyn.injective h]
  obtain ⟨j, hj, hj'⟩ := Finsupp.lex_def.mp (MonomialOrder.lex_lt_iff.mp h)
  obtain ⟨j, rfl⟩ := toLex.surjective j
  cases j with
  | inl i => exact (Nat.not_lt_zero _ ((hv i) ▸ (show u (xi i) < v (xi i) from hj'))).elim
  | inr j =>
    intro i
    exact (hj (xi i) (Sum.Lex.inl_lt_inr i j)).trans (hv i)

lemma noX {p : MvPolynomial (V n m) K}
    (hp : ∀ i : Fin n, MonomialOrder.lex.degree p (xi i) = 0) :
    ∀ i : Fin n, xi i ∉ p.vars := by
  intro i hi
  obtain ⟨u, hu, hi⟩ := (mem_vars_iff_mem_support _).mp hi
  exact (Finsupp.mem_support_iff.mp hi) (lexDown (MonomialOrder.lex.le_degree hu) hp i)

lemma pureDegree (p : MvPolynomial (Fin m) K) :
    ∀ i : Fin n, MonomialOrder.lex.degree (rename (yi (n := n)) p) (xi i) = 0 := by
  intro i
  by_contra hn
  have hz := MonomialOrder.ne_zero_of_degree_ne_zero (m := MonomialOrder.lex)
    (f := rename (yi (n := n)) p) (fun h => hn (by rw [h]; rfl))
  have hi := (mem_vars_iff_mem_support (xi (m := m) i)).mpr
    ⟨_, MonomialOrder.lex.degree_mem_support hz, Finsupp.mem_support_iff.mpr hn⟩
  obtain ⟨j, _, he⟩ := mem_vars_rename _ _ hi
  exact Sum.inr_ne_inl (toLex.injective he)

lemma project_rename (p : MvPolynomial (Fin m) K) :
    projectY (rename (yi (n := n)) p) = p := by
  have he : (projectY (n := n) (m := m) (K := K)).comp (rename yi) = AlgHom.id _ _ := by
    ext j
    simp [projectY, yi]
  exact DFunLike.congr_fun he p

lemma lift_output {G : List (MvPolynomial (V n m) K)} {p : MvPolynomial (Fin m) K}
    (h : p ∈ output G) : rename (yi (n := n)) p ∈ G := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  obtain ⟨hb, ht⟩ := List.mem_filter.mp hb
  have hfree : ∀ i : Fin n, xi i ∉ b.vars := of_decide_eq_true ht
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range b (yi (n := n) (m := m))
    (fun _ _ e => Sum.inr.inj (toLex.injective e)) (by
      intro j hj
      obtain ⟨j, rfl⟩ := toLex.surjective j
      cases j with
      | inl i => exact (hfree i hj).elim
      | inr j => exact ⟨j, rfl⟩)
  rwa [project_rename]

lemma eliminate {G : List (MvPolynomial (V n m) K)} (hG : Closed MonomialOrder.lex G) :
    generated (output G) = (generated G).comap (rename yi).toRingHom := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro p hp
    exact Ideal.subset_span (lift_output hp)
  intro p hp
  change rename yi p ∈ generated G at hp
  have hr := standardRep hG hp
  have he : ∀ (q : MvPolynomial (V n m) K),
      BoundedSum MonomialOrder.lex G
        (· ≤ MonomialOrder.lex.toSyn (MonomialOrder.lex.degree (rename (yi (n := n)) p))) q →
      projectY q ∈ generated (output G) := by
    intro q hq
    induction hq with
    | zero => rw [map_zero]; exact zero_mem _
    | add _ _ i j => rw [map_add]; exact add_mem i j
    | @term b hb _ u a hu =>
      have hd := (MonomialOrder.lex.toSyn_monotone
        (show MonomialOrder.lex.degree b ≤ u + MonomialOrder.lex.degree b from
          self_le_add_left _ _)).trans hu
      have ht := noX (lexDown hd (pureDegree p))
      rw [map_mul]
      apply Ideal.mul_mem_left
      apply Ideal.subset_span
      exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true ht⟩, rfl⟩
  simpa only [project_rename] using he _ hr

/-- 代入图方程，把消元理想识别为关系理想。 -/
lemma graphRelations (g : Fin r → MvPolynomial (Fin n) K) (f : Fin m → MvPolynomial (Fin n) K) :
    (generated (graph g f)).comap (rename yi).toRingHom =
      (Ideal.span (Set.range g)).comap (aeval f).toRingHom := by
  let J := generated (graph g f)
  let I := Ideal.span (Set.range g)
  let ev : MvPolynomial (V n m) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval fun i => Sum.elim X f (ofLex i)
  have ex : ev.comp (rename xi) = AlgHom.id _ _ := by
    ext i
    simp [ev, xi]
  have ey : ev.comp (rename yi) = aeval f := by
    ext j
    simp [ev, yi]
  have ex' (p : MvPolynomial (Fin n) K) : ev (rename xi p) = p := DFunLike.congr_fun ex p
  have hj : J ≤ I.comap ev.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    change ev p ∈ I
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      rw [ex']
      exact Ideal.subset_span (Set.mem_range_self i)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      rw [map_sub, ex']
      simp [ev, yi]
  have hi : I ≤ J.comap (rename xi).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
  let π := Ideal.Quotient.mkₐ K J
  have he : π.comp (rename yi) = (π.comp (rename xi)).comp (aeval f) := by
    ext j
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span (List.mem_append.mpr (.inr (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  ext p
  change rename yi p ∈ J ↔ aeval f p ∈ I
  constructor
  · intro h
    have hx : ev (rename yi p) ∈ I := hj h
    rwa [show ev (rename yi p) = aeval f p from DFunLike.congr_fun ey p] at hx
  · intro h
    have hx : rename xi (aeval f p) ∈ J := hi h
    have hp : π (rename yi p) = π (rename xi (aeval f p)) := DFunLike.congr_fun he p
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hp.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx))

lemma correctOutput (g : Fin r → MvPolynomial (Fin n) K) (f : Fin m → MvPolynomial (Fin n) K)
    {G : List (MvPolynomial (V n m) K)} (he : generated G = generated (graph g f))
    (hc : Closed MonomialOrder.lex G) : Correct g f (output G) := by
  have h := eliminate hc
  rw [he, graphRelations] at h
  refine ⟨h, ?_⟩
  let ev : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K := aeval f
  let B := ev.range
  let φ := ev.rangeRestrict
  let J := (Ideal.span (Set.range g)).comap B.val.toRingHom
  change Ideal.span {b : B | b ∈ (output G).map φ} = J
  have hh : generated (output G) = J.comap φ.toRingHom := h
  have hm := congrArg (Ideal.map φ.toRingHom) hh
  rw [Ideal.map_comap_of_surjective φ.toRingHom ev.rangeRestrict_surjective, generated,
    Ideal.map_span] at hm
  have hs : {b : B | b ∈ (output G).map φ} = φ.toRingHom '' {x | x ∈ output G} := by
    ext b
    exact List.mem_map
  rw [hs]
  exact hm

end Elimination
end
end OMA.S_mo_324762_c2

open OMA.S_mo_324762_c2

theorem OMA.solution : type_of% @OMA.S_mo_324762_c2.main := by
  intro K inst n m
  choose H hH using innerExists (K := K) (MonomialOrder.lex (σ := V n m))
  refine ⟨H, fun G p => (hH G p).1, ?_⟩
  intro r g f
  obtain ⟨G, hs, he, hc⟩ := outerExists MonomialOrder.lex H hH (graph g f)
  exact ⟨G, hs, correctOutput g f he hc⟩
