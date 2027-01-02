import OMAStatements.S_mo_425205_c2


/-!
The maximal family has a common prime by Bertrand's postulate, and every
pair extends to a maximal member. For the homology calculation it suffices
that each first vertex has a second neighbour and the two blocks are simplices.

A cycle with zero net mixed coefficients can be filled by coning its
mixed tails inside their respective incidence simplices, then filling
the two pure components. In degree one the net coefficients sum to zero.
Conversely any such vector is realised using one mixed edge at each index
and filling its endpoints inside the two simplices. This works over ℤ.
-/

open Finset
namespace OMA.S_mo_425205_c2
noncomputable section

theorem covers_maximal (r : ℕ) (hr : 0 < r) : Covers (MaximalFamily r) := by
  classical
  constructor
  · obtain ⟨a, ha, hla, hua⟩ :=
      Nat.exists_prime_lt_and_le_two_mul ((r + 2) / 2) (by omega)
    let primes := (Finset.range (r + 3)).filter Nat.Prime
    have hmem : ∀ q, q ∈ primes ↔ q < r + 3 ∧ Nat.Prime q := by
      intro q
      simp [primes]
    have ham : a ∈ primes := (hmem a).2 ⟨by omega, ha⟩
    obtain ⟨b, hbm, hbmax⟩ := Finset.exists_max_image primes id ⟨a, ham⟩
    obtain ⟨hbu, hb⟩ := (hmem b).1 hbm
    have hba : a ≤ b := hbmax a ham
    have hb2 := hb.two_le
    let p : Idx r := ⟨b - 2, by omega⟩
    have hpb : p.val + 2 = b := by change b - 2 + 2 = b; omega
    have hpp : Nat.Prime (p.val + 2) := hpb.symm ▸ hb
    refine ⟨p, hpp, ?_, ?_⟩
    · intro q hq hqn
      rw [hpb]
      exact hbmax q ((hmem q).2 ⟨by omega, hq⟩)
    intro S hS
    unfold MaximalFamily at hS
    have hmax : Maximal Good S := (Finset.mem_filter.mp hS).2
    have hgood : Good (insert p S) := by
      intro i hi
      by_cases hip : i = p
      · subst i
        have hsub : ((insert p S).filter (fun j => p.val + 2 ∣ j.val + 2)) ⊆
            ({p} : Finset (Idx r)) := by
          intro j hj
          obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
          have hjbound : j.val < r + 1 := j.isLt
          have hk1 : k = 1 := by
            by_cases hk0 : k = 0
            · rw [hk0, Nat.mul_zero] at hk
              omega
            by_contra hne
            have hmul := Nat.mul_le_mul_left (p.val + 2) (show 2 ≤ k by omega)
            omega
          rw [hk1, Nat.mul_one] at hk
          exact Finset.mem_singleton.mpr (Fin.ext (by omega))
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hiS := (Finset.mem_insert.mp hi).resolve_left hip
        apply le_trans _ (hmax.1 i hiS)
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hj', hd⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨?_, hd⟩
        rcases Finset.mem_insert.mp hj' with rfl | hjS
        · have heq := (Nat.dvd_prime_two_le hpp (show 2 ≤ i.val + 2 by omega)).mp hd
          exact (hip (Fin.ext (by omega))).elim
        · exact hjS
    exact hmax.2 hgood (Finset.subset_insert p S) (Finset.mem_insert_self p S)
  · intro i j
    let U : Finset (Idx r) := {i, j}
    have hU : Good U := by
      intro x _
      apply le_trans (Finset.card_filter_le _ _)
      exact (Finset.card_insert_le i {j}).trans (by simp)
    let candidates := (Finset.univ : Finset (Finset (Idx r))).filter
      (fun S => Good S ∧ U ⊆ S)
    have hs : ∀ S, S ∈ candidates ↔ Good S ∧ U ⊆ S := by
      intro S
      simp [candidates]
    obtain ⟨S, hS, hbest⟩ := Finset.exists_max_image candidates Finset.card
      ⟨U, (hs U).2 ⟨hU, le_rfl⟩⟩
    obtain ⟨hg, hu⟩ := (hs S).1 hS
    refine ⟨S, ?_, hu (by simp [U]), hu (by simp [U])⟩
    unfold MaximalFamily
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, ?_⟩
    intro T ht hst
    have hcard := hbest T ((hs T).2 ⟨ht, Finset.Subset.trans hu hst⟩)
    exact le_of_eq (Finset.eq_of_subset_of_card_le hst hcard).symm


section Simplex
variable {α : Type}

@[simp] theorem d_gen (l : List α) : d (gen l) = del l := by
  simp [d, gen]

@[simp] theorem prepend_gen (a : α) (l : List α) : prepend a (gen l) = gen (a::l) := by
  simp [prepend, gen]

theorem d_prepend (a : α) (x : Free α) : d (prepend a x) = x - prepend a (d x) := by
  suffices d.comp (prepend a) = LinearMap.id - (prepend a).comp d from
    DFunLike.congr_fun this x
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  change d (prepend a (gen l)) = gen l - prepend a (d (gen l))
  simp [del]

@[simp] theorem dd (x : Free α) : d (d x) = 0 := by
  suffices (d (α := α)).comp d = 0 from DFunLike.congr_fun this x
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  change d (d (gen l)) = 0
  rw [d_gen]
  induction l with
  | nil => simp [del]
  | cons a l ih => simp [del, d_prepend, ih]

variable [LinearOrder α] {P Q : α → Prop} {k : ℕ}

theorem gen_mem {l : List α} (hl : l.length = k) (hs : l.Pairwise (· < ·))
    (hp : ∀ a ∈ l, P a) : gen l ∈ simplex P k :=
  Submodule.subset_span ⟨l, hl, hs, hp, rfl⟩

theorem widen (h : ∀ a, P a → Q a) : simplex P k ≤ simplex Q k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, hl, hs, hp, rfl⟩
  exact gen_mem hl hs (fun a ha => h a (hp a ha))

theorem prep_mem {a : α} (ha : P a) {x : Free α}
    (hx : x ∈ simplex (fun b => P b ∧ a < b) k) :
    prepend a x ∈ simplex P (k+1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hs, hp, rfl⟩ := hy
    rw [prepend_gen]
    exact gen_mem (by simp [hl]) (List.pairwise_cons.mpr ⟨fun b hb => (hp b hb).2, hs⟩)
      (List.forall_mem_cons.mpr ⟨ha, fun b hb => (hp b hb).1⟩)
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem del_mem {l : List α} (hs : l.Pairwise (· < ·)) (hp : ∀ a ∈ l, P a) :
    del l ∈ simplex P (l.length - 1) := by
  induction l generalizing P with
  | nil => simp [del]
  | cons a l ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hpa, hp⟩ := List.forall_mem_cons.mp hp
    rw [del, List.length_cons, Nat.add_sub_cancel]
    apply Submodule.sub_mem _ (gen_mem rfl hs hp)
    have H := prep_mem hpa (ih (P := fun b => P b ∧ a < b) hs
      (fun b hb => ⟨hp b hb, ha b hb⟩))
    cases l with
    | nil => simp [del]
    | cons b l => exact H

theorem d_mem {x : Free α} (hx : x ∈ simplex P (k+1)) : d x ∈ simplex P k := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, hs, hp, rfl⟩ := hy
    rw [d_gen]
    simpa [hl] using del_mem hs hp
  | zero => simp
  | add _ _ _ _ h g => rw [map_add]; exact Submodule.add_mem _ h g
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem one_mem {a : α} (ha : P a) : gen [a] ∈ simplex P 1 :=
  gen_mem rfl (by simp) (by simpa using ha)

theorem aug {x : Free α} (hx : x ∈ simplex P 1) : d x = weight x • gen [] := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, _, _, rfl⟩ := hy
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    simp [weight, del, show (gen ([] : List α)) [] = 1 by simp [gen]]
  | zero => simp [weight]
  | add x y _ _ h g =>
    rw [map_add, h, g, ← add_smul]
    simp [weight]
  | smul c x _ h =>
    rw [map_smul, h, smul_smul]
    simp [weight]

end Simplex


section Contraction
variable {α : Type} [LinearOrder α]

/-- Cone on the least vertex, zero on simplices already starting there. -/
def coneAt (a : α) : Free α →ₗ[ℤ] Free α :=
  Finsupp.linearCombination ℤ fun l =>
    if l.head? = some a then 0 else gen (a :: l)

theorem coneAt_gen (a : α) (l : List α) :
    coneAt a (gen l) = if l.head? = some a then 0 else gen (a :: l) := by
  simp [coneAt, gen]

theorem coneAt_prepend (a b : α) (x : Free α) :
    coneAt a (prepend b x) = if b = a then 0 else prepend a (prepend b x) := by
  have e : (coneAt a).comp (prepend b) =
      if b = a then 0 else (prepend a).comp (prepend b) := by
    apply Finsupp.lhom_ext
    intro l c
    by_cases h : b = a <;> simp [h, prepend, coneAt, gen]
  by_cases h : b = a <;> simpa [h] using LinearMap.congr_fun e x

theorem coneAt_del (a : α) (l : List α) (h : ∀ b ∈ l, a < b) :
    coneAt a (del l) = prepend a (del l) := by
  cases l with
  | nil => simp [del]
  | cons b l =>
    have hb : b ≠ a := (h b (by simp)).ne'
    have ht : l.head? ≠ some a := by
      cases l with
      | nil => simp
      | cons c l =>
        have hc : c ≠ a := (h c (by simp)).ne'
        simp [hc]
    rw [del, map_sub, map_sub, coneAt_gen, if_neg ht, prepend_gen,
      coneAt_prepend, if_neg hb]

theorem fill [Fintype α] {P : α → Prop} (hp : ∃ a, P a) {k : ℕ} {x : Free α}
    (hx : x ∈ simplex P k) (hz : d x = 0) :
    ∃ y ∈ simplex P (k+1), d y = x := by
  classical
  let s := Finset.univ.filter P
  have hs : s.Nonempty := by
    obtain ⟨b,hb⟩ := hp
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
  let a := s.min' hs
  have ha : P a := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hmin : ∀ b, P b → a ≤ b :=
    fun b hb => Finset.min'_le s b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
  have H : coneAt a x ∈ simplex P (k+1) ∧ d (coneAt a x) + coneAt a (d x) = x := by
    unfold simplex at hx
    clear hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l,hl,hsort,hP,rfl⟩ := hx
      by_cases he : l.head? = some a
      · cases l with
        | nil => simp at he
        | cons b l =>
          have hba : b = a := by simpa using he
          subst b
          have ht := (List.pairwise_cons.mp hsort).1
          have he' : l.head? ≠ some a := by
            cases l with
            | nil => simp
            | cons c l =>
              have hc : c ≠ a := (ht c (by simp)).ne'
              simp [hc]
          rw [coneAt_gen, if_pos he]
          refine ⟨Submodule.zero_mem _, ?_⟩
          rw [map_zero, zero_add, d_gen, del, map_sub, coneAt_gen, if_neg he',
            coneAt_prepend, if_pos rfl, sub_zero]
      · have ht : ∀ b ∈ l, a < b := by
          cases l with
          | nil => simp
          | cons b l =>
            have hb : b ≠ a := by simpa using he
            have hab := lt_of_le_of_ne (hmin b (hP b (by simp))) (Ne.symm hb)
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hsort).1 c hc)
        rw [coneAt_gen, if_neg he]
        constructor
        · refine gen_mem (by simp [hl]) (List.pairwise_cons.mpr ⟨ht, hsort⟩) ?_
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ha
          · exact hP b hb
        · rw [d_gen, d_gen, del, coneAt_del a l ht, sub_add_cancel]
    | zero => simp
    | add u v _ _ hu hv =>
      rw [map_add, map_add d, map_add d, map_add (coneAt a)]
      exact ⟨Submodule.add_mem _ hu.1 hv.1, by rw [add_add_add_comm, hu.2, hv.2]⟩
    | smul c u _ hu =>
      simp only [map_smul]
      exact ⟨Submodule.smul_mem _ c hu.1, by rw [← smul_add, hu.2]⟩
  exact ⟨coneAt a x, H.1, by simpa [hz] using H.2⟩

end Contraction
section Blocks
variable {r : ℕ} {F : Finset (Finset (Idx r))}

abbrev full {α : Type} [LinearOrder α] (k : ℕ) := simplex (fun _ : α => True) k

theorem mem_zero (x : Ambient F) : x ∈ chains F 0 ↔
    x.1 ∈ full 1 ∧ x.2.1 ∈ full 1 ∧ x.2.2 = 0 := by
  simp [chains, full, funext_iff]

theorem mem_pos (k : ℕ) (x : Ambient F) : x ∈ chains F (k+1) ↔
    x.1 ∈ full (k+2) ∧ x.2.1 ∈ full (k+2) ∧
      ∀ i, x.2.2 i ∈ simplex (incident F i) (k+1) := by
  simp [chains, full, Submodule.mem_pi]

theorem total_mem {k : ℕ} {m : Idx r → Free (Second F)}
    (hm : ∀ i, m i ∈ simplex (incident F i) k) : (∑ i, m i) ∈ full k :=
  Submodule.sum_mem _ (fun i _ => widen (fun _ _ => trivial) (hm i))

def firstTerms (m : Idx r → Free (Second F)) : Free (Idx r) :=
  ∑ i, weight (m i) • gen [i]

theorem first_mem (m : Idx r → Free (Second F)) : firstTerms m ∈ full 1 :=
  Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (one_mem trivial))

theorem d_first (m : Idx r → Free (Second F)) :
    d (firstTerms m) = (∑ i, weight (m i)) • gen [] := by
  simp [firstTerms, map_sum, del, Finset.sum_smul]

theorem d_total {m : Idx r → Free (Second F)}
    (hm : ∀ i, m i ∈ simplex (incident F i) 1) :
    d (∑ i, m i) = (∑ i, weight (m i)) • gen [] := by
  rw [map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun i _ => aug (hm i))

@[simp] theorem weight_gen {α : Type} (a : α) : weight (gen [a]) = 1 := by
  simp [weight, del, show (gen ([] : List α)) [] = 1 by simp [gen]]

@[simp] theorem weight_d {α : Type} (x : Free α) : weight (d x) = 0 := by
  simp [weight]

@[simp] theorem weight_neg {α : Type} (x : Free α) : weight (-x) = -weight x := by
  simp [weight]

@[simp] theorem weight_smul {α : Type} (a : ℤ) (x : Free α) :
    weight (a • x) = a * weight x := by simp [weight]

theorem diff_zero (x : Ambient F) :
    diff F 0 x = (d x.1 + weight x.2.1 • gen [], 0, 0) := rfl

theorem diff_one (x : Ambient F) :
    diff F 1 x = (d x.1 - firstTerms x.2.2, d x.2.1 + ∑ i, x.2.2 i, 0) := rfl

theorem diff_high (k : ℕ) (x : Ambient F) :
    diff F (k+2) x = (d x.1, d x.2.1 + ∑ i, x.2.2 i, fun i => -d (x.2.2 i)) := rfl

theorem is_chain (k : ℕ) : boundaries F k ≤ cycles F k := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ha,hb,hm⟩ := (mem_pos k x).mp hx
  refine ⟨?_, LinearMap.mem_ker.mpr ?_⟩
  · cases k with
    | zero =>
      rw [diff_one]
      apply (mem_zero _).mpr
      exact ⟨Submodule.sub_mem _ (d_mem ha) (first_mem _),
        Submodule.add_mem _ (d_mem hb) (total_mem hm), rfl⟩
    | succ k =>
      rw [diff_high]
      apply (mem_pos k _).mpr
      exact ⟨d_mem ha, Submodule.add_mem _ (d_mem hb) (total_mem hm),
        fun i => Submodule.neg_mem _ (d_mem (hm i))⟩
  · match k with
    | 0 =>
      rw [diff_one, diff_zero]
      simp [map_sub, d_first, weight, d_total hm, gen]
    | 1 =>
      rw [diff_high, diff_one]
      simp [firstTerms, map_sum]
    | k+2 =>
      rw [diff_high, diff_high]
      simp [map_sum, funext_iff]

theorem has_incident (h : Covers F) (i : Idx r) : ∃ b, incident F i b := by
  obtain ⟨S,hS,hi,_⟩ := h.2 i i
  refine ⟨(labels F).symm ⟨S,hS⟩, ?_⟩
  simpa [incident] using hi

theorem has_second (h : Covers F) : ∃ _b : Second F, True := by
  obtain ⟨b,_⟩ := has_incident h 0
  exact ⟨b,trivial⟩

theorem edges (h : Covers F) (f : Idx r → ℤ) :
    ∃ m : Idx r → Free (Second F), (∀ i, m i ∈ simplex (incident F i) 1) ∧
      (∀ i, weight (m i) = f i) := by
  choose b hb using has_incident h
  refine ⟨fun i => f i • gen [b i], fun i => Submodule.smul_mem _ _ (one_mem (hb i)), ?_⟩
  intro i
  simp

theorem fill_pos (h : Covers F) {k : ℕ} (x : Ambient F) (hx : x ∈ chains F (k+1))
    (ha : d x.1 = 0) (hb : d x.2.1 + ∑ i, x.2.2 i = 0)
    (hm : ∀ i, d (x.2.2 i) = 0) : x ∈ boundaries F (k+1) := by
  obtain ⟨ca,cb,cm⟩ := (mem_pos k x).mp hx
  obtain ⟨a,ma,da⟩ := fill ⟨0,trivial⟩ ca ha
  choose m mm dm using fun i => fill (has_incident h i) (cm i) (hm i)
  have htot : d (x.2.1 + ∑ i, m i) = 0 := by
    rw [map_add, map_sum]
    simpa only [dm] using hb
  obtain ⟨b,mb,db⟩ := fill (has_second h)
    (Submodule.add_mem _ cb (total_mem mm)) htot
  refine ⟨(a,b,fun i => -m i), (mem_pos (k+1) _).mpr
    ⟨ma, mb, fun i => Submodule.neg_mem _ (mm i)⟩, ?_⟩
  rw [diff_high]
  simp [da, db, dm]

theorem exact_high (h : Covers F) (k : ℕ) : cycles F (k+2) ≤ boundaries F (k+2) := by
  intro x hx
  have hz := LinearMap.mem_ker.mp hx.2
  rw [diff_high] at hz
  simp [funext_iff] at hz
  exact fill_pos h x hx.1 hz.1 hz.2.1 hz.2.2

theorem exact_zero (h : Covers F) : cycles F 0 ≤ boundaries F 0 := by
  intro x hx
  obtain ⟨ca,cb,cm⟩ := (mem_zero x).mp hx.1
  have hz := LinearMap.mem_ker.mp hx.2
  rw [diff_zero] at hz
  simp only [Prod.mk_eq_zero, and_true, eq_self] at hz
  let f : Idx r → ℤ := fun i => if i = 0 then weight x.2.1 else 0
  obtain ⟨m,mm,wm⟩ := edges h f
  have sm : ∑ i, weight (m i) = weight x.2.1 := by simp [wm, f]
  have ha : d (x.1 + firstTerms m) = 0 := by rw [map_add, d_first, sm]; exact hz
  have hb : d (x.2.1 - ∑ i, m i) = 0 := by rw [map_sub, d_total mm, sm, aug cb, sub_self]
  obtain ⟨a,ma,da⟩ := fill ⟨0,trivial⟩ (Submodule.add_mem _ ca (first_mem m)) ha
  obtain ⟨b,mb,db⟩ := fill (has_second h) (Submodule.sub_mem _ cb (total_mem mm)) hb
  refine ⟨(a,b,m), (mem_pos 0 _).mpr ⟨ma,mb,mm⟩, ?_⟩
  rw [diff_one]
  simp only [da, db, add_sub_cancel_right, sub_add_cancel]
  exact Prod.ext rfl (Prod.ext rfl cm.symm)

/-- Net coefficients of the mixed edges except for index zero. -/
def flux (F : Finset (Finset (Idx r))) : cycles F 1 →ₗ[ℤ] (Fin r → ℤ) where
  toFun x j := weight (x.val.2.2 j.succ)
  map_add' := by intros; ext; simp [weight]
  map_smul' := by intros; ext; simp

theorem flux_onto (h : Covers F) : Function.Surjective (flux F) := by
  intro v
  let f : Idx r → ℤ := Fin.cons (-(∑ j, v j)) v
  have hf : (∑ i, f i) = 0 := by simp [Fin.sum_univ_succ, f]
  obtain ⟨m,mm,wm⟩ := edges h f
  have ha : d (firstTerms m) = 0 := by rw [d_first]; simp only [wm,hf,zero_smul]
  have hb : d (∑ i, m i) = 0 := by rw [d_total mm]; simp only [wm,hf,zero_smul]
  obtain ⟨a,ma,da⟩ := fill ⟨0,trivial⟩ (first_mem m) ha
  obtain ⟨b,mb,db⟩ := fill (has_second h) (total_mem mm) hb
  have hx : (a,-b,m) ∈ cycles F 1 := by
    refine ⟨(mem_pos 0 _).mpr ⟨ma,Submodule.neg_mem _ mb,mm⟩, LinearMap.mem_ker.mpr ?_⟩
    rw [diff_one]
    simp [da, db]
  refine ⟨⟨(a,-b,m),hx⟩, ?_⟩
  funext j
  change weight (m j.succ) = v j
  simp [wm,f]

theorem flux_kernel (h : Covers F) :
    (boundaries F 1).comap (cycles F 1).subtype = LinearMap.ker (flux F) := by
  ext x
  change x.val ∈ boundaries F 1 ↔ flux F x = 0
  constructor
  · rintro ⟨y,_,hy⟩
    funext j
    change weight (x.val.2.2 j.succ) = 0
    rw [← hy, diff_high 0]
    simp
  intro hf
  have hz := LinearMap.mem_ker.mp x.property.2
  rw [diff_one] at hz
  simp only [Prod.mk_eq_zero, eq_self, and_true, sub_eq_zero] at hz
  have cm := ((mem_pos 0 x.val).mp x.property.1).2.2
  have hs : (∑ i, weight (x.val.2.2 i)) = 0 := by
    have e := congrArg d hz.1
    rw [dd, d_first] at e
    have e' := DFunLike.congr_fun e.symm []
    simpa [gen] using e'
  have hsucc : ∀ j : Fin r, weight (x.val.2.2 j.succ) = 0 := fun j => congrFun hf j
  rw [Fin.sum_univ_succ] at hs
  simp only [hsucc, sum_const_zero, add_zero] at hs
  have hw : ∀ i, weight (x.val.2.2 i) = 0 := Fin.cases hs hsucc
  refine fill_pos h x.val x.property.1 ?_ hz.2 ?_
  · rw [hz.1]
    simp [firstTerms, hw]
  · intro i
    rw [aug (cm i), hw, zero_smul]

theorem vanish {k : ℕ} (he : cycles F k ≤ boundaries F k) :
    Nonempty (ReducedHomology F k ≃ₗ[ℤ] (Fin 0 → ℤ)) := by
  let f : cycles F k →ₗ[ℤ] (Fin 0 → ℤ) := 0
  have hf : Function.Surjective f := fun v => ⟨0, Subsingleton.elim _ _⟩
  have e : (boundaries F k).comap (cycles F k).subtype = LinearMap.ker f := by
    ext x
    exact iff_of_true (he x.property) (LinearMap.mem_ker.mpr rfl)
  exact ⟨(Submodule.quotEquivOfEq _ _ e).trans (f.quotKerEquivOfSurjective hf)⟩

theorem formula_of_covers (h : Covers F) : Formula F := by
  intro k
  refine ⟨is_chain k, ?_⟩
  match k with
  | 0 => exact vanish (exact_zero h)
  | 1 =>
    exact ⟨(Submodule.quotEquivOfEq _ _ (flux_kernel h)).trans
      ((flux F).quotKerEquivOfSurjective (flux_onto h))⟩
  | k+2 => exact vanish (exact_high h k)

end Blocks
end
end OMA.S_mo_425205_c2

open OMA.S_mo_425205_c2

theorem OMA.solution : type_of% @OMA.S_mo_425205_c2.main := by
  intro r hr
  have hc := covers_maximal r hr
  exact ⟨⟨hc, formula_of_covers hc⟩, fun _ h => formula_of_covers h⟩
