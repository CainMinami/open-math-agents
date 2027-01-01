import OMAStatements.S_mo_177426_c2

namespace OMA.S_mo_177426_c2
open Function
variable {p n : ℕ} [Fact p.Prime]

lemma red_pow (x : ZMod p) (k : ℕ) : x ^ (red p k).val = x ^ k := by
  cases k with
  | zero => simp [red]
  | succ k =>
    change x ^ (k % (p-1) + 1) = x ^ (k+1)
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, pow_succ, ← pow_eq_pow_mod k (ZMod.pow_card_sub_one_eq_one h)]

lemma ev_term (x : Point p) (i j : ℕ) :
    ev (term p i j) x = x.1 ^ i * x.2 ^ j := by
  simp [ev, term, ite_mul, red_pow]

lemma ev_sum {ι : Type} [Fintype ι] (a : ι → Table p p) (x : Point p) :
    ev (∑ i, a i) x = ∑ i, ev (a i) x := by
  simp only [ev, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma ev_scale (k : ZMod p) (a : Table p p) (x : Point p) :
    ev (k • a) x = k * ev a x := by
  simp [ev, Finset.mul_sum, mul_assoc]

lemma ev_reduce (a : Table p n) (x : Point p) : ev (reduceTable a) x = ev a x := by
  unfold reduceTable
  simp only [ev_sum, ev_scale, ev_term]
  rfl

lemma ev_conv (a b : Table p p) (x : Point p) :
    ev (conv a b) x = ev a x * ev b x := by
  unfold conv
  simp only [ev_sum, ev_scale, ev_term, pow_add]
  unfold ev
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma ev_powers (a : Table p p) (x : Point p) (k : ℕ) :
    ev (powers a k) x = ev a x ^ k := by
  induction k with
  | zero => simp [powers, ev_term]
  | succ k ih => rw [powers, ev_conv, ih, pow_succ]

lemma ev_subst (a b : Table p n) (c : Table p p) (x : Point p) :
    ev (substCoeffs a b c) x = ev c (ev a x, ev b x) := by
  unfold substCoeffs
  simp only [ev_sum, ev_scale, ev_conv, ev_powers, ev_reduce]
  rfl

lemma ev_zero (x : Point p) : ev (0 : Table p p) x = 0 := by simp [ev]

lemma unique_table (c : Table p p) (h : ∀ x, ev c x = 0) : c = 0 := by
  let e := ZMod.finEquiv p
  have rows (y : ZMod p) :
      (fun i : Fin p => ∑ j : Fin p, c (i,j) * y ^ j.val) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero e.injective
    intro k
    rw [← h (e k,y)]
    simp only [ev, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  funext ⟨i,j⟩
  have row : (fun l : Fin p => c (i,l)) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero e.injective
    intro k
    exact congrFun (rows (e k)) i
  exact congrFun row j

lemma ev_bij : Bijective (ev : Table p p → Point p → ZMod p) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro a b h
    apply sub_eq_zero.mp
    apply unique_table
    intro x
    have hx := sub_eq_zero.mpr (congrFun h x)
    simpa only [ev, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using hx
  · simp [Table, Index, Point, ZMod.card]

lemma regular_iff (a b : Table p n) :
    Bijective (fun x : Point p => (ev a x, ev b x)) ↔
      ∀ c, substCoeffs a b c = 0 → c = 0 := by
  classical
  let F := fun x : Point p => (ev a x, ev b x)
  constructor
  · intro hf c hc
    apply unique_table
    intro y
    obtain ⟨x,rfl⟩ := hf.2 y
    rw [← ev_subst, hc, ev_zero]
  · intro h
    change Bijective F
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, rfl⟩
    intro y
    by_contra hy
    obtain ⟨c,hc⟩ := (ev_bij (p := p)).2 (fun z => if z = y then 1 else 0)
    have hz : substCoeffs a b c = 0 := by
      apply unique_table
      intro x
      rw [ev_subst, hc]
      exact if_neg (show F x ≠ y from fun he => hy ⟨x,he⟩)
    have hone := congrFun hc y
    rw [h c hz, ev_zero] at hone
    simp at hone

lemma full_orbit (F : Point p → Point p) (hf : Bijective F) (o : Point p) :
    minimalPeriod F o = p^2 ↔ ∀ y, ∃ n : ℕ, F^[n] o = y := by
  let m := minimalPeriod F o
  let g : Fin m → Point p := fun i => F^[i.val] o
  have hi : Injective g := by
    intro i j h
    exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (f := F) (x := o) i.isLt j.isLt).mp h)
  have hcard : Fintype.card (Point p) = p^2 := by simp [Point, ZMod.card, pow_two]
  have hm : 0 < m := minimalPeriod_pos_of_mem_periodicPts (hf.1.mem_periodicPts o)
  constructor
  · intro h y
    have hb : Bijective g := by
      rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcard]
      exact ⟨hi,h⟩
    obtain ⟨i,hi'⟩ := hb.2 y
    exact ⟨i.val,hi'⟩
  · intro h
    have hs : Surjective g := by
      intro y
      obtain ⟨n,rfl⟩ := h y
      exact ⟨⟨n % m, Nat.mod_lt _ hm⟩, iterate_mod_minimalPeriod_eq⟩
    have hc := Fintype.card_of_bijective (show Bijective g from ⟨hi,hs⟩)
    rw [Fintype.card_fin, hcard] at hc
    exact hc

lemma invariant_iff (F : Point p → Point p) (hf : Bijective F) (o : Point p) :
    minimalPeriod F o = p^2 ↔
      ∀ u : Point p → ZMod p, (∀ x, u (F x) = u x) → ∃ k, ∀ x, u x = k := by
  classical
  rw [full_orbit F hf o]
  constructor
  · intro h u hu
    refine ⟨u o, fun x => ?_⟩
    obtain ⟨n,rfl⟩ := h x
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', hu, ih]
  · intro h
    let R := fun y => ∃ n : ℕ, F^[n] o = y
    have ro : R o := ⟨0,rfl⟩
    have step (x) : R (F x) ↔ R x := by
      constructor
      · rintro ⟨n,hn⟩
        cases n with
        | zero =>
          obtain ⟨k,hk,he⟩ := mem_periodicPts.mp (hf.1.mem_periodicPts o)
          cases k with
          | zero => omega
          | succ k =>
            change F^[k.succ] o = o at he
            rw [iterate_succ_apply'] at he
            exact ⟨k,hf.1 (he.trans hn)⟩
        | succ n =>
          rw [iterate_succ_apply'] at hn
          exact ⟨n,hf.1 hn⟩
      · rintro ⟨n,rfl⟩
        exact ⟨n+1,iterate_succ_apply' F n o⟩
    obtain ⟨k,hk⟩ := h (fun x => if R x then 1 else 0) (by intro x; simp [step])
    intro y
    change R y
    by_contra hy
    have he := (hk o).trans (hk y).symm
    simp [ro, hy] at he

end OMA.S_mo_177426_c2

open OMA.S_mo_177426_c2

theorem OMA.solution : type_of% @OMA.S_mo_177426_c2.main := by
  intro p d hp a b
  let F := fun x : Point p => (ev a x, ev b x)
  refine ⟨regular_iff a b, ?_⟩
  constructor
  · rintro ⟨hf,hm⟩
    refine ⟨(regular_iff a b).mp hf, ?_⟩
    intro c hc
    have hu : ∀ x, ev c (F x) = ev c x := by
      intro x
      unfold F
      rw [← ev_subst, hc]
    obtain ⟨k,hk⟩ := (invariant_iff F hf (0,0)).mp hm (ev c) hu
    refine ⟨k, ev_bij.1 ?_⟩
    funext x
    simp [ev_scale, ev_term, hk]
  · rintro ⟨hr,hi⟩
    have hf := (regular_iff a b).mpr hr
    refine ⟨hf, (invariant_iff F hf (0,0)).mpr ?_⟩
    intro u hu
    obtain ⟨c,rfl⟩ := (ev_bij (p := p)).2 u
    have hc : substCoeffs a b c = c := by
      apply ev_bij.1
      funext x
      rw [ev_subst]
      exact hu x
    obtain ⟨k,rfl⟩ := hi c hc
    exact ⟨k, by intro x; simp [ev_scale, ev_term]⟩
