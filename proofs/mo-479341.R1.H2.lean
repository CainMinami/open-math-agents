import OMAReductions.R_mo_479341_R1

-- Credit: @Cameron-Lyons

-- Credit: @longvvy

open Fin renaming ext → finExt
open Finset renaming induction_on → fsInd
open Subtype renaming ext → subExt
open OMA.S_mo_479341 Equiv Finset
open scoped Nat Classical
open Fintype hiding prod_congr sum_congr sum_eq_single complete
open Matrix hiding single_apply
open Perm
open Finsupp hiding sum_mul mul_sum sum_comm sum_eq_single

noncomputable section

open Fintype renaming card_congr → cardE, card → fcard, sum_equiv → sumE, equivFinOfCardEq → enumFin, card_sigma → cardS, card_fin → finCard
open Finsupp renaming equivFunOnFinite → asFun, single → basis₁
open Perm renaming ext → pExt, parts_partition → partsE, sum_cycleType → cycleSum
open Matrix renaming ext → mExt, of_apply → ofApp
namespace Meander

abbrev Match := Matching

variable {n : ℕ}

-- The vertices strictly inside a chord form a smaller fixed-point-free involution.
lemma inside (u : Match n) {a x : Fin (2*n)} (h : a < x) (k : x < u.1 a) :
    a < u.1 x ∧ u.1 x < u.1 a := by
  have ha := (u.2.1 a).1
  have hx := (u.2.1 x).1
  constructor
  · by_contra! hh
    rcases hh.eq_or_lt with e|e
    · rw [e] at hx
      exact (ne_of_lt k) hx.symm
    exact u.2.2 _ _ _ _ e h k ⟨hx, rfl⟩
  · by_contra! hh
    rcases hh.eq_or_lt with e|e
    · exact h.ne (u.1.injective e)
    exact u.2.2 _ _ _ _ h k e ⟨rfl, rfl⟩

lemma parity_lt (u : Match n) {a : Fin (2*n)} (h : a < u.1 a) :
    a.1 % 2 ≠ (u.1 a).val % 2 := by
  let S := Ioo a (u.1 a)
  let f : S → S := fun x => ⟨u.1 x, mem_Ioo.mpr
    (inside u (mem_Ioo.mp x.2).1 (mem_Ioo.mp x.2).2)⟩
  have hf : Function.Involutive f := fun x => subExt (u.2.1 x).1
  let w : Perm S := ⟨f, f, hf, hf⟩
  have hw : w ^ 2 = 1 := by
    rw [sq]
    exact pExt hf
  have hs : w.support = univ := by
    ext x
    simp only [mem_support, mem_univ, iff_true]
    exact fun e => (u.2.1 x).2 (congrArg Subtype.val e)
  have he := two_dvd_card_support hw
  rw [hs, card_univ, card_coe, Fin.card_Ioo] at he
  omega

lemma parity (u : Match n) (a : Fin (2*n)) :
    a.1 % 2 ≠ (u.1 a).val % 2 := by
  rcases lt_or_gt_of_ne (u.2.1 a).2 with h|h
  · have e := (u.2.1 a).1
    have t := parity_lt u (a := u.1 a) (by rwa [e])
    rw [e] at t
    exact Ne.symm t
  exact parity_lt u h

def ev (k : Fin n) : Fin (2*n) := ⟨2*k.1, by omega⟩
def od (k : Fin n) : Fin (2*n) := ⟨2*k.1+1, by omega⟩
def half (x : Fin (2*n)) : Fin n := ⟨x.1 / 2, by omega⟩

lemma onEven (u : Match n) (k : Fin n) :
    od (half (u.1 (ev k))) = u.1 (ev k) := by
  have h := parity u (ev k)
  change 2 * k.1 % 2 ≠ _ at h
  apply finExt
  change 2 * ((u.1 (ev k)).val / 2) + 1 = _
  omega

lemma onOdd (u : Match n) (k : Fin n) :
    ev (half (u.1 (od k))) = u.1 (od k) := by
  have h := parity u (od k)
  change (2 * k.1 + 1) % 2 ≠ _ at h
  apply finExt
  change 2 * ((u.1 (od k)).val / 2) = _
  omega

def pm (u : Match n) : Perm (Fin n) where
  toFun k := half (u.1 (ev k))
  invFun k := half (u.1 (od k))
  left_inv k := by
    dsimp only
    rw [onEven, (u.2.1 _).1]
    apply finExt
    change 2 * k.1 / 2 = _
    omega
  right_inv k := by
    dsimp only
    rw [onOdd, (u.2.1 _).1]
    apply finExt
    change (2 * k.1 + 1) / 2 = _
    omega

abbrev Sn (n : ℕ) := Perm (Fin n)

lemma cyc_count (w : Sn n) (k : ℕ) : cycles w k = w.partition.parts.count k := by
  rw [partsE, Multiset.count_add, Multiset.count_replicate]
  by_cases hk : k = 1
  · subst k
    have hz : w.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr fun h =>
      (by have := two_le_of_mem_cycleType h; omega)
    have he : univ.filter (fun x => w x = x) = w.supportᶜ := by
      ext x
      simp
    simp [cycles, hz, he, card_compl]
  simp [cycles, hk, Ne.symm hk]

def power (w : Sn n) : OMA.S_mo_479341.Sym :=
  (w.partition.parts.map MvPolynomial.X).prod

lemma power_eq (w : Sn n) :
    power w = ∏ k ∈ Icc 1 n, MvPolynomial.X k ^ cycles w k := by
  simp only [power, cyc_count, Finset.prod_multiset_map_count]
  apply Finset.prod_subset
  · intro i hi
    have h := Multiset.mem_toFinset.mp hi
    have he := w.partition.parts_sum
    have hl := Multiset.le_sum_of_mem h
    rw [he, finCard] at hl
    exact mem_Icc.mpr ⟨w.partition.parts_pos h, hl⟩
  · intro i _ hi
    simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)]

section Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

abbrev Blocks (d : I → ℕ) := (i : I) → Sn (d i)
abbrev Places (d : I → ℕ) := Σ i, Fin (d i)

def joinPerm (e : Places d ≃ Fin n) (v : Blocks d) : Sn n :=
  e.permCongr (Equiv.sigmaCongrRight v)

omit [Fintype I] [DecidableEq I] in
lemma join_apply (e : Places d ≃ Fin n) (v : Blocks d) (i : I) (x : Fin (d i)) :
    joinPerm e v (e ⟨i,x⟩) = e ⟨i,v i x⟩ := by
  simp [joinPerm]

def slot (e : Places d ≃ Fin n) (i : I) :
    Fin (d i) ≃ {x : Fin n // (e.symm x).1 = i} where
  toFun x := ⟨e ⟨i,x⟩, by simp⟩
  invFun y := Fin.cast (congrArg d y.2) (e.symm y).2
  left_inv x := by
    apply finExt
    exact congrArg (fun z : Places d => z.2.val) (e.symm_apply_apply ⟨i,x⟩)
  right_inv y := by
    apply subExt
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have cast_heq {a b : ℕ} (p : a = b) (x : Fin a) : Fin.cast p x ≍ x := by
      subst b
      rfl
    exact Sigma.ext y.2.symm (cast_heq (congrArg d y.2) (e.symm y).2)

lemma cycle_join (e : Places d ≃ Fin n) (v : Blocks d) :
    (joinPerm e v).cycleType = ∑ i, (v i).cycleType := by
  suffices h : ∀ s : Finset I, ∃ w : Sn n, w.cycleType = ∑ i ∈ s, (v i).cycleType ∧
      ∀ (i : I) (x : Fin (d i)), w (e ⟨i,x⟩) =
        if i ∈ s then e ⟨i,v i x⟩ else e ⟨i,x⟩ by
    obtain ⟨w,hw,hx⟩ := h univ
    have he : joinPerm e v = w := by
      apply pExt
      intro y
      obtain ⟨⟨i,x⟩, rfl⟩ := e.surjective y
      simp [join_apply, hx]
    rw [he, hw]
  intro s
  induction s using fsInd with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨w,hw,hx⟩ := ih
    let u := (v i).extendDomain (slot e i)
    have hu (x : Fin (d i)) : u (e ⟨i,x⟩) = e ⟨i,v i x⟩ :=
      extendDomain_apply_image _ _ x
    have hv (j : I) (h : j ≠ i) (x : Fin (d j)) : u (e ⟨j,x⟩) = e ⟨j,x⟩ :=
      extendDomain_apply_not_subtype _ _ (by simp [h])
    have hd : u.Disjoint w := by
      intro y
      obtain ⟨⟨j,x⟩, rfl⟩ := e.surjective y
      by_cases h : j = i
      · subst j
        exact Or.inr (by simp [hx, hi])
      exact Or.inl (hv j h x)
    refine ⟨u*w, ?_, ?_⟩
    · rw [hd.cycleType_mul, hw, sum_insert hi, show u.cycleType = (v i).cycleType from
        cycleType_extendDomain (slot e i)]
    intro j x
    by_cases h : j = i
    · subst j
      simp [Perm.mul_apply, hx, hi, hu]
    · by_cases hj : j ∈ s <;> simp [Perm.mul_apply, hx, h, hj, hv j h]

lemma parts_join (e : Places d ≃ Fin n) (v : Blocks d) :
    (joinPerm e v).partition.parts = ∑ i, (v i).partition.parts := by
  have hc : fcard (Fin n) = ∑ i, fcard (Fin (d i)) :=
    (cardE e).symm.trans (cardS)
  simp only [partsE, ← cycleSum, cycle_join, sum_add_distrib]
  congr 1
  have hsum : (∑ i, (v i).cycleType).sum = ∑ i, (v i).cycleType.sum := by
    exact map_sum (Multiset.sumAddMonoidHom : Multiset ℕ →+ ℕ) _ _
  rw [hsum, hc, ← Finset.sum_tsub_distrib _ (fun i _ => sum_cycleType_le (v i))]
  generalize (univ : Finset I) = s
  induction s using fsInd with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, Multiset.replicate_add, ih]

end Blocks

-- Label the odd places by their partners under u. The two blocks of uv then act
-- by mutually inverse permutations, including the length-one cycles.
def pairSlots (u : Match n) : Places (fun _ : Bool => n) ≃ Fin (2*n) := by
  let f : Places (fun _ : Bool => n) → Fin (2*n) :=
    fun z => if z.1 then u.1 (ev z.2) else ev z.2
  have hev : Function.Injective (@ev n) := by
    intro a b h
    have t : 2*a.1 = 2*b.1 := congrArg Fin.val h
    omega
  have hne (x y : Fin n) : u.1 (ev x) ≠ ev y := by
    intro h
    have h' := parity u (ev x)
    rw [h] at h'
    change 2 * x.1 % 2 ≠ 2 * y.1 % 2 at h'
    omega
  refine Equiv.ofBijective f ((bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;> simp [f, hev.eq_iff, hne, fun x y => Ne.symm (hne x y)]
  · simp [Places, cardS, two_mul]

lemma entry_power (u v : Match n) :
    meander n u v = power ((pm u)⁻¹ * pm v) := by
  let w := (pm u)⁻¹ * pm v
  let b : Blocks (fun _ : Bool => n) := fun t => if t then w⁻¹ else w
  have h (x : Fin n) : v.1 (ev x) = od (pm v x) := (onEven v x).symm
  have k (x : Fin n) : u.1 (od x) = ev ((pm u)⁻¹ x) := (onOdd u x).symm
  have he : u.1 * v.1 = joinPerm (pairSlots u) b := by
    apply pExt
    intro y
    obtain ⟨⟨t,x⟩,rfl⟩ := (pairSlots u).surjective y
    rw [join_apply, Perm.mul_apply]
    cases t
    · change u.1 (v.1 (ev x)) = ev (w x)
      rw [h, k]
      rfl
    · change u.1 (v.1 (u.1 (ev x))) = u.1 (ev (w⁻¹ x))
      rw [show u.1 (ev x) = od (pm u x) from (onEven u x).symm,
        show v.1 (od (pm u x)) = ev ((pm v)⁻¹ (pm u x)) from (onOdd v _).symm]
      simp [w]
  have hinv : (w⁻¹).partition.parts = w.partition.parts := by
    rw [partsE, partsE, ← cycleSum,
      ← cycleSum, cycleType_inv]
  rw [power_eq]
  apply prod_congr rfl
  intro i _
  change MvPolynomial.X i ^ (cycles (u.1 * v.1) i / 2) = MvPolynomial.X i ^ cycles w i
  rw [cyc_count, cyc_count, he, parts_join, sum_bool]
  simp [b, hinv, Multiset.count_add, ← two_mul]

section Colors

variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}

def hist (f : Fin n → I) (i : I) := fcard {x // f x = i}

omit [Fintype I] in
lemma hist_comp (f : Fin n → I) (w : Sn n) : hist (f ∘ w) = hist f := by
  funext i
  exact cardE (Equiv.subtypeEquiv w (fun _ => Iff.rfl))

abbrev Color (n : ℕ) (d : I → ℕ) := {f : Fin n → I // hist f = d}

def layout (c : Color n d) : Places d ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun i =>
    (enumFin (show fcard {x // c.1 x = i} = d i from
      congrFun c.2 i)).symm)).trans (sigmaFiberEquiv c.1)

omit [Fintype I] in
lemma layout_eq (c : Color n d) (i : I) (x : Fin (d i)) :
    c.1 (layout c ⟨i,x⟩) = i :=
  ((enumFin (show fcard {x // c.1 x = i} = d i from
    congrFun c.2 i)).symm x).2

lemma color_exists (h : ∑ i, d i = n) : Nonempty (Color n d) := by
  let e : Places d ≃ Fin n := enumFin (by simp [Places, cardS,h])
  refine ⟨fun x => (e.symm x).1, funext fun i => ?_⟩
  exact (cardE (slot e i)).symm.trans (finCard _)

def runs (c a : Color n d) (w : Sn n) := ∀ x, a.1 (w x) = c.1 x

instance (c a : Color n d) (w : Sn n) : Decidable (runs c a w) :=
  inferInstanceAs (Decidable (∀ x, a.1 (w x) = c.1 x))

def link (c a : Color n d) (v : Blocks d) : Sn n :=
  (layout c).symm.trans ((Equiv.sigmaCongrRight v).trans (layout a))

omit [Fintype I] in
lemma link_eq (c a : Color n d) (v : Blocks d) (i : I) (x : Fin (d i)) :
    link c a v (layout c ⟨i,x⟩) = layout a ⟨i, v i x⟩ := by
  simp [link]

omit [Fintype I] in
lemma link_runs (c a : Color n d) (v : Blocks d) : runs c a (link c a v) := by
  intro y
  obtain ⟨⟨i,x⟩,rfl⟩ := (layout c).surjective y
  rw [link_eq, layout_eq, layout_eq]

def inFiber (c : Color n d) (i : I) : Fin (d i) ≃ {x // c.1 x = i} :=
  (enumFin (show fcard {x // c.1 x = i} = d i from
      congrFun c.2 i)).symm

def assignments (c a : Color n d) : Blocks d ≃ {w // runs c a w} := by
  refine Equiv.ofBijective (fun v => ⟨link c a v, link_runs c a v⟩) ⟨?_, ?_⟩
  · intro v t he
    have h : link c a v = link c a t := congrArg Subtype.val he
    funext i
    apply pExt
    intro x
    have h1 := DFunLike.congr_fun h (layout c ⟨i,x⟩)
    rw [link_eq, link_eq] at h1
    exact eq_of_heq (Sigma.mk.inj ((layout a).injective h1)).2
  · rintro ⟨w,hw⟩
    let q (i : I) : {x // c.1 x = i} ≃ {x // a.1 x = i} :=
      Equiv.subtypeEquiv w (fun x => by rw [hw x])
    let v : Blocks d := fun i => (inFiber c i).trans ((q i).trans (inFiber a i).symm)
    refine ⟨v, subExt ?_⟩
    change link c a v = w
    apply pExt
    intro y
    obtain ⟨⟨i,x⟩,rfl⟩ := (layout c).surjective y
    rw [link_eq]
    exact congrArg Subtype.val ((inFiber a i).apply_symm_apply (q i (inFiber c i x)))

lemma restrict_sum {A R : Type} [Fintype A] [AddCommMonoid R] (p : A → Prop)
    [DecidablePred p] (f : A → R) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x := by
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

lemma color_card (c : Color n d) :
    fcard (Color n d) * fcard (Blocks d) = fcard (Sn n) := by
  calc
    _ = ∑ a : Color n d, ∑ w : Sn n, if runs c a w then 1 else 0 := by
      simp_rw [restrict_sum (runs c _) (fun _ => (1 : ℕ))]
      have h (a : Color n d) := (cardE (assignments c a)).symm
      simp [h]
    _ = _ := by
      rw [sum_comm]
      have h (w : Sn n) : ∃ a : Color n d, ∀ b, runs c b w ↔ b = a := by
        refine ⟨⟨(fun x => c.1 (w⁻¹ x)), (hist_comp _ _).trans c.2⟩, fun b => ⟨?_, ?_⟩⟩
        · intro hb
          apply subExt
          funext x
          simpa using hb (w⁻¹ x)
        · rintro rfl x
          simp
      have hs (w : Sn n) : (∑ a : Color n d, if runs c a w then 1 else 0) = 1 := by
        obtain ⟨a,ha⟩ := h w
        simp [ha]
      simp [hs]

def fixed (d : I → ℕ) (w : Sn n) : ℚ :=
  ∑ c : Color n d, if runs c c w then 1 else 0

end Colors

open MvPolynomial

abbrev Poly (J : Type) := MvPolynomial J ℚ

variable {I J : Type} [Fintype I] [DecidableEq I]

def avg (f : Sn n → Poly J) := C ((n)! : ℚ)⁻¹ * ∑ w, f w

def mult (F : ∀ {n : ℕ}, Sn n → Poly J) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {d : I → ℕ}
    (e : Places d ≃ Fin n) (v : Blocks d), F (joinPerm e v) = ∏ i, F (v i)

lemma power_mult : mult (@power) := by
  intro I _ _ n d e v
  unfold power
  rw [parts_join]
  generalize (univ : Finset I) = s
  induction s using fsInd with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]

-- Averaging a multiplicative weight against a fixed-content permutation character
-- factors into independent averages on the color classes.
lemma factor_avg {F : ∀ {m : ℕ}, Sn m → Poly J} (hf : mult (@F))
    {d : I → ℕ} (hd : ∑ i, d i = n) :
    avg (fun w : Sn n => C (fixed d w) * F w) = ∏ i, avg (fun w : Sn (d i) => F w) := by
  obtain ⟨a⟩ := color_exists hd
  have hsum (c : Color n d) :
      (∑ w : Sn n, if runs c c w then F w else 0) =
        ∑ v : Blocks d, ∏ i, F (v i) := by
    rw [restrict_sum]
    symm
    apply sumE (assignments c c)
    intro v
    exact (hf (layout c) v).symm
  have hc := color_card a
  simp only [Blocks, Sn, Fintype.card_pi, card_perm, finCard] at hc
  have hq : ((n)! : ℚ)⁻¹ * (fcard (Color n d) : ℚ) =
      ∏ i, ((d i)! : ℚ)⁻¹ := by
    rw [prod_inv_distrib, ← Nat.cast_prod, ← hc, Nat.cast_mul, _root_.mul_inv_rev,
      mul_assoc, inv_mul_cancel₀, mul_one]
    exact_mod_cast (card_pos_iff.mpr (show Nonempty (Color n d) from ⟨a⟩)).ne'
  unfold avg fixed
  simp only [map_sum, apply_ite C, map_one, map_zero, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp_rw [hsum]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, prod_mul_distrib,
    Fintype.prod_sum, ← map_prod, ← hq, map_mul, map_natCast]

lemma hist_sum (f : Fin n → I) : ∑ i, hist f i = n := by
  simpa [hist, cardS] using cardE (sigmaFiberEquiv f)

def expo (d : I → ℕ) := (asFun.symm d : I →₀ ℕ)

def weight (f : Fin n → I) : Poly I := ∏ j, X (f j)

lemma weight_eq (f : Fin n → I) : weight f = monomial (expo (hist f)) 1 := by
  have hw : (∑ j, basis₁ (f j) 1 : I →₀ ℕ) = expo (hist f) := by
    ext i
    simp [finsetSum_apply, single_apply, expo, hist, Fintype.card_subtype]
  rw [← hw]
  unfold weight
  generalize (univ : Finset (Fin n)) = s
  induction s using fsInd with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, add_comm, monomial_add_single, pow_one, mul_comm]

def paint (I : Type) [Fintype I] [DecidableEq I] (w : Sn n) : Poly I :=
  ∑ f : Fin n → I, if ∀ x, f (w x) = f x then weight f else 0

lemma coeff_paint (w : Sn n) (d : I → ℕ) :
    coeff (expo d) (paint I w) = fixed d w := by
  unfold paint fixed runs
  rw [coeff_sum]
  erw [← restrict_sum (fun f : Fin n → I => hist f = d)
    (fun f => if ∀ x, f (w x) = f x then (1 : ℚ) else 0)]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ x, f (w x) = f x <;> simp [h, weight_eq, coeff_monomial, expo]

lemma paint_mult (I : Type) [Fintype I] [DecidableEq I] : mult (fun {_} w => paint I w) := by
  intro K _ _ n d e v
  unfold paint
  rw [Fintype.prod_sum]
  let E : (Fin n → I) ≃ ((i : K) → Fin (d i) → I) :=
    (e.symm.arrowCongr (Equiv.refl I)).trans (Equiv.piCurry (fun _ _ => I))
  apply sumE E
  intro f
  have he (i : K) (x : Fin (d i)) : E f i x = f (e ⟨i,x⟩) := rfl
  have hw : weight f = ∏ i, weight (E f i) := by
    unfold weight
    rw [← prod_comp e (fun x => (X (f x) : Poly I)), Fintype.prod_sigma]
    rfl
  split_ifs with h
  · rw [hw]
    apply prod_congr rfl
    intro i _
    apply (if_pos _).symm
    intro x
    simpa only [he, join_apply] using h (e ⟨i,x⟩)
  · push Not at h
    obtain ⟨x,hx⟩ := h
    obtain ⟨⟨i,y⟩,rfl⟩ := e.surjective x
    symm
    refine prod_eq_zero (mem_univ i) (if_neg fun hi => hx ?_)
    rw [join_apply]
    exact hi y

lemma avg_power (m : ℕ) : avg (fun w : Sn m => power w) = complete m := by
  simp only [avg, complete, power_eq]

def H (I : Type) [Fintype I] [DecidableEq I] (m : ℕ) : Poly I :=
  avg (fun w : Sn m => paint I w)

lemma coeff_H (d : I → ℕ) :
    coeff (expo d) (H I n) = if ∑ i, d i = n then 1 else 0 := by
  simp only [H, avg, coeff_C_mul, coeff_sum, coeff_paint]
  split_ifs with h
  · have ht : mult (J := I) (fun {_} _ => 1) := by
      intro K _ _ m a e v
      simp
    have h1 (m : ℕ) : avg (J := I) (fun _ : Sn m => 1) = 1 := by
      simp [avg, Sn, card_perm]
      rw [← map_natCast C, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have t := factor_avg (F := fun {_} _ => (1 : Poly I)) (@ht) h
    simp only [mul_one, h1, prod_const_one] at t
    unfold avg at t
    rw [← map_sum, ← map_mul] at t
    exact MvPolynomial.C_injective I ℚ (t.trans (map_one C).symm)
  · have he : IsEmpty (Color n d) := ⟨fun c => h (by rw [← c.2, hist_sum])⟩
    simp [fixed]

variable {r : ℕ}

abbrev Vec (r : ℕ) := Fin r → ℕ

def delta (i : Fin r) := r - 1 - i.1

def alt (a : Vec r) : Poly (Fin r) :=
  det (of fun i j : Fin r => (X j : Poly (Fin r)) ^ a i)

def jt {R : Type} [CommRing R] (h : ℕ → R) (a : Vec r) :=
  det (of fun i j : Fin r => if delta i ≤ a j then h (a j - delta i) else 0)

def chi (a : Vec r) (w : Sn n) : ℚ :=
  coeff (expo a) (paint (Fin r) w * alt delta)

def shift (s : Sn r) := fun i => delta (s i)

lemma mono_prod (d : Vec r) :
    (∏ i, (X i : Poly (Fin r)) ^ d i) = monomial (expo d) 1 := by
  have hw : (∑ i, basis₁ i (d i)) = expo d := by
    ext i
    simp [finsetSum_apply, single_apply, expo]
  rw [← hw]
  generalize (univ : Finset (Fin r)) = s
  induction s using fsInd with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, add_comm, monomial_add_single, mul_comm]

lemma alt_expansion (a : Vec r) :
    alt a = ∑ s : Sn r, C ((s.sign : ℤ) : ℚ) * monomial (expo (a ∘ s)) 1 := by
  unfold alt
  rw [det_apply']
  simp only [ofApp, map_intCast, ← mono_prod, Function.comp_def]

open scoped Classical in
lemma chi_expansion (a : Vec r) (w : Sn n) :
    chi a w = ∑ s : Sn r, ((s.sign : ℤ) : ℚ) *
      (if shift s ≤ a then fixed (a - shift s) w else 0) := by
  unfold chi
  rw [alt_expansion, Finset.mul_sum, coeff_sum]
  apply sum_congr rfl
  intro s _
  have ht : expo (delta ∘ s) ≤ expo a ↔ shift s ≤ a := Iff.rfl
  have hd : expo a - expo (delta ∘ s) = expo (a - shift s) := by
    ext
    rfl
  rw [mul_left_comm, coeff_C_mul, coeff_mul_monomial']
  simp only [ht, hd, coeff_paint, mul_one]

-- Apply the same cycle-index calculation to the power sums and to fixed colorings.
-- The first specialization gives Jacobi-Trudi, the second gives orthogonality.
lemma frobenius {F : ∀ {m : ℕ}, Sn m → Poly J} (hf : mult (@F)) (a : Vec r)
    (ha : ∑ i, a i = n + ∑ i : Fin r, delta i) :
    avg (fun w : Sn n => C (chi a w) * F w) =
      jt (fun m => avg (fun w : Sn m => F w)) a := by
  unfold jt
  rw [det_apply']
  simp only [ofApp, avg, chi_expansion, map_sum, sum_mul, map_mul, map_intCast,
    mul_assoc]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, mul_left_comm]
  congr 1
  by_cases h : shift s ≤ a
  · have hh : ∑ i, (a - shift s) i = n := by
      simp only [Pi.sub_apply]
      rw [sum_tsub_distrib _ (fun i _ => h i),
        show ∑ i, shift s i = ∑ i : Fin r, delta i from sum_comp s delta, ha]
      omega
    simp only [if_pos h]
    refine (factor_avg (F := @F) (@hf) hh).trans ?_
    apply prod_congr rfl
    intro i _
    rw [if_pos (show delta (s i) ≤ a i from h i)]
    rfl
  · have hh := h
    simp only [Pi.le_def, not_forall] at hh
    obtain ⟨i,hi⟩ := hh
    simp only [if_neg h, map_zero, zero_mul, sum_const_zero, mul_zero]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

def dropVars (s : Finset (Fin r)) (h : ℕ → Poly (Fin r)) : Prop :=
  ∀ (m : ℕ) (d : Fin r →₀ ℕ), coeff d (h m) =
    if (∑ i, d i) = m ∧ ∀ i ∈ s, d i = 0 then 1 else 0

def down (h : ℕ → Poly (Fin r)) (k m : ℕ) :=
  if k ≤ m then h (m-k) else 0

lemma remove_var {s : Finset (Fin r)} {h : ℕ → Poly (Fin r)}
    (hs : dropVars s h) (x : Fin r) (hx : x ∉ s) :
    dropVars (insert x s) (fun m => h m - down h 1 m * X x) := by
  intro m d
  rw [coeff_sub, hs, coeff_mul_X']
  by_cases hd : d x = 0
  · simp [Finsupp.mem_support_iff, hd]
  have ht : (∑ i, (d - basis₁ x 1 : Fin r →₀ ℕ) i) + 1 = ∑ i, d i := by
    rw [← sum_erase_add _ _ (mem_univ x), ← sum_erase_add _ (fun i => d i) (mem_univ x)]
    have h0 : ∑ i ∈ univ.erase x, (d - basis₁ x 1 : Fin r →₀ ℕ) i =
        ∑ i ∈ univ.erase x, d i := by
      apply sum_congr rfl
      intro i hi
      simp [(mem_erase.mp hi).1.symm]
    rw [h0, Finsupp.tsub_apply, single_eq_same]
    omega
  have hz : (∀ i ∈ s, (d - basis₁ x 1 : Fin r →₀ ℕ) i = 0) ↔ ∀ i ∈ s, d i = 0 := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [show x ≠ i from fun he => hx (he.symm ▸ hi)]
  rw [if_pos (Finsupp.mem_support_iff.mpr hd)]
  cases m with
  | zero =>
    have hne : (∑ i, d i) ≠ 0 := by omega
    simp [down, hne]
  | succ m =>
    have he : (∑ i, (d - basis₁ x 1 : Fin r →₀ ℕ) i) = m ↔ (∑ i, d i) = m+1 := by omega
    simp [down, hd]
    simp only [hs m (d - basis₁ x 1), hz, he, sub_self]

-- Eliminating x replaces h_m by h_m - x h_(m-1). Keep the coefficients of
-- these column operations independent of the row exponent m.
lemma elim_vars (s : Finset (Fin r)) :
    ∃ h, dropVars s h ∧ ∀ k, k + s.card < r → ∃ c : Fin r → Poly (Fin r),
      ∀ m, down h k m = ∑ i, c i * down (H (Fin r)) (delta i) m := by
  induction s using fsInd with
  | empty =>
    refine ⟨H (Fin r), ?_, ?_⟩
    · intro m d
      simpa [expo] using (coeff_H (n := m) (asFun d))
    intro k hk
    let j : Fin r := ⟨r-1-k, by omega⟩
    have hj : delta j = k := by simp only [delta,j]; omega
    refine ⟨fun i => if i = j then 1 else 0, fun m => ?_⟩
    simp [ite_mul, hj]
  | insert x s hx ih =>
    obtain ⟨h,hs,ht⟩ := ih
    refine ⟨_, remove_var hs x hx, ?_⟩
    intro k hk
    rw [card_insert_of_notMem hx] at hk
    obtain ⟨c,hc⟩ := ht k (by omega)
    obtain ⟨b,hb⟩ := ht (k+1) (by omega)
    refine ⟨fun i => c i - X x * b i, fun m => ?_⟩
    simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, ← hc, ← hb]
    by_cases h1 : k ≤ m
    · by_cases h2 : k+1 ≤ m
      · simp [down,h1,h2,show 1 ≤ m-k by omega, Nat.sub_sub, mul_comm]
      · have : k = m := by omega
        subst k
        simp [down]
    · simp [down, h1, show ¬ k+1 ≤ m by omega]

lemma powers_row (x : Fin r) : ∃ c : Fin r → Poly (Fin r),
    ∀ m, (X x : Poly (Fin r)) ^ m = ∑ i, c i * down (H (Fin r)) (delta i) m := by
  obtain ⟨h,hs,ht⟩ := elim_vars (univ.erase x)
  obtain ⟨c,hc⟩ := ht 0 (by rw [card_erase_of_mem (mem_univ x),card_univ,finCard]; have := x.isLt; omega)
  refine ⟨c, fun m => ?_⟩
  rw [← hc, down, if_pos (Nat.zero_le m), Nat.sub_zero]
  apply MvPolynomial.ext
  intro d
  rw [coeff_X_pow, hs]
  suffices he : basis₁ x m = d ↔
      (∑ i, d i) = m ∧ ∀ i ∈ univ.erase x, d i = 0 by simp only [he]
  constructor
  · rintro rfl
    simp [single_apply]
    grind
  · rintro ⟨hd,hz⟩
    have h0 : ∑ i ∈ univ.erase x, d i = 0 := sum_eq_zero hz
    rw [← sum_erase_add _ _ (mem_univ x), h0, zero_add] at hd
    ext i
    by_cases hix : i = x
    · simp [hix, hd]
    simp [Ne.symm hix, hz i (by simp [hix])]

lemma delta_anti : StrictAnti (@delta r) := by
  intro i j hij
  unfold delta
  omega

lemma jt_empty {R : Type} [CommRing R] (h : ℕ → R) (hh : h 0 = 1) :
    jt h (@delta r) = 1 := by
  let M : Matrix (Fin r) (Fin r) R :=
    fun i j => if delta i ≤ delta j then h (delta j - delta i) else 0
  have ht : M.IsLowerTriangular := by
    intro i j hij
    exact if_neg (not_le.mpr (delta_anti hij))
  exact (det_of_isLowerTriangular M ht).trans (by simp [M,hh])

lemma bialt (a : Vec r) : jt (H (Fin r)) a * alt delta = alt a := by
  choose c hc using (@powers_row r)
  let B : Matrix (Fin r) (Fin r) (Poly (Fin r)) := fun i j => c j i
  have hb (b : Vec r) : jt (H (Fin r)) b * B.det = alt b := by
    let A : Matrix (Fin r) (Fin r) (Poly (Fin r)) :=
      fun i j => down (H (Fin r)) (delta i) (b j)
    change A.det * B.det = _
    rw [← det_transpose A, ← det_mul]
    apply congrArg det
    apply mExt
    intro i j
    rw [Matrix.mul_apply]
    change (∑ l, down (H (Fin r)) (delta l) (b i) * c j l) = X j ^ b i
    simpa only [mul_comm] using (hc j (b i)).symm
  have hz : H (Fin r) 0 = 1 := by
    apply MvPolynomial.ext
    intro d
    rw [show d = expo (asFun d) by simp [expo], coeff_H, coeff_one]
    simp [expo, Finsupp.ext_iff]
    simp only [eq_comm (a := (0 : ℕ))]
  rw [← hb delta, jt_empty _ hz, one_mul, hb]

lemma alt_coeff {a b : Vec r} (ha : StrictAnti a) (hb : StrictAnti b) :
    coeff (expo b) (alt a) = if a = b then 1 else 0 := by
  rw [alt_expansion, coeff_sum, sum_eq_single (1 : Sn r)]
  · simp [coeff_monomial, expo]
  · intro s _ hs
    have hne : a ∘ s ≠ b := by
      rintro rfl
      have ht : StrictMono s := fun _ _ h => ha.lt_iff_gt.mp (hb h)
      exact hs (pExt (congrFun ht.eq_id))
    rw [coeff_C_mul, coeff_monomial]
    simp [expo, hne]
  · simp

lemma chi_paint (a : Vec r) (ha : ∑ i, a i = n + ∑ i : Fin r, delta i) :
    avg (fun w : Sn n => C (chi a w) * paint (Fin r) w) = jt (H (Fin r)) a := by
  exact frobenius (F := fun {_} w => paint (Fin r) w) (@paint_mult (Fin r) _ _) a ha

lemma ortho {a b : Vec r} (ha : StrictAnti a) (hb : StrictAnti b)
    (ht : ∑ i, a i = n + ∑ i : Fin r, delta i) :
    ((n)! : ℚ)⁻¹ * ∑ w : Sn n, chi a w * chi b w = if a = b then 1 else 0 := by
  rw [← alt_coeff ha hb, ← bialt, ← chi_paint a ht]
  simp only [avg, mul_assoc, sum_mul, coeff_C_mul, coeff_sum, chi]

lemma pos_alt (a : Vec r) (ha : StrictAnti a) :
    0 < eval (fun i : Fin r => (1/2 : ℚ) ^ i.1) (alt a) := by
  let v (i : Fin r) := (1/2 : ℚ) ^ a i
  have hm : StrictMono v := by
    intro i j h
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (ha h)
  have he : eval (fun i : Fin r => (1/2 : ℚ) ^ i.1) (alt a) = (vandermonde v).det := by
    unfold alt
    rw [RingHom.map_det]
    apply congrArg det
    apply mExt
    intro i j
    simp [vandermonde_apply, v, ← pow_mul, mul_comm]
  rw [he, det_vandermonde]
  exact prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr (hm (mem_Ioi.mp hj))

-- At a geometric progression both alternants are positive Vandermonde determinants.
-- This fixes the sign of the virtual character.
lemma positive_pair {a : Vec r} (ha : StrictAnti a)
    (ht : ∑ i, a i = n + ∑ i : Fin r, delta i) :
    ∃ d : Vec r, 0 < ((n)! : ℚ)⁻¹ * ∑ w : Sn n, chi a w * fixed d w := by
  let f := jt (H (Fin r)) a
  let t := fun i : Fin r => (1/2 : ℚ) ^ i.1
  have hp : 0 < eval t f := by
    refine pos_of_mul_pos_left ?_ (pos_alt (@delta r) delta_anti).le
    rw [← map_mul]
    unfold f
    rw [bialt]
    exact pos_alt a ha
  have hp' : ∃ x, 0 < coeff x f := by
    by_contra! hn
    apply hp.not_ge
    rw [eval_eq]
    apply Finset.sum_nonpos
    intro x _
    exact mul_nonpos_of_nonpos_of_nonneg (hn x)
      (Finset.prod_nonneg fun i _ => pow_nonneg (by dsimp [t]; positivity) _)
  obtain ⟨x,hx⟩ := hp'
  refine ⟨asFun x, ?_⟩
  have hh : 0 < coeff (expo (asFun x)) f := by simpa [expo]
  unfold f at hh
  rw [← chi_paint a ht] at hh
  simpa only [avg, coeff_C_mul, coeff_sum, coeff_paint] using hh

def jtMat (f : Vec r) : Matrix (Fin r) (Fin r) OMA.S_mo_479341.Sym :=
  of fun i j => if i.1 ≤ f i + j.1 then complete (f i + j.1 - i.1) else 0

lemma jtMat_eq (f : Vec r) :
    jt complete (fun j => f j + delta j) = (jtMat f).det := by
  unfold jt
  rw [← det_transpose (jtMat f)]
  apply congrArg det
  apply mExt
  intro i j
  simp only [ofApp, transpose_apply, jtMat, delta]
  have he : r - 1 - i.1 ≤ f j + (r - 1 - j.1) ↔ j.1 ≤ f j + i.1 := by omega
  have ht : f j + (r - 1 - j.1) - (r - 1 - i.1) = f j + i.1 - j.1 := by omega
  simp only [he, ht]

lemma complete_zero : complete 0 = 1 := by
  simp [complete]

lemma trim_one (f : Vec (r+1)) (h : f (Fin.last r) = 0) :
    (jtMat f).det = (jtMat (fun i : Fin r => f i.castSucc)).det := by
  rw [det_succ_row _ (Fin.last r), sum_eq_single (Fin.last r)]
  · rw [pow_add, ← mul_pow]
    simp [jtMat, h, complete_zero, Fin.succAbove_last, submatrix]
  · intro j _ hj
    have lt : j.1 < r := by
      have := Fin.val_ne_of_ne hj
      simp at this
      omega
    simp [jtMat, h, lt.not_ge]
  · simp

section
open List
lemma trim (l : List ℕ) (f : Vec r) (k : ℕ)
    (hf : ofFn f = l ++ replicate k 0) :
    (jtMat f).det = schur l := by
  induction k generalizing r with
  | zero =>
    simp at hf
    have ht : r = l.length := by simpa using congrArg length hf
    subst r
    have he : f = l.get := ofFn_injective (hf.trans (ofFn_get l).symm)
    rw [he]
    rfl
  | succ k ih =>
    cases r with
    | zero => have hh := congrArg length hf; simp at hh
    | succ r =>
      rw [ofFn_succ', concat_eq_append, replicate_succ', ← append_assoc] at hf
      obtain ⟨h1,h2⟩ := append_inj hf (by
        have := congrArg length hf
        simp only [length_append, length_singleton] at this ⊢
        omega)
      rw [trim_one f (singleton_inj.mp h2)]
      exact ih _ h1

abbrev Part (n : ℕ) := Nat.Partition n

def rows (p : Part n) := p.parts.sort (· ≥ ·)

lemma rows_good (p : Part n) :
    (rows p).Pairwise (· ≥ ·) ∧ ∀ k ∈ rows p, 0 < k :=
  ⟨Multiset.pairwise_sort _ _, fun _ h => p.parts_pos (by simpa [rows] using h)⟩

lemma rows_sum (p : Part n) : (rows p).sum = n := by
  rw [← Multiset.sum_coe, rows, Multiset.sort_eq, p.parts_sum]

lemma pad_exists (p : Part n) : ∃ f : Vec n,
    ofFn f = rows p ++ replicate (n - (rows p).length) 0 := by
  have hl : (rows p).length ≤ n := by
    conv_rhs => rw [← rows_sum p]
    have aux (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.forall_mem_cons] at hl
        simp only [length_cons, List.sum_cons]
        have := ih hl.2
        omega
    exact aux _ (rows_good p).2
  have aux (l : List ℕ) (h : l.length = n) : ∃ f : Vec n, ofFn f = l := by
    subst n
    exact ⟨l.get, ofFn_get _⟩
  exact aux _ (by simp [Nat.add_sub_of_le hl])

def pad (p : Part n) := (pad_exists p).choose
def shape (p : Part n) : Vec n := fun i => pad p i + delta i
def ch (p : Part n) (w : Sn n) := chi (shape p) w

lemma shape_sum (p : Part n) : ∑ i, shape p i = n + ∑ i : Fin n, delta i := by
  simp only [shape, sum_add_distrib]
  rw [← sum_ofFn, pad, (pad_exists p).choose_spec]
  simp [rows_sum]

lemma shape_anti (p : Part n) : StrictAnti (shape p) := by
  have hh : (ofFn (pad p)).Pairwise (· ≥ ·) := by
    rw [pad, (pad_exists p).choose_spec, pairwise_append]
    refine ⟨(rows_good p).1, ?_, ?_⟩
    · exact pairwise_replicate.mpr (.inr le_rfl)
    intro a _ b hb
    have := eq_of_mem_replicate hb
    omega
  intro i j hij
  have hl := pairwise_iff_getElem.mp hh i.1 j.1 (by simp) (by simp) hij
  simp only [List.getElem_ofFn, Fin.eta] at hl
  exact Nat.add_lt_add_of_le_of_lt hl (delta_anti hij)

lemma shape_inj : Function.Injective (@shape n) := by
  intro p q h
  have he : pad p = pad q := funext fun i => Nat.add_right_cancel (congrFun h i)
  have hr (p : Part n) : (ofFn (pad p)).filter (· ≠ 0) = rows p := by
    rw [pad, (pad_exists p).choose_spec, filter_append,
      List.filter_eq_self.mpr (fun x hx => by simpa using ((rows_good p).2 x hx).ne')]
    simp
  have heq : rows p = rows q := by rw [← hr, ← hr q, he]
  apply Nat.Partition.ext
  simpa [rows] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq

end

lemma schur_formula (p : Part n) :
    avg (fun w : Sn n => C (ch p w) * power w) = schur (rows p) := by
  rw [show avg (fun w : Sn n => C (ch p w) * power w) =
    jt (fun m => avg (fun w : Sn m => power w)) (shape p) from
      frobenius (F := @power) (@power_mult) _ (shape_sum p)]
  simp_rw [avg_power]
  unfold shape
  rw [jtMat_eq]
  exact trim _ _ _ (pad_exists p).choose_spec

def kind (w : Sn n) : Part n :=
  ⟨w.partition.parts, w.partition.parts_pos, w.partition.parts_sum.trans (finCard n)⟩

lemma kind_eq {w v : Sn n} : kind w = kind v ↔ IsConj w v := by
  rw [partition_eq_of_isConj, Nat.Partition.ext_iff, Nat.Partition.ext_iff]
  rfl

lemma inv_conj (w : Sn n) : IsConj w w⁻¹ :=
  isConj_iff_cycleType_eq.mpr (cycleType_inv w).symm

open Subrepresentation renaming toRepresentation → subRep
open Representation renaming character → χ
section Rep

open Representation Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def colorRep (n : ℕ) (d : I → ℕ) : Representation ℂ (Sn n) (Color n d → ℂ) where
  toFun w :=
    { toFun := fun g c => g ⟨fun x => c.1 (w x), (hist_comp c.1 w).trans c.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext; rfl
  map_mul' := by intros; rfl

lemma fixed_char (w : Sn n) (d : I → ℕ) :
    (fixed d w : ℂ) = (χ (colorRep n d)) w := by
  unfold fixed χ
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ (Color n d))]
  simp only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, Rat.cast_sum]
  apply sum_congr rfl
  intro c _
  let y : Color n d := ⟨fun x => c.1 (w x), (hist_comp c.1 w).trans c.2⟩
  have he : y = c ↔ runs c c w := Subtype.ext_iff.trans funext_iff
  change (↑(if runs c c w then (1 : ℚ) else 0) : ℂ) = (Pi.single c 1 : Color n d → ℂ) y
  rw [Pi.single_apply]
  by_cases ht : runs c c w <;> simp [he, ht]

omit [FiniteDimensional ℂ V] in
lemma char_same (ρ : Representation ℂ (Sn n) V) {g h : Sn n} (he : IsConj g h) :
    χ ρ g = χ ρ h := by
  obtain ⟨k,rfl⟩ := isConj_iff.mp he
  exact (ρ.char_conj g k).symm

lemma fixed_same (d : I → ℕ) {w v : Sn n} (h : IsConj w v) : fixed d w = fixed d v := by
  apply Rat.cast_injective (α := ℂ)
  rw [fixed_char, fixed_char]
  exact char_same _ h

lemma ch_same (p : Part n) {w v : Sn n} (h : IsConj w v) : ch p w = ch p v := by
  unfold ch
  rw [chi_expansion, chi_expansion]
  simp_rw [fun d : Vec n => fixed_same d h]

end Rep

lemma orth (p q : Part n) :
    ((n)! : ℚ)⁻¹ * ∑ w : Sn n, ch p w * ch q w = if p = q then 1 else 0 := by
  unfold ch
  rw [ortho (shape_anti p) (shape_anti q) (shape_sum p)]
  by_cases h : p = q <;> simp [shape_inj.eq_iff, h]

def pick (p : Part n) : Sn n := by
  exact if h : ∃ w, kind w = p then h.choose else 1

lemma pick_kind (w : Sn n) : IsConj (pick (kind w)) w := by
  rw [← kind_eq, pick, dif_pos (show ∃ v, kind v = kind w from ⟨w,rfl⟩)]
  exact Classical.choose_spec (show ∃ v, kind v = kind w from ⟨w,rfl⟩)

def tab (n : ℕ) : Matrix (Part n) (Part n) ℚ :=
  of fun p q => ch p (pick q)

def dualTab (n : ℕ) : Matrix (Part n) (Part n) ℚ := by
  exact of fun q p =>
    ((n)! : ℚ)⁻¹ * ∑ w : Sn n, if kind w = q then ch p w else 0

-- Extend class functions to the partition index set. A one-sided inverse for
-- the square χ table suffices even without choosing canonical cycles.
lemma tab_inverse (n : ℕ) : dualTab n * tab n = 1 := by
  apply mul_eq_one_comm.mp
  apply mExt
  intro p q
  rw [Matrix.mul_apply, Matrix.one_apply, ← orth]
  simp only [tab, dualTab, ofApp]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  simp [fun w : Sn n => ch_same p (pick_kind w), mul_left_comm]

lemma expansion {R : Type} [CommRing R] [Algebra ℚ R] (f : Sn n → R)
    (hc : ∀ {w v}, IsConj w v → f w = f v) (g : Sn n) :
    f g = ∑ p : Part n, algebraMap ℚ R (ch p g) *
      (algebraMap ℚ R ((n)! : ℚ)⁻¹ *
        ∑ w : Sn n, algebraMap ℚ R (ch p w) * f w) := by
  let A := algebraMap ℚ R
  calc
    f g = ∑ i : Part n, A ((dualTab n * tab n) i (kind g)) * f (pick i) := by
      rw [tab_inverse]
      simp [Matrix.one_apply, apply_ite A, hc (pick_kind g)]
    _ = _ := by
      simp only [Matrix.mul_apply, map_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      simp only [dualTab, tab, ofApp, ch_same p (pick_kind g), map_mul, map_sum,
        sum_mul, mul_sum]
      rw [sum_comm]
      simp [apply_ite A, ite_mul, hc (pick_kind _), A, mul_comm, mul_left_comm]

section Characters

open Representation Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (Sn n) V)

def multCh (p : Part n) (f : Sn n → ℂ) : ℂ :=
  ((n)! : ℂ)⁻¹ * ∑ w : Sn n, (ch p w : ℂ) * f w

lemma group_card : Nat.card (Sn n) = (n)! := by
  simp [Nat.card_eq_fintype_card, Sn, card_perm]

lemma color_ip (d : Vec n) :
    ((n)! : ℂ)⁻¹ * ∑ w : Sn n, (fixed d w : ℂ) * χ ρ w =
      (finrank ℂ (IntertwiningMap ρ (colorRep n d)) : ℂ) := by
  let _ := invertibleOfNonzero (show (Nat.card (Sn n) : ℂ) ≠ 0 by
    rw [group_card]
    exact_mod_cast Nat.factorial_ne_zero n)
  have h := card_inv_mul_sum_char_mul_char_eq_finrank ρ (colorRep n d)
  rw [group_card] at h
  simp_rw [fun g : Sn n => (char_same ρ (inv_conj g)).symm] at h
  simp_rw [fixed_char]
  exact h

lemma integral_mult (p : Part n) : ∃ z : ℤ, multCh p (χ ρ) = (z : ℂ) := by
  let a := shape p
  let m (s : Sn n) := if shift s ≤ a then finrank ℂ
    (IntertwiningMap ρ (colorRep n (a - shift s))) else 0
  refine ⟨∑ s : Sn n, (s.sign : ℤ) * (m s : ℤ), ?_⟩
  unfold multCh ch
  simp only [chi_expansion, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, sum_mul, mul_assoc,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, mul_left_comm]
  by_cases hs : shift s ≤ a
  · simp only [m, if_pos hs, show shape p = a from rfl, color_ip]
  · simp [m, show shape p = a from rfl, hs]

omit [FiniteDimensional ℂ V] in
lemma decompose (w : Sn n) :
    χ ρ w = ∑ p : Part n, (ch p w : ℂ) * multCh p (χ ρ) := by
  have hc (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
  simpa only [hc, Rat.cast_inv, Rat.cast_natCast, multCh] using
    expansion (χ ρ) (fun h => char_same ρ h) w

lemma char_norm [ρ.IsIrreducible] :
    ((n)! : ℂ)⁻¹ * ∑ w, χ ρ w * χ ρ w = 1 := by
  let _ := invertibleOfNonzero (show (Nat.card (Sn n) : ℂ) ≠ 0 by
    rw [group_card]
    exact_mod_cast Nat.factorial_ne_zero n)
  have h := char_orthonormal ρ ρ
  rw [group_card, if_pos (show Nonempty (Representation.Equiv ρ ρ) from
    ⟨Representation.Equiv.refl ρ⟩)] at h
  simp_rw [fun g : Sn n => (char_same ρ (inv_conj g)).symm] at h
  simpa using h

lemma parseval [ρ.IsIrreducible] :
    ∑ p : Part n, multCh p (χ ρ) ^ 2 = 1 := by
  rw [← char_norm ρ]
  conv_rhs =>
    enter [2, 2, w, 1]
    rw [decompose ρ w]
  simp only [sum_mul, mul_right_comm _ (multCh _ _) _]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul, ← mul_assoc, sq]
  rfl

-- Integral multiplicities with sum of squares one have a single nonzero entry.
lemma identify [ρ.IsIrreducible] (p : Part n) (hp : 0 < (multCh p (χ ρ)).re) :
    ∀ w, χ ρ w = (ch p w : ℂ) := by
  choose z hz using integral_mult ρ
  have he : ∑ i, (z i)^2 = 1 := by
    have h := parseval ρ
    simp_rw [hz] at h
    exact_mod_cast h
  rw [hz] at hp
  have hz0 : 0 < z p := by simpa using hp
  have h1 : z p ^ 2 ≤ 1 := (single_le_sum (f := fun i => z i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ p)).trans_eq he
  have ep : z p = 1 := by nlinarith
  have h0 : ∑ i ∈ univ.erase p, z i ^ 2 = 0 := by
    rw [← sum_erase_add _ _ (mem_univ p), ep] at he
    linarith
  intro w
  rw [decompose ρ w, sum_eq_single p]
  · simp [hz, ep]
  · intro i _ hi
    have H0 := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (z i))).mp h0 i
      (mem_erase.mpr ⟨hi,mem_univ _⟩)
    have hi0 : z i = 0 := by nlinarith
    simp [hz, hi0]
  · simp

lemma split_char {U W : Subrepresentation ρ} (h : IsCompl U W) (g : Sn n) :
    χ ρ g = (χ (subRep U)) g + (χ (subRep W)) g := by
  have he : IsCompl U.toSubmodule W.toSubmodule := by
    constructor
    · exact disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    · exact codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)
  let e := U.toSubmodule.prodEquivOfIsCompl W.toSubmodule he
  let F := ((subRep U) g).prodMap ((subRep W) g)
  have hf : e.conj F = ρ g := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (map_add (ρ g) u.1 w.1).symm
  unfold χ
  rw [← hf, LinearMap.trace_conj', LinearMap.trace_prodMap']

lemma find_irred {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Sn n) V) (p : Part n) (hp : 0 < (multCh p (χ ρ)).re) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℂ D) (_ : FiniteDimensional ℂ D)
      (σ : Representation ℂ (Sn n) D), σ.IsIrreducible ∧
      0 < (multCh p (χ σ)).re := by
  by_cases hr : ρ.IsIrreducible
  · exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hr, hp⟩
  have hn : Nontrivial V := by
    by_contra! h
    have he (w : Sn n) : χ ρ w = 0 := by
      unfold χ
      rw [Subsingleton.elim (ρ w) 0, map_zero]
    simp [multCh, he] at hp
  have hsub : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    exact bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)
  rw [Representation.IsIrreducible, isSimpleOrder_iff, and_iff_right hsub] at hr
  push Not at hr
  obtain ⟨U,hU,hU'⟩ := hr
  obtain ⟨W,hW⟩ := exists_isCompl U
  have hw' : W ≠ ⊤ := by
    intro hw
    apply hU
    simpa [hw] using hW.inf_eq_bot
  have hs : multCh p (χ ρ) =
      multCh p (χ (subRep U)) + multCh p (χ (subRep W)) := by
    simp only [multCh, split_char ρ hW, mul_add, sum_add_distrib]
  rw [hs, Complex.add_re] at hp
  rcases lt_or_ge 0 (multCh p (χ (subRep U))).re with hu|hu
  · exact find_irred (subRep U) p hu
  · exact find_irred (subRep W) p (by linarith)
termination_by finrank ℂ V
decreasing_by
  · exact Submodule.finrank_lt (fun h => hU' (Subrepresentation.toSubmodule_injective h))
  · exact Submodule.finrank_lt (fun h => hw' (Subrepresentation.toSubmodule_injective h))

lemma actual (p : Part n) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℂ D) (_ : FiniteDimensional ℂ D)
      (σ : Representation ℂ (Sn n) D), σ.IsIrreducible ∧
      ∀ w, (χ σ) w = (ch p w : ℂ) := by
  obtain ⟨d,hd⟩ := positive_pair (shape_anti p) (shape_sum p)
  have hp : 0 < (multCh p (χ (colorRep n d))).re := by
    have he : multCh p (χ (colorRep n d)) =
        ((((n)! : ℚ)⁻¹ * ∑ w : Sn n, chi (shape p) w * fixed d w : ℚ) : ℂ) := by
      simp [multCh, ch, fixed_char]
    rw [he]
    rw [Complex.ratCast_re]
    exact_mod_cast hd
  obtain ⟨D,ga,mo,fd,σ,hs,ht⟩ := find_irred (colorRep n d) p hp
  exact ⟨D,ga,mo,fd,σ,hs,identify σ p ht⟩

-- Schur's lemma makes convolution by the character scalar on its representation.
lemma scalar_kernel [ρ.IsIrreducible] :
    ∃ a : ℂ, ∀ x, ∑ g, χ ρ g * (χ ρ) (g*x) = a * χ ρ x := by
  let T := ∑ g : Sn n, χ ρ g • ρ g
  have hT (x : Sn n) : T * ρ x = ρ x * T := by
    unfold T
    rw [sum_mul, mul_sum]
    apply sumE (MulAut.conj x⁻¹).toEquiv
    intro g
    change _ = ρ x * ((χ ρ) (x⁻¹ * g * (x⁻¹)⁻¹) • ρ (x⁻¹ * g * (x⁻¹)⁻¹))
    rw [char_conj, smul_mul_assoc, mul_smul_comm, ← map_mul, ← map_mul]
    group
  let E : IntertwiningMap ρ ρ := ⟨T,hT⟩
  obtain ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective E
  have he : T = a • (1 : Module.End ℂ V) :=
    congrArg (fun f : IntertwiningMap ρ ρ => f.toLinearMap) ha.symm
  refine ⟨a, fun x => ?_⟩
  have ht := congrArg (fun A : Module.End ℂ V => LinearMap.trace ℂ V (A * ρ x)) he
  simpa only [T, sum_mul, smul_mul_assoc, map_sum, map_smul, one_mul, smul_eq_mul,
    χ, map_mul] using ht

end Characters

lemma convolution (p : Part n) :
    ∃ a : ℚ, 0 < a ∧ ∀ x, ∑ g, ch p g * ch p (g*x) = a * ch p x := by
  obtain ⟨D,ga,mo,fd,ρ,hr,hρ⟩ := actual p
  obtain ⟨b,hb⟩ := scalar_kernel ρ
  simp_rw [hρ] at hb
  have he (x : Sn n) :
      ((∑ g, ch p g * ch p (g*x) : ℚ) : ℂ) = b * (ch p x : ℂ) := by
    simpa using hb x
  have hpos : 0 < ch p 1 := by
    have hd := hρ 1
    rw [Representation.char_one] at hd
    have hf : 0 < Module.finrank ℂ D := by
      by_contra! h
      have hz : Module.finrank ℂ D = 0 := Nat.eq_zero_of_le_zero h
      have : Subsingleton D := Module.finrank_zero_iff.mp hz
      have h0 (w : Sn n) : ch p w = 0 := by
        apply Rat.cast_injective (α := ℂ)
        rw [← hρ, χ, Subsingleton.elim (ρ w) 0, map_zero, Rat.cast_zero]
      have ht := orth p p
      simp [h0] at ht
    have heq : (Module.finrank ℂ D : ℚ) = ch p 1 := by exact_mod_cast hd
    rw [← heq]
    positivity
  have h1 : ∑ g, ch p g * ch p (g*1) = ((n)! : ℚ) := by
    have ht := orth p p
    rw [if_pos rfl, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.factorial_ne_zero n), mul_one] at ht
    simpa using ht
  have he1 := he 1
  rw [h1] at he1
  refine ⟨((n)! : ℚ) / ch p 1, div_pos (by exact_mod_cast Nat.factorial_pos n) hpos, fun x => ?_⟩
  apply Rat.cast_injective (α := ℂ)
  rw [he, Rat.cast_mul, Rat.cast_div, he1, mul_div_cancel_right₀ _ (by exact_mod_cast hpos.ne')]

-- After multiplication by a positive scalar the entry sum is a sum of squares.
lemma gram (p : Part n) {A : Type} [Fintype A] (f : A → Sn n) :
    0 ≤ ∑ i, ∑ j, ch p ((f i)⁻¹ * f j) := by
  obtain ⟨a,ha,he⟩ := convolution p
  have h (i j : A) :
      a * ch p ((f i)⁻¹ * f j) = ∑ g, ch p (g * f i) * ch p (g * f j) := by
    rw [← he]
    symm
    apply sumE (Equiv.mulRight (f i))
    intro g
    simp [mul_assoc]
  apply nonneg_of_mul_nonneg_right _ ha
  simp_rw [mul_sum, h]
  have hs (i : A) : (∑ j, ∑ g, ch p (g * f i) * ch p (g * f j)) =
      ∑ g, ∑ j, ch p (g * f i) * ch p (g * f j) := sum_comm
  simp_rw [hs]
  rw [sum_comm]
  refine sum_nonneg fun g _ => ?_
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

lemma power_expansion (w : Sn n) :
    power w = ∑ p : Part n, C (ch p w) * schur (rows p) := by
  have hc {v t : Sn n} (he : IsConj v t) : power v = power t := by
    unfold power
    rw [partition_eq_of_isConj.mp he]
  rw [expansion power hc w]
  simp_rw [← MvPolynomial.C_eq_algebraMap, ← schur_formula, avg]

lemma sum_expansion (n : ℕ) :
    (∑ u : Match n, ∑ v : Match n, meander n u v) =
    ∑ p : Part n, C (∑ u : Match n, ∑ v : Match n, ch p ((pm u)⁻¹ * pm v)) *
      schur (rows p) := by
  simp_rw [entry_power, power_expansion]
  have hs (u : Match n) :
      (∑ v : Match n, ∑ p : Part n, C (ch p ((pm u)⁻¹ * pm v)) * schur (rows p)) =
       ∑ p : Part n, ∑ v : Match n, C (ch p ((pm u)⁻¹ * pm v)) * schur (rows p) := sum_comm
  simp_rw [hs]
  rw [sum_comm]
  simp only [map_sum, sum_mul]

end Meander

open Meander

theorem OMA.solution : OMA.R_mo_479341_R1.H2 := by
  intro n
  let term : Part n → ℚ × List ℕ := fun p =>
    (∑ u : Match n, ∑ v : Match n, ch p ((pm u)⁻¹ * pm v), rows p)
  refine ⟨(univ : Finset (Part n)).toList.map term, ?_, ?_⟩
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht
    exact ⟨gram p pm, rows_good p⟩
  · rw [List.map_map, Finset.sum_map_toList]
    exact sum_expansion n
