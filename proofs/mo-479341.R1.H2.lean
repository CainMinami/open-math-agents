import OMAReductions.R_mo_479341_R1

-- Credit: @Cameron-Lyons

-- Credit: @longvvy

open Nat renaming factorial_ne_zero → factNZ, card → nCd
open Fin renaming ext → fE
open Finset renaming induction_on → sI, sum_congr → sC, prod_congr → pC, sum_comm → sW, mul_sum → mS, sum_mul → sM, mem_univ → inU, sum_eq_single → sOne, sum_insert → sIn, sum_erase_add → sEA, sum_add_distrib → sD
open Rat renaming cast_injective → injQ
open Module renaming finrank → dimV
open Subtype renaming ext → tE
open OMA.S_mo_479341 Equiv Finset
open scoped Nat Classical
open Fintype hiding prod_congr sum_congr sum_eq_single complete
open Matrix hiding single_apply
open Perm
open Finsupp hiding sum_mul mul_sum sum_comm sum_eq_single

noncomputable section

open Fintype renaming card_congr → cE, card → fc, sum_equiv → sE, equivFinOfCardEq → eF, card_sigma → cS, card_fin → cF
open Finsupp renaming equivFunOnFinite → eA, single → b₁
open Perm renaming ext → pE, parts_partition → pP, sum_cycleType → cT, mul_apply → pM
open Matrix renaming ext → mE, of_apply → oA, mul_apply → mM
open Equiv renaming sigmaCongrRight → sigR
open MvPolynomial renaming X → varX, coeff_C_mul → coC, coeff_monomial → coM, coeff_sum → coS
open Subrepresentation renaming toSubmodule → sMod, toSubmodule_injective → sInj
namespace Md
abbrev FT := Fintype
abbrev DE := DecidableEq
abbrev FS := Finset
abbrev FD := FiniteDimensional
abbrev AG := AddCommGroup

alias apE := congrArg
alias mA := mul_assoc
alias mC := mul_comm
alias mLC := mul_left_comm
alias mapM := map_mul

abbrev Mt := Matching

variable {n : ℕ}

-- The vertices strictly inside a chord form a smaller fixed-point-free involution.
section
variable (u : Mt n)
lemma ins {a x : Fin (2*n)} (h : a < x) (k : x < u.1 a) :
    a < u.1 x ∧ u.1 x < u.1 a := by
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

lemma pL {a : Fin (2*n)} (h : a < u.1 a) :
    a.1 % 2 ≠ (u.1 a).val % 2 := by
  let S := Ioo a (u.1 a)
  let f : S → S := λ x ↦ ⟨u.1 x, mem_Ioo.2
    (ins u (mem_Ioo.1 x.2).1 (mem_Ioo.1 x.2).2)⟩
  have hf : Function.Involutive f := λ x ↦ tE (u.2.1 x).1
  let w : Perm S := ⟨f, f, hf, hf⟩
  have hw : w ^ 2 = 1 := by
    rw [sq]
    exact pE hf
  have hs : w.support = univ := by
    ext x
    simp only [mem_support, inU, iff_true]
    exact λ e ↦ (u.2.1 x).2 (apE Subtype.val e)
  have he := two_dvd_card_support hw
  rw [hs, card_univ, card_coe, Fin.card_Ioo] at he
  omega

lemma py (a : Fin (2*n)) :
    a.1 % 2 ≠ (u.1 a).val % 2 := by
  rcases lt_or_gt_of_ne (u.2.1 a).2 with h|h
  · have e := (u.2.1 a).1
    have t := pL u (a := u.1 a) (by rwa [e])
    rw [e] at t
    exact Ne.symm t
  exact pL u h

def ev (k : Fin n) : Fin (2*n) := ⟨2*k.1, by omega⟩
def od (k : Fin n) : Fin (2*n) := ⟨2*k.1+1, by omega⟩
def half (x : Fin (2*n)) : Fin n := ⟨x.1 / 2, by omega⟩

lemma onEven (k : Fin n) :
    od (half (u.1 (ev k))) = u.1 (ev k) := by
  have h := py u (ev k)
  change 2 * k.1 % 2 ≠ _ at h
  apply fE
  change 2 * ((u.1 (ev k)).val / 2) + 1 = _
  omega

lemma onOdd (k : Fin n) :
    ev (half (u.1 (od k))) = u.1 (od k) := by
  have h := py u (od k)
  change (2 * k.1 + 1) % 2 ≠ _ at h
  apply fE
  change 2 * ((u.1 (od k)).val / 2) = _
  omega

def pm : Perm (Fin n) where
  toFun k := half (u.1 (ev k))
  invFun k := half (u.1 (od k))
  left_inv k := by
    dsimp only
    rw [onEven, (u.2.1 _).1]
    apply fE
    change 2 * k.1 / 2 = _
    omega
  right_inv k := by
    dsimp only
    rw [onOdd, (u.2.1 _).1]
    apply fE
    change (2 * k.1 + 1) / 2 = _
    omega

end

abbrev Sn (n : ℕ) := Perm (Fin n)

lemma cN (w : Sn n) (k : ℕ) : cycles w k = w.partition.parts.count k := by
  rw [pP, Multiset.count_add, Multiset.count_replicate]
  by_cases hk : k = 1
  · subst k
    have hz : w.cycleType.count 1 = 0 := Multiset.count_eq_zero.2 λ h ↦
      (by have := two_le_of_mem_cycleType h; omega)
    have he : univ.filter (λ x ↦ w x = x) = w.supportᶜ := by
      ext x
      simp
    simp [cycles, hz, he, card_compl]
  simp [cycles, hk, Ne.symm hk]

def pw (w : Sn n) : OMA.S_mo_479341.Sym :=
  (w.partition.parts.map varX).prod

lemma pwE (w : Sn n) :
    pw w = ∏ k ∈ Icc 1 n, varX k ^ cycles w k := by
  simp only [pw, cN, Finset.prod_multiset_map_count]
  apply Finset.prod_subset
  · intro i hi
    have h := Multiset.mem_toFinset.1 hi
    have he := w.partition.parts_sum
    have hl := Multiset.le_sum_of_mem h
    rw [he, cF] at hl
    exact mem_Icc.2 ⟨w.partition.parts_pos h, hl⟩
  · intro i _ hi
    simp [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hi)]

section Bk

variable {I : Type} [FT I] [DE I] {d : I → ℕ}

abbrev Bk (d : I → ℕ) := (i : I) → Sn (d i)
abbrev Pl (d : I → ℕ) := Σ i, Fin (d i)

variable (e : Pl d ≃ Fin n) (v : Bk d)
def jP : Sn n :=
  e.permCongr (sigR v)

omit [FT I] [DE I] in
lemma ja (i : I) (x : Fin (d i)) :
    jP e v (e ⟨i,x⟩) = e ⟨i,v i x⟩ := by
  simp [jP]

def sl (i : I) :
    Fin (d i) ≃ {x : Fin n // (e.symm x).1 = i} where
  toFun x := ⟨e ⟨i,x⟩, by simp⟩
  invFun y := Fin.cast (apE d y.2) (e.symm y).2
  left_inv x := by
    apply fE
    exact apE (λ z : Pl d => z.2.val) (e.symm_apply_apply ⟨i,x⟩)
  right_inv y := by
    apply tE
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have cast_heq {a b : ℕ} (p : a = b) (x : Fin a) : Fin.cast p x ≍ x := by
      subst b
      rfl
    exact Sigma.ext y.2.symm (cast_heq (apE d y.2) (e.symm y).2)

lemma cJ :
    (jP e v).cycleType = ∑ i, (v i).cycleType := by
  suffices h : ∀ s : FS I, ∃ w : Sn n, w.cycleType = ∑ i ∈ s, (v i).cycleType ∧
      ∀ (i : I) (x : Fin (d i)), w (e ⟨i,x⟩) =
        if i ∈ s then e ⟨i,v i x⟩ else e ⟨i,x⟩ by
    have ⟨w,hw,hx⟩ := h univ
    have he : jP e v = w := by
      apply pE
      intro y
      obtain ⟨⟨i,x⟩, rfl⟩ := e.surjective y
      simp [ja, hx]
    rw [he, hw]
  intro s
  induction s using sI with
  | empty => exact ⟨1, by simp, by simp⟩
  | @insert i s hi ih =>
    have ⟨w,hw,hx⟩ := ih
    let u := (v i).extendDomain (sl e i)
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
    · rw [hd.cycleType_mul, hw, sIn hi, show u.cycleType = (v i).cycleType from
        cycleType_extendDomain (sl e i)]
    intro j x
    by_cases h : j = i
    · subst j
      simp [pM, hx, hi, hu]
    · by_cases hj : j ∈ s <;> simp [pM, hx, h, hj, hv j h]

lemma pJ :
    (jP e v).partition.parts = ∑ i, (v i).partition.parts := by
  have hc : fc (Fin n) = ∑ i, fc (Fin (d i)) :=
    (cE e).symm.trans (cS)
  simp only [pP, ← cT, cJ, sD]
  congr 1
  have hsum : (∑ i, (v i).cycleType).sum = ∑ i, (v i).cycleType.sum := by
    exact map_sum (Multiset.sumAddMonoidHom : Multiset ℕ →+ ℕ) _ _
  rw [hsum, hc, ← Finset.sum_tsub_distrib _ (λ i _ ↦ sum_cycleType_le (v i))]
  generalize (univ : FS I) = s
  induction s using sI with
  | empty => simp
  | insert a s ha ih => rw [sIn ha, sIn ha, Multiset.replicate_add, ih]

end Bk

-- Label the odd places by their partners under u. The two blocks of uv then act
-- by mutually inverse permutations, including the length-one cycles.
def ps (u : Mt n) : Pl (λ _ : Bool => n) ≃ Fin (2*n) := by
  let f : Pl (λ _ : Bool => n) → Fin (2*n) :=
    λ z ↦ if z.1 then u.1 (ev z.2) else ev z.2
  have hev : Function.Injective (@ev n) := by
    intro a b h
    have t : 2*a.1 = 2*b.1 := apE Fin.val h
    omega
  have hne (x y : Fin n) : u.1 (ev x) ≠ ev y := by
    intro h
    have h' := py u (ev x)
    rw [h] at h'
    change 2 * x.1 % 2 ≠ 2 * y.1 % 2 at h'
    omega
  refine Equiv.ofBijective f ((bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro ⟨b,x⟩ ⟨c,y⟩
    cases b <;> cases c <;> simp [f, hev.eq_iff, hne, λ x y ↦ Ne.symm (hne x y)]
  · simp [Pl, cS, two_mul]

lemma eP (u v : Mt n) :
    meander n u v = pw ((pm u)⁻¹ * pm v) := by
  let w := (pm u)⁻¹ * pm v
  let b : Bk (λ _ : Bool => n) := λ t ↦ if t then w⁻¹ else w
  have h (x : Fin n) : v.1 (ev x) = od (pm v x) := (onEven v x).symm
  have k (x : Fin n) : u.1 (od x) = ev ((pm u)⁻¹ x) := (onOdd u x).symm
  have he : u.1 * v.1 = jP (ps u) b := by
    apply pE
    intro y
    obtain ⟨⟨t,x⟩,rfl⟩ := (ps u).surjective y
    rw [ja, pM]
    cases t
    · change u.1 (v.1 (ev x)) = ev (w x)
      rw [h, k]
      rfl
    · change u.1 (v.1 (u.1 (ev x))) = u.1 (ev (w⁻¹ x))
      rw [show u.1 (ev x) = od (pm u x) from (onEven u x).symm,
        show v.1 (od (pm u x)) = ev ((pm v)⁻¹ (pm u x)) from (onOdd v _).symm]
      simp [w]
  have hinv : (w⁻¹).partition.parts = w.partition.parts := by
    rw [pP, pP, ← cT,
      ← cT, cycleType_inv]
  rw [pwE]
  apply pC rfl
  intro i _
  change varX i ^ (cycles (u.1 * v.1) i / 2) = varX i ^ cycles w i
  rw [cN, cN, he, pJ, sum_bool]
  simp [b, hinv, Multiset.count_add, ← two_mul]

section Colors

variable {I : Type} [FT I] [DE I] {d : I → ℕ}

def hist (f : Fin n → I) (i : I) := fc {x // f x = i}

omit [FT I] in
lemma hC (f : Fin n → I) (w : Sn n) : hist (f ∘ w) = hist f := by
  funext i
  exact cE (Equiv.subtypeEquiv w (λ _ ↦ Iff.rfl))

abbrev Cl (n : ℕ) (d : I → ℕ) := {f : Fin n → I // hist f = d}

section
variable (c a : Cl n d) (v : Bk d)
def iF (i : I) : Fin (d i) ≃ {x // c.1 x = i} :=
  (eF (show fc {x // c.1 x = i} = d i from
      congrFun c.2 i)).symm

def ly : Pl d ≃ Fin n :=
  (sigR (iF c)).trans (sigmaFiberEquiv c.1)

omit [FT I] in
lemma yE (i : I) (x : Fin (d i)) :
    c.1 (ly c ⟨i,x⟩) = i := (iF c i x).2

lemma cX (h : ∑ i, d i = n) : Nonempty (Cl n d) := by
  let e : Pl d ≃ Fin n := eF (by simp [Pl, cS,h])
  refine ⟨λ x ↦ (e.symm x).1, funext λ i ↦ ?_⟩
  exact (cE (sl e i)).symm.trans (cF _)

def rn (w : Sn n) := ∀ x, a.1 (w x) = c.1 x

instance (w : Sn n) : Decidable (rn c a w) :=
  inferInstanceAs (Decidable (∀ x, a.1 (w x) = c.1 x))

def lk : Sn n :=
  (ly c).symm.trans ((sigR v).trans (ly a))

omit [FT I] in
lemma lE (i : I) (x : Fin (d i)) :
    lk c a v (ly c ⟨i,x⟩) = ly a ⟨i, v i x⟩ := by
  simp [lk]

omit [FT I] in
lemma lR : rn c a (lk c a v) := by
  intro y
  obtain ⟨⟨i,x⟩,rfl⟩ := (ly c).surjective y
  rw [lE, yE, yE]

def aB : Bk d ≃ {w // rn c a w} := by
  refine Equiv.ofBijective (λ v ↦ ⟨lk c a v, lR c a v⟩) ⟨?_, ?_⟩
  · intro v t he
    have h : lk c a v = lk c a t := apE Subtype.val he
    funext i
    apply pE
    intro x
    have h1 := DFunLike.congr_fun h (ly c ⟨i,x⟩)
    rw [lE, lE] at h1
    exact eq_of_heq (Sigma.mk.inj ((ly a).injective h1)).2
  · rintro ⟨w,hw⟩
    let q (i : I) : {x // c.1 x = i} ≃ {x // a.1 x = i} :=
      Equiv.subtypeEquiv w (λ x ↦ by rw [hw x])
    let v : Bk d := λ i ↦ (iF c i).trans ((q i).trans (iF a i).symm)
    refine ⟨v, tE ?_⟩
    change lk c a v = w
    apply pE
    intro y
    obtain ⟨⟨i,x⟩,rfl⟩ := (ly c).surjective y
    rw [lE]
    exact apE Subtype.val ((iF a i).apply_symm_apply (q i (iF c i x)))

end

lemma rZ {A R : Type} [FT A] [AddCommMonoid R] (p : A → Prop)
    [DecidablePred p] (f : A → R) :
    (∑ x, if p x then f x else 0) = ∑ x : {x // p x}, f x := by
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

lemma cc (c : Cl n d) :
    fc (Cl n d) * fc (Bk d) = fc (Sn n) := by
  calc
    _ = ∑ a : Cl n d, ∑ w : Sn n, if rn c a w then 1 else 0 := by
      simp_rw [rZ (rn c _) (λ _ ↦ (1 : ℕ))]
      have h (a : Cl n d) := (cE (aB c a)).symm
      simp [h]
    _ = _ := by
      rw [sW]
      have h (w : Sn n) : ∃ a : Cl n d, ∀ b, rn c b w ↔ b = a := by
        refine ⟨⟨(λ x ↦ c.1 (w⁻¹ x)), (hC _ _).trans c.2⟩, λ b ↦ ⟨?_, ?_⟩⟩
        · intro hb
          apply tE
          funext x
          simpa using hb (w⁻¹ x)
        · rintro rfl x
          simp
      have hs (w : Sn n) : (∑ a : Cl n d, if rn c a w then 1 else 0) = 1 := by
        have ⟨a,ha⟩ := h w
        simp [ha]
      simp [hs]

def fx (d : I → ℕ) (w : Sn n) : ℚ :=
  ∑ c : Cl n d, if rn c c w then 1 else 0

end Colors

open MvPolynomial

abbrev PL (J : Type) := MvPolynomial J ℚ

variable {I J : Type} [FT I] [DE I]

def av (f : Sn n → PL J) := C (n ! : ℚ)⁻¹ * ∑ w, f w

def mult (F : ∀ {n : ℕ}, Sn n → PL J) : Prop :=
  ∀ {I : Type} [FT I] [DE I] {n : ℕ} {d : I → ℕ}
    (e : Pl d ≃ Fin n) (v : Bk d), F (jP e v) = ∏ i, F (v i)

lemma pwM : mult (@pw) := by
  intro I _ _ n d e v
  unfold pw
  rw [pJ]
  generalize (univ : FS I) = s
  induction s using sI with
  | empty => simp
  | insert i s hi ih =>
    rw [sIn hi, prod_insert hi, Multiset.map_add, Multiset.prod_add, ih]

-- Averaging a multiplicative weight against a fixed-content permutation character
-- factors into independent averages on the color classes.
lemma fA {F : ∀ {m : ℕ}, Sn m → PL J} (hf : mult (@F))
    {d : I → ℕ} (hd : ∑ i, d i = n) :
    av (λ w : Sn n => C (fx d w) * F w) = ∏ i, av (λ w : Sn (d i) => F w) := by
  have ⟨a⟩ := cX hd
  have hsum (c : Cl n d) :
      (∑ w : Sn n, if rn c c w then F w else 0) =
        ∑ v : Bk d, ∏ i, F (v i) := by
    rw [rZ]
    symm
    apply sE (aB c c)
    intro v
    exact (hf (ly c) v).symm
  have hc := cc a
  simp only [Bk, Sn, Fintype.card_pi, card_perm, cF] at hc
  have hq : (n ! : ℚ)⁻¹ * (fc (Cl n d) : ℚ) =
      ∏ i, ((d i)! : ℚ)⁻¹ := by
    rw [prod_inv_distrib, ← Nat.cast_prod, ← hc, Nat.cast_mul, _root_.mul_inv_rev,
      mA, inv_mul_cancel₀, mul_one]
    exact_mod_cast (card_pos_iff.2 (show Nonempty (Cl n d) from ⟨a⟩)).ne'
  unfold av fx
  simp only [map_sum, apply_ite C, map_one, map_zero, sM, ite_mul, one_mul, zero_mul]
  rw [sW]
  simp_rw [hsum]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mA, prod_mul_distrib,
    Fintype.prod_sum, ← map_prod, ← hq, mapM, map_natCast]

lemma hS (f : Fin n → I) : ∑ i, hist f i = n := by
  simpa [hist, cS] using cE (sigmaFiberEquiv f)

def xp (d : I → ℕ) := (eA.symm d : I →₀ ℕ)

def wt (f : Fin n → I) : PL I := ∏ j, X (f j)

lemma wE (f : Fin n → I) : wt f = monomial (xp (hist f)) 1 := by
  have hw : (∑ j, b₁ (f j) 1 : I →₀ ℕ) = xp (hist f) := by
    ext i
    simp [finsetSum_apply, single_apply, xp, hist, Fintype.card_subtype]
  rw [← hw]
  unfold wt
  generalize (univ : FS (Fin n)) = s
  induction s using sI with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sIn ha, ih, add_comm, monomial_add_single, pow_one, mC]

def pt (I : Type) [FT I] [DE I] (w : Sn n) : PL I :=
  ∑ f : Fin n → I, if ∀ x, f (w x) = f x then wt f else 0

lemma cf (w : Sn n) (d : I → ℕ) :
    coeff (xp d) (pt I w) = fx d w := by
  unfold pt fx rn
  rw [coS]
  erw [← rZ (λ f : Fin n → I => hist f = d)
    (λ f ↦ if ∀ x, f (w x) = f x then (1 : ℚ) else 0)]
  apply sC rfl
  intro f _
  by_cases h : ∀ x, f (w x) = f x <;> simp [h, wE, coM, xp]

lemma paint_mult (I : Type) [FT I] [DE I] : mult (λ {_} w ↦ pt I w) := by
  intro K _ _ n d e v
  unfold pt
  rw [Fintype.prod_sum]
  let E : (Fin n → I) ≃ ((i : K) → Fin (d i) → I) :=
    (e.symm.arrowCongr (Equiv.refl I)).trans (Equiv.piCurry (λ _ _ ↦ I))
  apply sE E
  intro f
  have he (i : K) (x : Fin (d i)) : E f i x = f (e ⟨i,x⟩) := rfl
  have hw : wt f = ∏ i, wt (E f i) := by
    unfold wt
    rw [← prod_comp e (λ x ↦ (X (f x) : PL I)), Fintype.prod_sigma]
    rfl
  split_ifs with h
  · rw [hw]
    apply pC rfl
    intro i _
    apply (if_pos _).symm
    intro x
    simpa only [he, ja] using h (e ⟨i,x⟩)
  · push Not at h
    have ⟨x,hx⟩ := h
    obtain ⟨⟨i,y⟩,rfl⟩ := e.surjective x
    symm
    refine prod_eq_zero (inU i) (if_neg λ hi ↦ hx ?_)
    rw [ja]
    exact hi y

lemma aP (m : ℕ) : av (λ w : Sn m => pw w) = complete m := by
  simp only [av, complete, pwE]

def H (I : Type) [FT I] [DE I] (m : ℕ) : PL I :=
  av (λ w : Sn m => pt I w)

lemma cH (d : I → ℕ) :
    coeff (xp d) (H I n) = if ∑ i, d i = n then 1 else 0 := by
  simp only [H, av, coC, coS, cf]
  split_ifs with h
  · have ht : mult (J := I) (λ {_} _ ↦ 1) := by
      intro K _ _ m a e v
      simp
    have h1 (m : ℕ) : av (J := I) (λ _ : Sn m => 1) = 1 := by
      simp [av, Sn, card_perm]
      rw [← map_natCast C, ← mapM, inv_mul_cancel₀ (by positivity), map_one]
    have t := fA (F := λ {_} _ ↦ (1 : PL I)) (@ht) h
    simp only [mul_one, h1, prod_const_one] at t
    unfold av at t
    rw [← map_sum, ← mapM] at t
    exact MvPolynomial.C_injective I ℚ (t.trans (map_one C).symm)
  · have he : IsEmpty (Cl n d) := ⟨λ c ↦ h (by rw [← c.2, hS])⟩
    simp [fx]

variable {r : ℕ}

abbrev Vc (r : ℕ) := Fin r → ℕ

def Dl (i : Fin r) := r - 1 - i.1

def atL (a : Vc r) : PL (Fin r) :=
  det (of λ i j : Fin r => (X j : PL (Fin r)) ^ a i)

def jt {R : Type} [CommRing R] (h : ℕ → R) (a : Vc r) :=
  det (of λ i j : Fin r => if Dl i ≤ a j then h (a j - Dl i) else 0)

def chi (a : Vc r) (w : Sn n) : ℚ :=
  coeff (xp a) (pt (Fin r) w * atL Dl)

def zD (s : Sn r) := λ i ↦ Dl (s i)

lemma mP (d : Vc r) :
    (∏ i, (X i : PL (Fin r)) ^ d i) = monomial (xp d) 1 := by
  have hw : (∑ i, b₁ i (d i)) = xp d := by
    ext i
    simp [finsetSum_apply, single_apply, xp]
  rw [← hw]
  generalize (univ : FS (Fin r)) = s
  induction s using sI with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sIn ha, ih, add_comm, monomial_add_single, mC]

lemma aX (a : Vc r) :
    atL a = ∑ s : Sn r, C ((s.sign : ℤ) : ℚ) * monomial (xp (a ∘ s)) 1 := by
  unfold atL
  rw [det_apply']
  simp only [oA, map_intCast, ← mP, Function.comp_def]

open scoped Classical in
lemma χX (a : Vc r) (w : Sn n) :
    chi a w = ∑ s : Sn r, ((s.sign : ℤ) : ℚ) *
      (if zD s ≤ a then fx (a - zD s) w else 0) := by
  unfold chi
  rw [aX, Finset.mul_sum, coS]
  apply sC rfl
  intro s _
  have ht : xp (Dl ∘ s) ≤ xp a ↔ zD s ≤ a := Iff.rfl
  have hd : xp a - xp (Dl ∘ s) = xp (a - zD s) := by
    ext
    rfl
  rw [mLC, coC, coeff_mul_monomial']
  simp only [ht, hd, cf, mul_one]

-- Apply the same cycle-index calculation to the power sums and to fixed colorings.
-- The first specialization gives Jacobi-Trudi, the second gives orthogonality.
lemma fr {F : ∀ {m : ℕ}, Sn m → PL J} (hf : mult (@F)) (a : Vc r)
    (ha : ∑ i, a i = n + ∑ i : Fin r, Dl i) :
    av (λ w : Sn n => C (chi a w) * F w) =
      jt (λ m ↦ av (λ w : Sn m => F w)) a := by
  unfold jt
  rw [det_apply']
  simp only [oA, av, χX, map_sum, sM, mapM, map_intCast,
    mA]
  rw [sW, mS]
  apply sC rfl
  intro s _
  rw [← mS, mLC]
  congr 1
  by_cases h : zD s ≤ a
  · have hh : ∑ i, (a - zD s) i = n := by
      simp only [Pi.sub_apply]
      rw [sum_tsub_distrib _ (λ i _ ↦ h i),
        show ∑ i, zD s i = ∑ i : Fin r, Dl i from sum_comp s Dl, ha]
      omega
    simp only [if_pos h]
    refine (fA (F := @F) (@hf) hh).trans ?_
    apply pC rfl
    intro i _
    rw [if_pos (show Dl (s i) ≤ a i from h i)]
    rfl
  · have hh := h
    simp only [Pi.le_def, not_forall] at hh
    have ⟨i,hi⟩ := hh
    simp only [if_neg h, map_zero, zero_mul, sum_const_zero, mul_zero]
    exact (prod_eq_zero (inU i) (if_neg hi)).symm

def dV (s : FS (Fin r)) (h : ℕ → PL (Fin r)) : Prop :=
  ∀ (m : ℕ) (d : Fin r →₀ ℕ), coeff d (h m) =
    if (∑ i, d i) = m ∧ ∀ i ∈ s, d i = 0 then 1 else 0

def dn (h : ℕ → PL (Fin r)) (k m : ℕ) :=
  if k ≤ m then h (m-k) else 0

lemma rV {s : FS (Fin r)} {h : ℕ → PL (Fin r)}
    (hs : dV s h) (x : Fin r) (hx : x ∉ s) :
    dV (insert x s) (λ m ↦ h m - dn h 1 m * X x) := by
  intro m d
  rw [coeff_sub, hs, coeff_mul_X']
  by_cases hd : d x = 0
  · simp [Finsupp.mem_support_iff, hd]
  have ht : (∑ i, (d - b₁ x 1 : Fin r →₀ ℕ) i) + 1 = ∑ i, d i := by
    rw [← sEA _ _ (inU x), ← sEA _ (λ i ↦ d i) (inU x)]
    have h0 : ∑ i ∈ univ.erase x, (d - b₁ x 1 : Fin r →₀ ℕ) i =
        ∑ i ∈ univ.erase x, d i := by
      apply sC rfl
      intro i hi
      simp [(mem_erase.1 hi).1.symm]
    rw [h0, Finsupp.tsub_apply, single_eq_same]
    omega
  have hz : (∀ i ∈ s, (d - b₁ x 1 : Fin r →₀ ℕ) i = 0) ↔ ∀ i ∈ s, d i = 0 := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [show x ≠ i from λ he ↦ hx (he.symm ▸ hi)]
  rw [if_pos (Finsupp.mem_support_iff.2 hd)]
  cases m with
  | zero =>
    have hne : (∑ i, d i) ≠ 0 := by omega
    simp [dn, hne]
  | succ m =>
    have he : (∑ i, (d - b₁ x 1 : Fin r →₀ ℕ) i) = m ↔ (∑ i, d i) = m+1 := by omega
    simp [dn, hd]
    simp only [hs m (d - b₁ x 1), hz, he, sub_self]

-- Eliminating x replaces h_m by h_m - x h_(m-1). Keep the coefficients of
-- these column operations independent of the row exponent m.
lemma eV (s : FS (Fin r)) :
    ∃ h, dV s h ∧ ∀ k, k + s.card < r → ∃ c : Fin r → PL (Fin r),
      ∀ m, dn h k m = ∑ i, c i * dn (H (Fin r)) (Dl i) m := by
  induction s using sI with
  | empty =>
    refine ⟨H (Fin r), ?_, ?_⟩
    · intro m d
      simpa [xp] using (cH (n := m) (eA d))
    intro k hk
    let j : Fin r := ⟨r-1-k, by omega⟩
    have hj : Dl j = k := by simp only [Dl,j]; omega
    refine ⟨λ i ↦ if i = j then 1 else 0, λ m ↦ ?_⟩
    simp [ite_mul, hj]
  | insert x s hx ih =>
    have ⟨h,hs,ht⟩ := ih
    refine ⟨_, rV hs x hx, ?_⟩
    intro k hk
    rw [card_insert_of_notMem hx] at hk
    have ⟨c,hc⟩ := ht k (by omega)
    have ⟨b,hb⟩ := ht (k+1) (by omega)
    refine ⟨λ i ↦ c i - X x * b i, λ m ↦ ?_⟩
    simp only [sub_mul, mA, sum_sub_distrib, ← mS, ← hc, ← hb]
    by_cases h1 : k ≤ m
    · by_cases h2 : k+1 ≤ m
      · simp [dn,h1,h2,show 1 ≤ m-k by omega, Nat.sub_sub, mC]
      · have : k = m := by omega
        subst k
        simp [dn]
    · simp [dn, h1, show ¬ k+1 ≤ m by omega]

lemma pR (x : Fin r) : ∃ c : Fin r → PL (Fin r),
    ∀ m, (X x : PL (Fin r)) ^ m = ∑ i, c i * dn (H (Fin r)) (Dl i) m := by
  have ⟨h,hs,ht⟩ := eV (univ.erase x)
  have ⟨c,hc⟩ := ht 0 (by rw [card_erase_of_mem (inU x),card_univ,cF]; have := x.isLt; omega)
  refine ⟨c, λ m ↦ ?_⟩
  rw [← hc, dn, if_pos (Nat.zero_le m), Nat.sub_zero]
  apply MvPolynomial.ext
  intro d
  rw [coeff_X_pow, hs]
  suffices he : b₁ x m = d ↔
      (∑ i, d i) = m ∧ ∀ i ∈ univ.erase x, d i = 0 by simp only [he]
  constructor
  · rintro rfl
    simp [single_apply]
    grind
  · rintro ⟨hd,hz⟩
    have h0 : ∑ i ∈ univ.erase x, d i = 0 := sum_eq_zero hz
    rw [← sEA _ _ (inU x), h0, zero_add] at hd
    ext i
    by_cases hix : i = x
    · simp [hix, hd]
    simp [Ne.symm hix, hz i (by simp [hix])]

lemma dA : StrictAnti (@Dl r) := by
  intro i j hij
  unfold Dl
  omega

lemma jE {R : Type} [CommRing R] (h : ℕ → R) (hh : h 0 = 1) :
    jt h (@Dl r) = 1 := by
  let M : Matrix (Fin r) (Fin r) R :=
    λ i j ↦ if Dl i ≤ Dl j then h (Dl j - Dl i) else 0
  have ht : M.IsLowerTriangular := by
    intro i j hij
    exact if_neg (not_le.2 (dA hij))
  exact (det_of_isLowerTriangular M ht).trans (by simp [M,hh])

lemma bA (a : Vc r) : jt (H (Fin r)) a * atL Dl = atL a := by
  choose c hc using (@pR r)
  let B : Matrix (Fin r) (Fin r) (PL (Fin r)) := λ i j ↦ c j i
  have hb (b : Vc r) : jt (H (Fin r)) b * B.det = atL b := by
    let A : Matrix (Fin r) (Fin r) (PL (Fin r)) :=
      λ i j ↦ dn (H (Fin r)) (Dl i) (b j)
    change A.det * B.det = _
    rw [← det_transpose A, ← det_mul]
    apply apE det
    apply mE
    intro i j
    rw [mM]
    change (∑ l, dn (H (Fin r)) (Dl l) (b i) * c j l) = X j ^ b i
    simpa only [mC] using (hc j (b i)).symm
  have hz : H (Fin r) 0 = 1 := by
    apply MvPolynomial.ext
    intro d
    rw [show d = xp (eA d) by simp [xp], cH, coeff_one]
    simp [xp, Finsupp.ext_iff]
    simp only [eq_comm (a := (0 : ℕ))]
  rw [← hb Dl, jE _ hz, one_mul, hb]

lemma aC {a b : Vc r} (ha : StrictAnti a) (hb : StrictAnti b) :
    coeff (xp b) (atL a) = if a = b then 1 else 0 := by
  rw [aX, coS, sOne (1 : Sn r)]
  · simp [coM, xp]
  · intro s _ hs
    have hne : a ∘ s ≠ b := by
      rintro rfl
      have ht : StrictMono s := λ _ _ h ↦ ha.lt_iff_gt.1 (hb h)
      exact hs (pE (congrFun ht.eq_id))
    rw [coC, coM]
    simp [xp, hne]
  · simp

lemma cP (a : Vc r) (ha : ∑ i, a i = n + ∑ i : Fin r, Dl i) :
    av (λ w : Sn n => C (chi a w) * pt (Fin r) w) = jt (H (Fin r)) a := by
  exact fr (F := λ {_} w ↦ pt (Fin r) w) (@paint_mult (Fin r) _ _) a ha

lemma ort {a b : Vc r} (ha : StrictAnti a) (hb : StrictAnti b)
    (ht : ∑ i, a i = n + ∑ i : Fin r, Dl i) :
    (n ! : ℚ)⁻¹ * ∑ w : Sn n, chi a w * chi b w = if a = b then 1 else 0 := by
  rw [← aC ha hb, ← bA, ← cP a ht]
  simp only [av, mA, sM, coC, coS, chi]

lemma pA (a : Vc r) (ha : StrictAnti a) :
    0 < eval (λ i : Fin r => (1/2 : ℚ) ^ i.1) (atL a) := by
  let v (i : Fin r) := (1/2 : ℚ) ^ a i
  have hm : StrictMono v := by
    intro i j h
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (ha h)
  have he : eval (λ i : Fin r => (1/2 : ℚ) ^ i.1) (atL a) = (vandermonde v).det := by
    unfold atL
    rw [RingHom.map_det]
    apply apE det
    apply mE
    intro i j
    simp [vandermonde_apply, v, ← pow_mul, mC]
  rw [he, det_vandermonde]
  exact prod_pos λ i _ ↦ prod_pos λ j hj ↦ sub_pos.2 (hm (mem_Ioi.1 hj))

-- At a geometric progression both alternants are positive Vandermonde determinants.
-- This fixes the sign of the virtual character.
lemma positive_pair {a : Vc r} (ha : StrictAnti a)
    (ht : ∑ i, a i = n + ∑ i : Fin r, Dl i) :
    ∃ d : Vc r, 0 < (n ! : ℚ)⁻¹ * ∑ w : Sn n, chi a w * fx d w := by
  let f := jt (H (Fin r)) a
  let t := λ i : Fin r => (1/2 : ℚ) ^ i.1
  have hp : 0 < eval t f := by
    refine pos_of_mul_pos_left ?_ (pA (@Dl r) dA).le
    rw [← mapM]
    unfold f
    rw [bA]
    exact pA a ha
  have hp' : ∃ x, 0 < coeff x f := by
    by_contra! hn
    apply hp.not_ge
    rw [eval_eq]
    apply Finset.sum_nonpos
    intro x _
    exact mul_nonpos_of_nonpos_of_nonneg (hn x)
      (Finset.prod_nonneg λ i _ ↦ pow_nonneg (by dsimp [t]; positivity) _)
  have ⟨x,hx⟩ := hp'
  refine ⟨eA x, ?_⟩
  have hh : 0 < coeff (xp (eA x)) f := by simpa [xp]
  unfold f at hh
  rw [← cP a ht] at hh
  simpa only [av, coC, coS, cf] using hh

def jtMat (f : Vc r) : Matrix (Fin r) (Fin r) OMA.S_mo_479341.Sym :=
  of λ i j ↦ if i.1 ≤ f i + j.1 then complete (f i + j.1 - i.1) else 0

lemma jQ (f : Vc r) :
    jt complete (λ j ↦ f j + Dl j) = (jtMat f).det := by
  unfold jt
  rw [← det_transpose (jtMat f)]
  apply apE det
  apply mE
  intro i j
  simp only [oA, transpose_apply, jtMat, Dl]
  have he : r - 1 - i.1 ≤ f j + (r - 1 - j.1) ↔ j.1 ≤ f j + i.1 := by omega
  have ht : f j + (r - 1 - j.1) - (r - 1 - i.1) = f j + i.1 - j.1 := by omega
  simp only [he, ht]

lemma cZ : complete 0 = 1 := by
  simp [complete]

lemma tO (f : Vc (r+1)) (h : f (Fin.last r) = 0) :
    (jtMat f).det = (jtMat (λ i : Fin r => f i.castSucc)).det := by
  rw [det_succ_row _ (Fin.last r), sOne (Fin.last r)]
  · rw [pow_add, ← mul_pow]
    simp [jtMat, h, cZ, Fin.succAbove_last, submatrix]
  · intro j _ hj
    have lt : j.1 < r := by
      have := Fin.val_ne_of_ne hj
      simp at this
      omega
    simp [jtMat, h, lt.not_ge]
  · simp

section
open List
lemma tm (l : List ℕ) (f : Vc r) (k : ℕ)
    (hf : ofFn f = l ++ replicate k 0) :
    (jtMat f).det = schur l := by
  induction k generalizing r with
  | zero =>
    simp at hf
    have ht : r = l.length := by simpa using apE length hf
    subst r
    have he : f = l.get := ofFn_injective (hf.trans (ofFn_get l).symm)
    rw [he]
    rfl
  | succ k ih =>
    cases r with
    | zero => have hh := apE length hf; simp at hh
    | succ r =>
      rw [ofFn_succ', concat_eq_append, replicate_succ', ← append_assoc] at hf
      have ⟨h1,h2⟩ := append_inj hf (by
        have := apE length hf
        simp only [length_append, length_singleton] at this ⊢
        omega)
      rw [tO f (singleton_inj.1 h2)]
      exact ih _ h1

abbrev Pt (n : ℕ) := Nat.Partition n

section
variable (p : Pt n)
def rs := p.parts.sort (· ≥ ·)

lemma rG :
    (rs p).Pairwise (· ≥ ·) ∧ ∀ k ∈ rs p, 0 < k :=
  ⟨Multiset.pairwise_sort _ _, λ _ h ↦ p.parts_pos (by simpa [rs] using h)⟩

lemma rS : (rs p).sum = n := by
  rw [← Multiset.sum_coe, rs, Multiset.sort_eq, p.parts_sum]

lemma pd : ∃ f : Vc n,
    ofFn f = rs p ++ replicate (n - (rs p).length) 0 := by
  have hl : (rs p).length ≤ n := by
    conv_rhs => rw [← rS p]
    have aux (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) : l.length ≤ l.sum := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.forall_mem_cons] at hl
        simp only [length_cons, List.sum_cons]
        have := ih hl.2
        omega
    exact aux _ (rG p).2
  have aux (l : List ℕ) (h : l.length = n) : ∃ f : Vc n, ofFn f = l := by
    subst n
    exact ⟨l.get, ofFn_get _⟩
  exact aux _ (by simp [Nat.add_sub_of_le hl])

def pD := (pd p).choose
def sh : Vc n := λ i ↦ pD p i + Dl i
def ch (w : Sn n) := chi (sh p) w

lemma shS : ∑ i, sh p i = n + ∑ i : Fin n, Dl i := by
  simp only [sh, sD]
  rw [← sum_ofFn, pD, (pd p).choose_spec]
  simp [rS]

lemma shA : StrictAnti (sh p) := by
  have hh : (ofFn (pD p)).Pairwise (· ≥ ·) := by
    rw [pD, (pd p).choose_spec, pairwise_append]
    refine ⟨(rG p).1, ?_, ?_⟩
    · exact pairwise_replicate.2 (.inr le_rfl)
    intro a _ b hb
    have := eq_of_mem_replicate hb
    omega
  intro i j hij
  have hl := pairwise_iff_getElem.1 hh i.1 j.1 (by simp) (by simp) hij
  simp only [List.getElem_ofFn, Fin.eta] at hl
  exact Nat.add_lt_add_of_le_of_lt hl (dA hij)

end

lemma shI : Function.Injective (@sh n) := by
  intro p q h
  have he : pD p = pD q := funext λ i ↦ Nat.add_right_cancel (congrFun h i)
  have hr (p : Pt n) : (ofFn (pD p)).filter (· ≠ 0) = rs p := by
    rw [pD, (pd p).choose_spec, filter_append,
      List.filter_eq_self.2 (λ x hx ↦ by simpa using ((rG p).2 x hx).ne')]
    simp
  have heq : rs p = rs q := by rw [← hr, ← hr q, he]
  apply Nat.Partition.ext
  simpa [rs] using apE (λ l : List ℕ => (l : Multiset ℕ)) heq

end

lemma sF (p : Pt n) :
    av (λ w : Sn n => C (ch p w) * pw w) = schur (rs p) := by
  rw [show av (λ w : Sn n => C (ch p w) * pw w) =
    jt (λ m ↦ av (λ w : Sn m => pw w)) (sh p) from
      fr (F := @pw) (@pwM) _ (shS p)]
  simp_rw [aP]
  unfold sh
  rw [jQ]
  exact tm _ _ _ (pd p).choose_spec

def kd (w : Sn n) : Pt n :=
  ⟨w.partition.parts, w.partition.parts_pos, w.partition.parts_sum.trans (cF n)⟩

lemma kE {w v : Sn n} : kd w = kd v ↔ IsConj w v := by
  rw [partition_eq_of_isConj, Nat.Partition.ext_iff, Nat.Partition.ext_iff]
  rfl

lemma iJ (w : Sn n) : IsConj w w⁻¹ :=
  isConj_iff_cycleType_eq.2 (cycleType_inv w).symm

open Subrepresentation renaming toRepresentation → sR
open Representation renaming character → χ
section Rep

open Representation Module

variable {V : Type} [AG V] [Module ℂ V] [FD ℂ V]

def cR (n : ℕ) (d : I → ℕ) : Representation ℂ (Sn n) (Cl n d → ℂ) where
  toFun w :=
    { toFun := λ g c ↦ g ⟨λ x ↦ c.1 (w x), (hC c.1 w).trans c.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by ext; rfl
  map_mul' := by intros; rfl

lemma fxCh (w : Sn n) (d : I → ℕ) :
    (fx d w : ℂ) = (χ (cR n d)) w := by
  unfold fx χ
  rw [LinearMap.trace_eq_matrix_trace _ (Pi.basisFun ℂ (Cl n d))]
  simp only [Matrix.trace, diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    Pi.basisFun_apply, Rat.cast_sum]
  apply sC rfl
  intro c _
  let y : Cl n d := ⟨λ x ↦ c.1 (w x), (hC c.1 w).trans c.2⟩
  have he : y = c ↔ rn c c w := Subtype.ext_iff.trans funext_iff
  change (↑(if rn c c w then (1 : ℚ) else 0) : ℂ) = (Pi.single c 1 : Cl n d → ℂ) y
  rw [Pi.single_apply]
  by_cases ht : rn c c w <;> simp [he, ht]

omit [FD ℂ V] in
lemma chSame (ρ : Representation ℂ (Sn n) V) {g h : Sn n} (he : IsConj g h) :
    χ ρ g = χ ρ h := by
  obtain ⟨k,rfl⟩ := isConj_iff.1 he
  exact (ρ.char_conj g k).symm

lemma fS (d : I → ℕ) {w v : Sn n} (h : IsConj w v) : fx d w = fx d v := by
  apply injQ (α := ℂ)
  rw [fxCh, fxCh]
  exact chSame _ h

lemma chS (p : Pt n) {w v : Sn n} (h : IsConj w v) : ch p w = ch p v := by
  unfold ch
  rw [χX, χX]
  simp_rw [λ d : Vc n => fS d h]

end Rep

lemma orT (p q : Pt n) :
    (n ! : ℚ)⁻¹ * ∑ w : Sn n, ch p w * ch q w = if p = q then 1 else 0 := by
  unfold ch
  rw [ort (shA p) (shA q) (shS p)]
  by_cases h : p = q <;> simp [shI.eq_iff, h]

def piK (p : Pt n) : Sn n := by
  exact if h : ∃ w, kd w = p then h.choose else 1

lemma pk (w : Sn n) : IsConj (piK (kd w)) w := by
  rw [← kE, piK, dif_pos (show ∃ v, kd v = kd w from ⟨w,rfl⟩)]
  exact Classical.choose_spec (show ∃ v, kd v = kd w from ⟨w,rfl⟩)

def tb (n : ℕ) : Matrix (Pt n) (Pt n) ℚ :=
  of λ p q ↦ ch p (piK q)

def dT (n : ℕ) : Matrix (Pt n) (Pt n) ℚ := by
  exact of λ q p ↦
    (n ! : ℚ)⁻¹ * ∑ w : Sn n, if kd w = q then ch p w else 0

-- Extend class functions to the partition index set. A one-sided inverse for
-- the square χ table suffices even without choosing canonical cycles.
lemma tI (n : ℕ) : dT n * tb n = 1 := by
  apply mul_eq_one_comm.1
  apply mE
  intro p q
  rw [mM, Matrix.one_apply, ← orT]
  simp only [tb, dT, oA]
  simp only [mS, mul_ite, mul_zero]
  rw [sW]
  simp [λ w : Sn n => chS p (pk w), mLC]

lemma ex {R : Type} [CommRing R] [Algebra ℚ R] (f : Sn n → R)
    (hc : ∀ {w v}, IsConj w v → f w = f v) (g : Sn n) :
    f g = ∑ p : Pt n, algebraMap ℚ R (ch p g) *
      (algebraMap ℚ R (n ! : ℚ)⁻¹ *
        ∑ w : Sn n, algebraMap ℚ R (ch p w) * f w) := by
  let A := algebraMap ℚ R
  calc
    f g = ∑ i : Pt n, A ((dT n * tb n) i (kd g)) * f (piK i) := by
      rw [tI]
      simp [Matrix.one_apply, apply_ite A, hc (pk g)]
    _ = _ := by
      simp only [mM, map_sum, sM]
      rw [sW]
      apply sC rfl
      intro p _
      simp only [dT, tb, oA, chS p (pk g), mapM, map_sum,
        sM, mS]
      rw [sW]
      simp [apply_ite A, ite_mul, hc (pk _), A, mC, mLC]

section Characters

open Representation Module

variable {V : Type} [AG V] [Module ℂ V] [FD ℂ V]
  (ρ : Representation ℂ (Sn n) V)

def iC (p : Pt n) (f : Sn n → ℂ) : ℂ :=
  (n ! : ℂ)⁻¹ * ∑ w : Sn n, (ch p w : ℂ) * f w

lemma gC : nCd (Sn n) = n ! := by
  simp [Nat.card_eq_fintype_card, Sn, card_perm]

lemma cI (d : Vc n) :
    (n ! : ℂ)⁻¹ * ∑ w : Sn n, (fx d w : ℂ) * χ ρ w =
      (finrank ℂ (IntertwiningMap ρ (cR n d)) : ℂ) := by
  let _ := invertibleOfNonzero (show (nCd (Sn n) : ℂ) ≠ 0 by
    rw [gC]
    exact_mod_cast factNZ n)
  have h := card_inv_mul_sum_char_mul_char_eq_finrank ρ (cR n d)
  rw [gC] at h
  simp_rw [λ g : Sn n => (chSame ρ (iJ g)).symm] at h
  simp_rw [fxCh]
  exact h

lemma iM (p : Pt n) : ∃ z : ℤ, iC p (χ ρ) = (z : ℂ) := by
  let a := sh p
  let m (s : Sn n) := if zD s ≤ a then finrank ℂ
    (IntertwiningMap ρ (cR n (a - zD s))) else 0
  refine ⟨∑ s : Sn n, (s.sign : ℤ) * (m s : ℤ), ?_⟩
  unfold iC ch
  simp only [χX, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, sM, mA,
    Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [sW, mS]
  apply sC rfl
  intro s _
  rw [← mS, mLC]
  by_cases hs : zD s ≤ a
  · simp only [m, if_pos hs, show sh p = a from rfl, cI]
  · simp [m, show sh p = a from rfl, hs]

omit [FD ℂ V] in
lemma dc (w : Sn n) :
    χ ρ w = ∑ p : Pt n, (ch p w : ℂ) * iC p (χ ρ) := by
  have hc (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) q
  simpa only [hc, Rat.cast_inv, Rat.cast_natCast, iC] using
    ex (χ ρ) (λ h ↦ chSame ρ h) w

lemma cQ [ρ.IsIrreducible] :
    (n ! : ℂ)⁻¹ * ∑ w, χ ρ w * χ ρ w = 1 := by
  let _ := invertibleOfNonzero (show (nCd (Sn n) : ℂ) ≠ 0 by
    rw [gC]
    exact_mod_cast factNZ n)
  have h := char_orthonormal ρ ρ
  rw [gC, if_pos (show Nonempty (Representation.Equiv ρ ρ) from
    ⟨Representation.Equiv.refl ρ⟩)] at h
  simp_rw [λ g : Sn n => (chSame ρ (iJ g)).symm] at h
  simpa using h

lemma pv [ρ.IsIrreducible] :
    ∑ p : Pt n, iC p (χ ρ) ^ 2 = 1 := by
  rw [← cQ ρ]
  conv_rhs =>
    enter [2, 2, w, 1]
    rw [dc ρ w]
  simp only [sM, mul_right_comm _ (iC _ _) _]
  rw [sW, mS]
  apply sC rfl
  intro p _
  rw [← sM, ← mA, sq]
  rfl

-- Integral multiplicities with sum of squares one have a single nonzero entry.
lemma idy [ρ.IsIrreducible] (p : Pt n) (hp : 0 < (iC p (χ ρ)).re) :
    ∀ w, χ ρ w = (ch p w : ℂ) := by
  choose z hz using iM ρ
  have he : ∑ i, (z i)^2 = 1 := by
    have h := pv ρ
    simp_rw [hz] at h
    exact_mod_cast h
  rw [hz] at hp
  have hz0 : 0 < z p := by simpa using hp
  have h1 : z p ^ 2 ≤ 1 := (single_le_sum (f := λ i ↦ z i ^ 2)
    (λ i _ ↦ sq_nonneg _) (inU p)).trans_eq he
  have ep : z p = 1 := by nlinarith
  have h0 : ∑ i ∈ univ.erase p, z i ^ 2 = 0 := by
    rw [← sEA _ _ (inU p), ep] at he
    linarith
  intro w
  rw [dc ρ w, sOne p]
  · simp [hz, ep]
  · intro i _ hi
    have H0 := (sum_eq_zero_iff_of_nonneg (λ i _ ↦ sq_nonneg (z i))).mp h0 i
      (mem_erase.2 ⟨hi,inU _⟩)
    have hi0 : z i = 0 := by nlinarith
    simp [hz, hi0]
  · simp

lemma sc {U W : Subrepresentation ρ} (h : IsCompl U W) (g : Sn n) :
    χ ρ g = (χ (sR U)) g + (χ (sR W)) g := by
  have he : IsCompl U.toSubmodule W.toSubmodule := by
    constructor
    · exact disjoint_iff.2 (apE sMod h.inf_eq_bot)
    · exact codisjoint_iff.2 (apE sMod h.sup_eq_top)
  let e := U.toSubmodule.prodEquivOfIsCompl W.toSubmodule he
  let F := ((sR U) g).prodMap ((sR W) g)
  have hf : e.conj F = ρ g := by
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    exact (map_add (ρ g) u.1 w.1).symm
  unfold χ
  rw [← hf, LinearMap.trace_conj', LinearMap.trace_prodMap']

lemma fI {V : Type} [AG V] [Module ℂ V] [FD ℂ V]
    (ρ : Representation ℂ (Sn n) V) (p : Pt n) (hp : 0 < (iC p (χ ρ)).re) :
    ∃ (D : Type) (_ : AG D) (_ : Module ℂ D) (_ : FD ℂ D)
      (σ : Representation ℂ (Sn n) D), σ.IsIrreducible ∧
      0 < (iC p (χ σ)).re := by
  by_cases hr : ρ.IsIrreducible
  · exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hr, hp⟩
  have hn : Nontrivial V := by
    by_contra! h
    have he (w : Sn n) : χ ρ w = 0 := by
      unfold χ
      rw [Subsingleton.elim (ρ w) 0, map_zero]
    simp [iC, he] at hp
  have hsub : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, λ h ↦ ?_⟩
    exact bot_ne_top (α := Submodule ℂ V) (apE sMod h)
  rw [Representation.IsIrreducible, isSimpleOrder_iff, and_iff_right hsub] at hr
  push Not at hr
  have ⟨U,hU,hU'⟩ := hr
  have ⟨W,hW⟩ := exists_isCompl U
  have hw' : W ≠ ⊤ := by
    intro hw
    apply hU
    simpa [hw] using hW.inf_eq_bot
  have hs : iC p (χ ρ) =
      iC p (χ (sR U)) + iC p (χ (sR W)) := by
    simp only [iC, sc ρ hW, mul_add, sD]
  rw [hs, Complex.add_re] at hp
  rcases lt_or_ge 0 (iC p (χ (sR U))).re with hu|hu
  · exact fI (sR U) p hu
  · exact fI (sR W) p (by linarith)
termination_by finrank ℂ V
decreasing_by
  · exact Submodule.finrank_lt (λ h ↦ hU' (sInj h))
  · exact Submodule.finrank_lt (λ h ↦ hw' (sInj h))

lemma ac (p : Pt n) :
    ∃ (D : Type) (_ : AG D) (_ : Module ℂ D) (_ : FD ℂ D)
      (σ : Representation ℂ (Sn n) D), σ.IsIrreducible ∧
      ∀ w, (χ σ) w = (ch p w : ℂ) := by
  have ⟨d,hd⟩ := positive_pair (shA p) (shS p)
  have hp : 0 < (iC p (χ (cR n d))).re := by
    have he : iC p (χ (cR n d)) =
        (((n ! : ℚ)⁻¹ * ∑ w : Sn n, chi (sh p) w * fx d w : ℚ) : ℂ) := by
      simp [iC, ch, fxCh]
    rw [he]
    rw [Complex.ratCast_re]
    exact_mod_cast hd
  have ⟨D,ga,mo,fd,σ,hs,ht⟩ := fI (cR n d) p hp
  exact ⟨D,ga,mo,fd,σ,hs,idy σ p ht⟩

-- Schur's lemma makes convolution by the character scalar on its representation.
lemma sK [ρ.IsIrreducible] :
    ∃ a : ℂ, ∀ x, ∑ g, χ ρ g * (χ ρ) (g*x) = a * χ ρ x := by
  let T := ∑ g : Sn n, χ ρ g • ρ g
  have hT (x : Sn n) : T * ρ x = ρ x * T := by
    unfold T
    rw [sM, mS]
    apply sE (MulAut.conj x⁻¹).toEquiv
    intro g
    change _ = ρ x * ((χ ρ) (x⁻¹ * g * (x⁻¹)⁻¹) • ρ (x⁻¹ * g * (x⁻¹)⁻¹))
    rw [char_conj, smul_mul_assoc, mul_smul_comm, ← mapM, ← mapM]
    group
  let E : IntertwiningMap ρ ρ := ⟨T,hT⟩
  have ⟨a,ha⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).surjective E
  have he : T = a • (1 : Module.End ℂ V) :=
    apE (λ f : IntertwiningMap ρ ρ => f.toLinearMap) ha.symm
  refine ⟨a, λ x ↦ ?_⟩
  have ht := apE (λ A : Module.End ℂ V => LinearMap.trace ℂ V (A * ρ x)) he
  simpa only [T, sM, smul_mul_assoc, map_sum, map_smul, one_mul, smul_eq_mul,
    χ, mapM] using ht

end Characters

lemma cv (p : Pt n) :
    ∃ a : ℚ, 0 < a ∧ ∀ x, ∑ g, ch p g * ch p (g*x) = a * ch p x := by
  have ⟨D,ga,mo,fd,ρ,hr,hρ⟩ := ac p
  have ⟨b,hb⟩ := sK ρ
  simp_rw [hρ] at hb
  have he (x : Sn n) :
      ((∑ g, ch p g * ch p (g*x) : ℚ) : ℂ) = b * (ch p x : ℂ) := by
    simpa using hb x
  have hpos : 0 < ch p 1 := by
    have hd := hρ 1
    rw [Representation.char_one] at hd
    have hf : 0 < dimV ℂ D := by
      by_contra! h
      have hz : dimV ℂ D = 0 := Nat.eq_zero_of_le_zero h
      have : Subsingleton D := Module.finrank_zero_iff.1 hz
      have h0 (w : Sn n) : ch p w = 0 := by
        apply injQ (α := ℂ)
        rw [← hρ, χ, Subsingleton.elim (ρ w) 0, map_zero, Rat.cast_zero]
      have ht := orT p p
      simp [h0] at ht
    have heq : (dimV ℂ D : ℚ) = ch p 1 := by exact_mod_cast hd
    rw [← heq]
    positivity
  have h1 : ∑ g, ch p g * ch p (g*1) = (n ! : ℚ) := by
    have ht := orT p p
    rw [if_pos rfl, inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast factNZ n), mul_one] at ht
    simpa using ht
  have he1 := he 1
  rw [h1] at he1
  refine ⟨(n ! : ℚ) / ch p 1, div_pos (by exact_mod_cast Nat.factorial_pos n) hpos, λ x ↦ ?_⟩
  apply injQ (α := ℂ)
  rw [he, Rat.cast_mul, Rat.cast_div, he1, mul_div_cancel_right₀ _ (by exact_mod_cast hpos.ne')]

-- After multiplication by a positive scalar the entry sum is a sum of squares.
lemma gr (p : Pt n) {A : Type} [FT A] (f : A → Sn n) :
    0 ≤ ∑ i, ∑ j, ch p ((f i)⁻¹ * f j) := by
  have ⟨a,ha,he⟩ := cv p
  have h (i j : A) :
      a * ch p ((f i)⁻¹ * f j) = ∑ g, ch p (g * f i) * ch p (g * f j) := by
    rw [← he]
    symm
    apply sE (Equiv.mulRight (f i))
    intro g
    simp [mA]
  apply nonneg_of_mul_nonneg_right _ ha
  simp_rw [mS, h]
  have hs (i : A) : (∑ j, ∑ g, ch p (g * f i) * ch p (g * f j)) =
      ∑ g, ∑ j, ch p (g * f i) * ch p (g * f j) := sW
  simp_rw [hs]
  rw [sW]
  refine sum_nonneg λ g _ ↦ ?_
  rw [← Finset.sum_mul_sum]
  exact mul_self_nonneg _

lemma pX (w : Sn n) :
    pw w = ∑ p : Pt n, C (ch p w) * schur (rs p) := by
  have hc {v t : Sn n} (he : IsConj v t) : pw v = pw t := by
    unfold pw
    rw [partition_eq_of_isConj.1 he]
  rw [ex pw hc w]
  simp_rw [← MvPolynomial.C_eq_algebraMap, ← sF, av]

lemma sX (n : ℕ) :
    (∑ u : Mt n, ∑ v : Mt n, meander n u v) =
    ∑ p : Pt n, C (∑ u : Mt n, ∑ v : Mt n, ch p ((pm u)⁻¹ * pm v)) *
      schur (rs p) := by
  simp_rw [eP, pX]
  have hs (u : Mt n) :
      (∑ v : Mt n, ∑ p : Pt n, C (ch p ((pm u)⁻¹ * pm v)) * schur (rs p)) =
       ∑ p : Pt n, ∑ v : Mt n, C (ch p ((pm u)⁻¹ * pm v)) * schur (rs p) := sW
  simp_rw [hs]
  rw [sW]
  simp only [map_sum, sM]

end Md

open Md

theorem OMA.solution : OMA.R_mo_479341_R1.H2 := by
  intro n
  let term : Pt n → ℚ × List ℕ := λ p ↦
    (∑ u : Mt n, ∑ v : Mt n, ch p ((pm u)⁻¹ * pm v), rs p)
  refine ⟨(univ : FS (Pt n)).toList.map term, ?_, ?_⟩
  · intro t ht
    obtain ⟨p,_,rfl⟩ := List.mem_map.1 ht
    exact ⟨gr p pm, rG p⟩
  · rw [List.map_map, Finset.sum_map_toList]
    exact sX n
