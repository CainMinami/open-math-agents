import FormalConjectures.GreensOpenProblems.«36»

/-! Ordered finite seeds, weighted antichains, and a mixed-modulus example. -/
-- Reduction Green36.green_36.variants.cks05.R3 of Green's Open Problem 36 — cks05
-- Credit: @SirMacke
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Green36_green_36_variants_cks05_R3

open Filter Finset
open scoped Pointwise Classical

/-- Only one finite seed is needed at any precision. The disjointness
    test is directed, and we ask only for a geometric mean over the labels. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 2/11 →
    ∃ (n : ℕ) (_ : 2 ≤ n) (H : Type) (_ : AddCommGroup H) (_ : Finite H)
      (A B : Fin n → Finset H),
      (Nat.card H : ℝ) < (n : ℝ) ^ (2 + ε) ∧
      ((n : ℝ) ^ (2 - ε)) ^ n ≤ ∏ i, (((A i).card : ℝ) * (B i).card) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k)

/-- There is a large antichain of words each achieving at least
    the geometric mean weight per letter. -/
def H2 : Prop :=
  ∀ n d : ℕ, 2 ≤ n → ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
    ∀ h : ℝ, 0 < h → h^n ≤ ∏ i, w i →
    ∃ S : Finset (Fin d → Fin n),
      n^d ≤ n * (d*n+1) * S.card ∧
      (∀ x ∈ S, h^d ≤ ∏ j, w (x j)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ j, x j < y j

/-- A cyclic relabelling of any word attains the mean. Sorting the
    resulting words by total rank loses only a linear factor. -/
lemma weighted_antichain : H2 := by
  intro n d hn w hw h hh hprod
  have : NeZero n := ⟨by omega⟩
  let G := univ.filter (fun x : Fin d → Fin n => h^d ≤ ∏ j, w (x j))
  have shift : ∀ x : Fin d → Fin n, ∃ a : Fin n, (fun j => x j + a) ∈ G := by
    intro x
    by_contra! hbad
    have hlt : ∀ a : Fin n, ∏ j, w (x j + a) < h^d := by
      intro a
      exact lt_of_not_ge (fun he => hbad a (mem_filter.mpr ⟨mem_univ _,he⟩))
    have hstrict : (∏ a : Fin n, ∏ j, w (x j + a)) < ∏ _a : Fin n, h^d :=
      prod_lt_prod_of_nonempty (fun _ _ => prod_pos (fun _ _ => hw _))
        (fun a _ => hlt a) univ_nonempty
    rw [Finset.prod_comm] at hstrict
    have hp : ∀ j, (∏ a : Fin n, w (x j + a)) = ∏ a, w a :=
      fun j => Equiv.prod_comp (Equiv.addLeft (x j)) w
    simp only [hp,prod_const,card_univ,Fintype.card_fin] at hstrict
    rw [← pow_mul, Nat.mul_comm d n, pow_mul] at hstrict
    exact hstrict.not_ge (pow_le_pow_left₀ (by positivity) hprod d)
  choose a ha using shift
  have hnum : n^d ≤ n * G.card := by
    let f := fun x : Fin d → Fin n => (a x, fun j => x j + a x)
    have hmap : Set.MapsTo f (univ : Finset (Fin d → Fin n)) ↑((univ : Finset (Fin n)) ×ˢ G : Finset (Fin n × (Fin d → Fin n))) :=
      fun x _ => mem_product.mpr ⟨mem_univ _,ha x⟩
    have hi : Function.Injective f := by
      intro x y he
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      funext j
      have h3 := congrFun h2 j
      change x j + a x = y j + a y at h3
      rw [h1] at h3
      exact add_right_cancel h3
    simpa [Fintype.card_fun] using card_le_card_of_injOn (s := univ) (t := (univ : Finset (Fin n)) ×ˢ G) f hmap hi.injOn
  let r := fun x : Fin d → Fin n => ∑ j, (x j).val
  have hr : ∀ x ∈ G, r x ∈ range (d*n+1) := by
    intro x _
    apply mem_range_succ_iff.mpr
    calc
      _ ≤ ∑ _j : Fin d, n := sum_le_sum fun j _ => (x j).isLt.le
      _ = _ := by simp
  obtain ⟨b,hb,hmax⟩ := exists_max_image (range (d*n+1))
    (fun b => (G.filter (fun x => r x = b)).card) (by simp)
  let S := G.filter (fun x => r x = b)
  have hc : G.card ≤ S.card * (d*n+1) := by
    simpa only [card_range] using
      card_le_mul_card_image_of_maps_to hr S.card hmax
  refine ⟨S,?_,fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2,?_⟩
  · exact hnum.trans ((Nat.mul_le_mul_left n hc).trans_eq (by ring))
  intro x hx y hy hne
  by_contra! h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have hlt : r y < r x := sum_lt_sum (fun i _ => (h i))
    ⟨j,mem_univ _,show (y j).val < (x j).val from lt_of_le_of_ne (h j) (fun he => hj (Fin.ext he.symm))⟩
  exact hlt.ne ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)


lemma word_bound {n : ℕ} (hn : 2 ≤ n) {g r : ℝ} (hg : 0 ≤ g)
    (hr : 0 < r) (hlt : g < (n : ℝ)^r) (N : ℕ) :
    ∃ d : ℕ, ∀ m : ℕ, n^d ≤ n * (d*n+1) * m →
      N < m ∧ g^d ≤ (m : ℝ)^r := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn)
  obtain ⟨x,hx,hxn⟩ := exists_between (max_lt hn'
    ((Real.rpow_inv_lt_iff_of_pos hg (by positivity) hr).mpr hlt))
  have hx1 := (max_lt_iff.mp hx).1
  have hx0 : 0 < x := by linarith
  have hgr := (Real.rpow_inv_lt_iff_of_pos hg hx0.le hr).mp (max_lt_iff.mp hx).2
  have hr' : 1 < (n:ℝ)/x := (one_lt_div hx0).mpr hxn
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr').const_mul
    ((n:ℝ)*((n:ℝ)+1))
  rw [mul_zero] at hlim
  obtain ⟨d,h1,h2,h3⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (((tendsto_pow_atTop_atTop_of_one_lt hx1).eventually_gt_atTop (N:ℝ)).and
      (eventually_ge_atTop 1))).exists
  simp only [pow_one] at h1
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,div_pow,
    lt_div_iff₀ (by positivity)] at h1
  refine ⟨d,fun m hm => ?_⟩
  have hm' : (n:ℝ)^d ≤ (n:ℝ) * ((d:ℝ)*n+1)*m := by exact_mod_cast hm
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h3
  have hmul : (n:ℝ) * ((d:ℝ)*n+1) ≤ (n:ℝ)*((n:ℝ)+1)*d := by nlinarith
  have hxm : x^d < (m:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ (n:ℝ) * ((d:ℝ)*n+1) by positivity)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmul (by positivity)) (h1.trans_le hm')
  refine ⟨by exact_mod_cast h2.trans hxm, ?_⟩
  calc
    _ ≤ (x^r)^d := pow_le_pow_left₀ hg hgr.le _
    _ = (x^d)^r := by rw [← Real.rpow_mul_natCast hx0.le, mul_comm, Real.rpow_natCast_mul hx0.le]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hxm.le hr.le

lemma power_property {n d m : ℕ} {H : Type} [AddCommGroup H] (A B : Fin n → Finset H)
    (hdiag : ∀ i, (A i + B i).card = (A i).card * (B i).card)
    (hord : ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k))
    (v : Fin m → Fin d → Fin n) (hv : ∀ i k, i ≠ k → ∃ j, v i j < v k j) :
    Green36.SimultaneousDoubleProduct (fun i => Fintype.piFinset (fun j => A (v i j)))
      (fun i => Fintype.piFinset (fun j => B (v i j))) := by
  let : DecidableEq (Fin d → H) := Classical.decEq _
  constructor
  · intro i
    apply card_add_iff.mpr
    rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨a',b'⟩ ⟨ha',hb'⟩ he
    have hc : ∀ j, (a j,b j) = (a' j,b' j) := by
      intro j
      exact (card_add_iff.mp (hdiag (v i j)))
        (show (a j,b j) ∈ (A (v i j) ×ˢ B (v i j) : Set (H × H)) from
          ⟨Fintype.mem_piFinset.mp ha j,Fintype.mem_piFinset.mp hb j⟩)
        (show (a' j,b' j) ∈ (A (v i j) ×ˢ B (v i j) : Set (H × H)) from
          ⟨Fintype.mem_piFinset.mp ha' j,Fintype.mem_piFinset.mp hb' j⟩)
        (congrFun he j)
    exact Prod.ext (funext fun j => (Prod.mk.inj (hc j)).1)
      (funext fun j => (Prod.mk.inj (hc j)).2)
  · intro i j k hik
    obtain ⟨t,ht⟩ := hv i k hik
    apply disjoint_left.mpr
    intro x h1 h2
    have coord : ∀ a b, x ∈ Fintype.piFinset (fun l => A (v a l)) +
        Fintype.piFinset (fun l => B (v b l)) → x t ∈ A (v a t) + B (v b t) := by
      intro a b h
      obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp h
      exact add_mem_add (Fintype.mem_piFinset.mp hy t) (Fintype.mem_piFinset.mp hz t)
    exact disjoint_left.mp (hord _ (v j t) _ ht) (coord i j h1) (coord j k h2)


lemma amplify (hw : H2) {n : ℕ} (hn : 2 ≤ n) {H : Type} [AddCommGroup H] [Finite H]
    (A B : Fin n → Finset H) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 2)
    (hg : (Nat.card H : ℝ) < (n : ℝ) ^ (2 + ε))
    (hprod : ((n : ℝ) ^ (2 - ε)) ^ n ≤ ∏ i, (((A i).card : ℝ) * (B i).card))
    (hdiag : ∀ i, (A i + B i).card = (A i).card * (B i).card)
    (hord : ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k)) :
    ∃ᶠ m : ℕ in atTop,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (X Y : Fin m → Finset G),
        (m : ℝ) ^ (2 - ε) ≤ Nat.card G ∧ (Nat.card G : ℝ) ≤ (m : ℝ) ^ (2 + ε) ∧
        (∀ i, (m : ℝ) ^ (2 - ε) ≤ (X i).card * (Y i).card) ∧
        Green36.SimultaneousDoubleProduct X Y := by
  let w := fun i => ((A i).card : ℝ) * (B i).card
  let h := (n : ℝ) ^ (2 - ε)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hh : 0 < h := by unfold h; positivity
  have hwpos : ∀ i, 0 < w i := by
    have hp : 0 < ∏ i, w i := (pow_pos hh n).trans_le hprod
    intro i
    exact lt_of_le_of_ne (by unfold w; positivity)
      (Ne.symm (prod_ne_zero_iff.mp hp.ne' i (mem_univ i)))
  rw [frequently_atTop]
  intro N
  obtain ⟨d,hb⟩ := word_bound hn (Nat.cast_nonneg _) (by linarith : 0 < 2+ε) hg N
  obtain ⟨S,hS,hwt,hanti⟩ := hw n d hn w hwpos h hh hprod
  obtain ⟨hm,hgroup⟩ := hb _ hS
  have hs : S.card ≤ n^d := by simpa [Fintype.card_fun] using S.card_le_univ
  let e := S.equivFin.symm
  let v : Fin S.card → Fin d → Fin n := fun i => (e i).val
  have hv : ∀ i k, i ≠ k → ∃ j, v i j < v k j := by
    intro i k hik
    exact hanti _ (e i).property _ (e k).property
      (fun heq => hik (e.injective (Subtype.ext heq)))
  let X := fun i => Fintype.piFinset (fun j => A (v i j))
  let Y := fun i => Fintype.piFinset (fun j => B (v i j))
  have hxy : Green36.SimultaneousDoubleProduct X Y := power_property A B hdiag hord v hv
  have hsize : ∀ i, (S.card : ℝ) ^ (2-ε) ≤ ((X i).card : ℝ) * (Y i).card := by
    intro i
    calc
      _ ≤ ((n:ℝ)^d)^(2-ε) := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hs) (by linarith)
      _ = h^d := by
        unfold h
        rw [← Real.rpow_natCast_mul hn'.le, mul_comm, Real.rpow_mul_natCast hn'.le]
      _ ≤ ∏ j, w (v i j) := hwt _ (e i).property
      _ = _ := by simp [X,Y,w,Fintype.card_piFinset,prod_mul_distrib]
  refine ⟨S.card,hm.le,(Fin d → H),inferInstance,inferInstance,X,Y,?_,?_,hsize,hxy⟩
  · let i : Fin S.card := ⟨0,by omega⟩
    refine (hsize i).trans ?_
    let : Fintype H := Fintype.ofFinite H
    let : DecidableEq (Fin d → H) := Classical.decEq _
    have hcard := (hxy.1 i).symm.le.trans (Finset.card_le_univ
      (α := Fin d → H) (X i + Y i))
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hcard
  · rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow]
    exact hgroup


lemma join_seeds {n m g h t u : ℕ}
    (h₁ : ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (n) → Finset H),
      Nat.card H = g ∧ (∀ i, (A i).card * (B i).card = t) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k))
    (h₂ : ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (m) → Finset H),
      Nat.card H = h ∧ (∀ i, (A i).card * (B i).card = u) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k)) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (n*m) → Finset H),
      Nat.card H = g*h ∧ (∀ i, (A i).card * (B i).card = t*u) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k) := by
  obtain ⟨G,_,_,_,A,B,hg,hc,hd,ho⟩ := h₁
  obtain ⟨H,_,_,_,X,Y,hh,he,hf,hp⟩ := h₂
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  refine ⟨G × H,inferInstance,inferInstance,inferInstance,
    fun i => A (e.symm i).1 ×ˢ X (e.symm i).2,
    fun i => B (e.symm i).1 ×ˢ Y (e.symm i).2,?_,?_,?_,?_⟩
  · rw [Nat.card_prod,hg,hh]
  · intro i
    rw [card_product,card_product,mul_mul_mul_comm,hc,he]
  · intro i
    simp only [product_add_product_comm,card_product,hd,hf]
    ring
  · intro i j k hik
    have hdir : (e.symm i).1 < (e.symm k).1 ∨ (e.symm i).2 < (e.symm k).2 := by
      by_contra! h
      apply hik.not_ge
      have hh : e (e.symm k) ≤ e (e.symm i) := by
        change (e.symm k).2.val + m * (e.symm k).1.val ≤
          (e.symm i).2.val + m * (e.symm i).1.val
        exact Nat.add_le_add h.2 (Nat.mul_le_mul_left m h.1)
      simpa using hh
    simp only [product_add_product_comm,disjoint_left,mem_product]
    rintro z ⟨h1,h2⟩ ⟨h3,h4⟩
    rcases hdir with h | h
    · exact disjoint_left.mp (ho _ _ _ h) h1 h3
    · exact disjoint_left.mp (hp _ _ _ h) h2 h4

lemma binary_seed (m : ℕ) (hm : 2 ≤ m) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (2) → Finset H),
      Nat.card H = m ∧ (∀ i, (A i).card * (B i).card = m-1) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k) := by
  have : NeZero m := ⟨by omega⟩
  let S := (univ : Finset (ZMod m)).erase 0
  let A : Fin 2 → Finset (ZMod m) := ![{0},S]
  let B : Fin 2 → Finset (ZMod m) := ![S,{0}]
  have hc : S.card = m-1 := by simp [S,ZMod.card]
  have hs : Disjoint S (0 : Finset (ZMod m)) := by
    change Disjoint S {0}
    simp [S]
  refine ⟨ZMod m,inferInstance,inferInstance,inferInstance,A,B,by rw [Nat.card_eq_fintype_card,ZMod.card],?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [A,B,hc]
  · intro i
    fin_cases i <;> simp [A,B,show ({0} : Finset (ZMod m)) = 0 from rfl]
  · intro i j k hik
    have hi : i = 0 := by omega
    have hk : k = 1 := by omega
    subst i k
    fin_cases j <;> simp [A,B,show ({0} : Finset (ZMod m)) = 0 from rfl,hs,hs.symm]

lemma many_binary (m : ℕ) (hm : 2 ≤ m) (a : ℕ) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (2^a) → Finset H),
      Nat.card H = m^a ∧ (∀ i, (A i).card * (B i).card = (m-1)^a) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k) := by
  induction a with
  | zero =>
    simp only [pow_zero]
    refine ⟨ZMod 1,inferInstance,inferInstance,inferInstance,fun _ => {0},fun _ => {0},?_,?_,?_,?_⟩
    · simp [Nat.card_eq_fintype_card]
    · simp
    · simp
    · intro i j k h; omega
  | succ a ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact join_seeds ih (binary_seed m hm)


lemma seed_bound {n g t : ℕ} (hn : 2 ≤ n) (hg : g^11 < n^24) (ht : n^20 ≤ t^11)
    (hwitness : ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (_ : DecidableEq H) (A B : Fin (n) → Finset H),
      Nat.card H = g ∧ (∀ i, (A i).card * (B i).card = t) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      ∀ i j k, i < k → Disjoint (A i + B j) (A j + B k)) :
    ∃ᶠ m : ℕ in atTop,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (X Y : Fin m → Finset G),
        (m : ℝ) ^ (2 - (2/11 : ℝ)) ≤ Nat.card G ∧ (Nat.card G : ℝ) ≤ (m : ℝ) ^ (2 + (2/11 : ℝ)) ∧
        (∀ i, (m : ℝ) ^ (2 - (2/11 : ℝ)) ≤ (X i).card * (Y i).card) ∧
        Green36.SimultaneousDoubleProduct X Y := by
  obtain ⟨H,_,_,D,A,B,hcard,hc,hd,ho⟩ := hwitness
  have heq : D = Classical.decEq H := Subsingleton.elim _ _
  subst D
  have h1 : (g:ℝ) < (n:ℝ)^(2+(2/11:ℝ)) := by
    apply (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by decide : (11:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (2+(2/11:ℝ))*(↑(11:ℕ):ℝ) = ↑(24:ℕ) by norm_num,Real.rpow_natCast]
    exact_mod_cast hg
  have h2 : (n:ℝ)^(2-(2/11:ℝ)) ≤ t := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
      (by decide : (11:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (2-(2/11:ℝ))*(↑(11:ℕ):ℝ) = ↑(20:ℕ) by norm_num,Real.rpow_natCast]
    exact_mod_cast ht
  refine amplify weighted_antichain hn A B (by norm_num) (by norm_num) (by rwa [hcard]) ?_ hd ho
  have hw : ∀ i, ((A i).card:ℝ) * (B i).card = t := fun i => by exact_mod_cast hc i
  simp only [hw,prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (by positivity) h2 _

-- The mixture of moduli 4 and 5 was suggested by an earlier note of @mariebks.
lemma mixed_bound :
    ∃ᶠ m : ℕ in atTop,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (X Y : Fin m → Finset G),
        (m : ℝ) ^ (2 - (2/11 : ℝ)) ≤ Nat.card G ∧ (Nat.card G : ℝ) ≤ (m : ℝ) ^ (2 + (2/11 : ℝ)) ∧
        (∀ i, (m : ℝ) ^ (2 - (2/11 : ℝ)) ≤ (X i).card * (Y i).card) ∧
        Green36.SimultaneousDoubleProduct X Y := by
  exact seed_bound (n := 2^7*2^9) (g := 4^7*5^9) (t := (4-1)^7*(5-1)^9)
    (by norm_num) (by norm_num) (by norm_num)
    (join_seeds (many_binary 4 (by decide) 7) (many_binary 5 (by decide) 9))

lemma large_epsilon (ε : ℝ) (he : 2/11 ≤ ε) :
    ∃ᶠ m : ℕ in atTop,
      ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (X Y : Fin m → Finset G),
        (m : ℝ) ^ (2 - ε) ≤ Nat.card G ∧ (Nat.card G : ℝ) ≤ (m : ℝ) ^ (2 + ε) ∧
        (∀ i, (m : ℝ) ^ (2 - ε) ≤ (X i).card * (Y i).card) ∧
        Green36.SimultaneousDoubleProduct X Y := by
  apply (mixed_bound.and_eventually (eventually_ge_atTop 1)).mono
  rintro m ⟨⟨G,inst,fin,X,Y,h1,h2,h3,h4⟩,hm⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hlo := Real.rpow_le_rpow_of_exponent_le hm' (sub_le_sub_left he 2)
  exact ⟨G,inst,fin,X,Y,hlo.trans h1,
    h2.trans (Real.rpow_le_rpow_of_exponent_le hm' (add_le_add_right he 2)),
    fun i => hlo.trans (h3 i),h4⟩

theorem main : H1 → H2 → type_of% @Green36.green_36.variants.cks05 := by
  intro h1 h2 ε hε
  by_cases he : ε < 2/11
  · obtain ⟨n,hn,H,inst,fin,A,B,hg,hp,hd,ho⟩ := h1 ε hε he
    exact amplify h2 hn A B hε (by linarith) hg hp hd ho
  · exact large_epsilon ε (le_of_not_gt he)

end OMA.R_Green36_green_36_variants_cks05_R3
