import OMAStatements.S_oeis_a346214_c2

/-!
先标记一个非零向量及其轨道末端上的归一化泛函，沿末端所在的直线降维。
不限制对偶轨道时得到全部幂零算子的计数。要求对偶轨道与向量轨道同时
终止时，递推给出指定链长的标记数。链长超过维数的一半时，去掉标记
即可得到所求的精确指数计数。
-/

open OMA.S_oeis_a346214_c2 Module LinearMap
noncomputable section
namespace CountNil
open Classical
abbrev F := ZMod 2
abbrev E := BinaryMatrix
abbrev D (n : ℕ) := V n →ₗ[F] F
abbrev T (n : ℕ) := E n × V n × D n
local instance finLin {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X]
    [Module F Y] [Finite X] [Finite Y] : Finite (X →ₗ[F] Y) :=
  Finite.of_injective (fun f : X →ₗ[F] Y => (f : X → Y)) (by
    intro f g h; exact LinearMap.ext (congrFun h))

def cnt {X : Type} (p : X → Prop) := Nat.card {x // p x}
variable {X Y I : Type} {n k : ℕ}
lemma congrCnt {p q : X → Prop} (h : ∀ x, p x ↔ q x) : cnt p = cnt q := by
  rw [show p = q from funext fun x => propext (h x)]

lemma via {p : X → Prop} {q : Y → Prop} (f : Y → X)
    (iff : ∀ y, p (f y) ↔ q y) (inj : Function.Injective f)
    (sur : ∀ x, p x → ∃ y, f y = x) : cnt p = cnt q := by
  symm
  apply Nat.card_congr (Equiv.ofBijective
    (fun y : {y // q y} => (⟨f y, (iff y).2 y.property⟩ : {x // p x})) ?_)
  constructor
  · exact fun a b h => Subtype.ext (inj (congrArg Subtype.val h))
  · rintro ⟨x,h⟩
    obtain ⟨y,rfl⟩ := sur x h
    exact ⟨⟨y,(iff y).1 h⟩,rfl⟩

lemma slices [Finite X] [Finite Y] (p : X × Y → Prop) (q : X → Prop) (m : ℕ)
    (hp : ∀ x y, p (x,y) → q x)
    (h : ∀ x, q x → cnt (fun y => p (x,y)) = m) : cnt p = cnt q * m := by
  let := Fintype.ofFinite {x // q x}
  let e : {z // p z} ≃ Σ x : {x // q x}, {y // p (x.val,y)} :=
    { toFun := fun z => ⟨⟨z.val.1,hp _ _ z.property⟩,z.val.2,z.property⟩
      invFun := fun z => ⟨(z.1.val,z.2.val),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold cnt at *
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (g := fun _ => m) (fun x _ => h x.val x.property)]
  simp [Nat.card_eq_fintype_card]

lemma part [Finite X] [Finite I] {p : X → Prop} (q : I → Prop)
    (r : I → X → Prop) (m : ℕ) (hi : ∀ i x, r i x → q i ∧ p x)
    (hu : ∀ x, p x → ∃! i, r i x)
    (hc : ∀ i, q i → cnt (r i) = m) : cnt p = cnt q * m := by
  let e : {x // p x} ≃ {z : I × X // r z.1 z.2} :=
    { toFun := fun x => ⟨((hu x x.property).choose,x),(hu x x.property).choose_spec.1⟩
      invFun := fun z => ⟨z.val.2,(hi _ _ z.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Subtype.ext (Prod.ext
        ((hu _ (hi _ _ z.property).2).choose_spec.2 _ z.property).symm rfl) }
  exact (Nat.card_congr e).trans (slices _ q m (fun i x h => (hi i x h).1) hc)

lemma allCnt (X : Type) : cnt (fun _ : X => True) = Nat.card X :=
  Nat.card_subtype_true

lemma cardF : Nat.card F = 2 := by simp [F, Nat.card_eq_fintype_card, ZMod.card]
lemma cardV (n : ℕ) : Nat.card (V n) = 2^n := by
  rw [Nat.card_fun, cardF, Nat.card_fin]
lemma dimV (n : ℕ) : finrank F (V n) = n := by simp [V, F]
lemma cardD (n : ℕ) : Nat.card (D n) = 2^n := by
  rw [Module.natCard_eq_pow_finrank (K := F), cardF]
  simp [D]

lemma complement [Finite X] (p : X → Prop) :
    cnt (fun x => ¬ p x) = Nat.card X - cnt p := by
  let := Fintype.ofFinite X
  simp only [cnt, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

lemma neCnt (n : ℕ) : cnt (fun x : V n => x ≠ 0) = 2^n - 1 := by
  rw [complement (fun x => x = 0), cardV]
  simp [cnt, Nat.card_eq_fintype_card]

lemma dualCnt {u : V (n+1)} (hu : u ≠ 0) :
    cnt (fun d : D (n+1) => d u = 1) = 2^n := by
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one F hu
  have h : cnt (fun f : D (n+1) => f u = 1) =
      cnt (fun f : D (n+1) => ¬ f u = 1) := by
    apply via (fun f : D (n+1) => f + d)
    · intro f
      simp only [LinearMap.add_apply, hd, add_eq_right]
      generalize f u = a
      revert a
      decide
    · exact add_left_injective d
    · exact fun x _ => ⟨x - d, sub_add_cancel x d⟩
  rw [complement, cardD, pow_succ] at h
  omega

abbrev Coord (n : ℕ) := V (n+1) ≃ₗ[F] F × V n

lemma coords {u : V (n+1)} {d : D (n+1)} (hd : d u = 1) :
    ∃ e : Coord n, e u = (1,0) ∧ ∀ x, (e x).1 = d x := by
  have hs : Function.Surjective d := fun a => ⟨a • u, by simp [hd]⟩
  have hr := d.finrank_range_add_finrank_ker
  rw [range_eq_top_of_surjective _ hs, finrank_top, finrank_self, dimV] at hr
  let b := LinearEquiv.ofFinrankEq (R := F) (ker d) (V n) (by rw [dimV]; omega)
  let l : V (n+1) →ₗ[F] V (n+1) := LinearMap.id - d.smulRight u
  have hl (x) : l x ∈ ker d := by
    simp [l, mem_ker, hd]
  let g := d.prod (b.toLinearMap.comp (l.codRestrict (ker d) hl))
  have inj : Function.Injective g := by
    intro x y h
    have h₁ : d x = d y := congrArg Prod.fst h
    have h₂ : l x = l y := congrArg Subtype.val (b.injective (congrArg Prod.snd h))
    simpa [l,h₁] using h₂
  let e := LinearEquiv.ofInjectiveOfFinrankEq g inj (by
    rw [finrank_prod, finrank_self, dimV, dimV]; omega)
  refine ⟨e, Prod.ext hd ?_, fun _ => rfl⟩
  change b ⟨l u, hl u⟩ = 0
  rw [show (⟨l u,hl u⟩ : ker d) = 0 by ext; simp [l,hd], map_zero]

def block (e : Coord n) (B : E n) (a : D n) : E (n+1) :=
  e.symm.toLinearMap.comp ((a.prod B).comp ((LinearMap.snd F F (V n)).comp e.toLinearMap))

lemma block_eq (e : Coord n) (B : E n) (a : D n) (x) :
    e (block e B a x) = (a (e x).2, B (e x).2) :=
  e.apply_symm_apply _

lemma block_pow (e : Coord n) (B : E n) (a : D n) (x) (i : ℕ) :
    (e ((block e B a ^ i) x)).2 = (B ^ i) (e x).2 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ' B, Module.End.mul_apply, block_eq, Module.End.mul_apply]
    exact congrArg B ih

lemma block_step (e : Coord n) (B : E n) (a : D n) (x) (i : ℕ) :
    e ((block e B a ^ (i+1)) x) =
      (a ((B ^ i) (e x).2), (B ^ (i+1)) (e x).2) := by
  rw [pow_succ', Module.End.mul_apply, block_eq, block_pow, pow_succ', Module.End.mul_apply]

lemma block_nil (e : Coord n) (B : E n) (a : D n) :
    IsNilpotent (block e B a) ↔ IsNilpotent B := by
  constructor
  · rintro ⟨i,h⟩
    refine ⟨i, LinearMap.ext fun y => ?_⟩
    simpa [h] using (block_pow e B a (e.symm (0,y)) i).symm
  · rintro ⟨i,h⟩
    refine ⟨i+1, LinearMap.ext fun x => e.injective ?_⟩
    rw [block_step, pow_succ', h]
    simp

def pack (e : Coord n) (z : F × T n) : E (n+1) × V (n+1) :=
  (block e z.2.1 z.2.2.2, e.symm (z.1,z.2.2.1))

lemma pack_inj (e : Coord n) : Function.Injective (pack e) := by
  rintro ⟨t,B,y,a⟩ ⟨s,C,z,b⟩ h
  have h₁ : block e B a = block e C b := congrArg Prod.fst h
  have h₂ : (t,y) = (s,z) := e.symm.injective (congrArg Prod.snd h)
  have he (w : V n) : (a w,B w) = (b w,C w) := by
    simpa only [block_eq, LinearEquiv.apply_symm_apply] using
      congrArg (fun A : E (n+1) => e (A (e.symm (0,w)))) h₁
  have : B = C := LinearMap.ext fun w => congrArg Prod.snd (he w)
  have : a = b := LinearMap.ext fun w => congrArg Prod.fst (he w)
  simp_all only [Prod.mk.injEq]

lemma pack_sur (e : Coord n) {u} (hu : e u = (1,0)) (A : E (n+1)) (x) (h : A u = 0) :
    ∃ z, pack e z = (A,x) := by
  let L := e.toLinearMap.comp (A.comp (e.symm.toLinearMap.comp (LinearMap.inr F F (V n))))
  refine ⟨((e x).1,(LinearMap.snd F F (V n)).comp L,(e x).2,
    (LinearMap.fst F F (V n)).comp L),Prod.ext ?_ (e.symm_apply_apply x)⟩
  apply LinearMap.ext
  intro w
  apply e.injective
  change e (block e _ _ w) = e (A w)
  rw [block_eq]
  change e (A (e.symm (0,(e w).2))) = _
  have hw : e.symm (0,(e w).2) = w - (e w).1 • u := by
    apply e.injective
    simp [hu, Prod.ext_iff]
  simp [hw,h]

/- 标记向量 x 的最后一个非零像 u，并选取满足 d u = 1 的泛函。
   P 可以额外要求对偶轨道也在同一时刻终止。 -/
abbrev Test := ℕ → Prop → Prop
def mark (P : Test) (z : T n) : Prop :=
  IsNilpotent z.1 ∧ ∃ i : ℕ, (z.1 ^ (i+1)) z.2.1 = 0 ∧
    z.2.2 ((z.1 ^ i) z.2.1) = 1 ∧ P i (∀ w, z.2.2 ((z.1 ^ (i+1)) w) = 0)

def atEnd (P : Test) (u : V n) (d : D n) (z : E n × V n) : Prop :=
  z.1 u = 0 ∧ IsNilpotent z.1 ∧ ∃ i : ℕ, (z.1 ^ i) z.2 = u ∧
    P i (∀ w, d ((z.1 ^ (i+1)) w) = 0)

lemma after {A : E n} {x : V n} {i j : ℕ} (h : (A ^ i) x = 0) (hij : i ≤ j) :
    (A ^ j) x = 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, pow_add, Module.End.mul_apply, h,map_zero]

lemma uniqueEnd {A : E n} {x : V n} {i j : ℕ}
    (hi : (A ^ (i+1)) x = 0) (hni : (A ^ i) x ≠ 0)
    (hj : (A ^ (j+1)) x = 0) (hnj : (A ^ j) x ≠ 0) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hnj (after hi h)).elim
  · exact h
  · exact (hni (after hj h)).elim

def marks (n : ℕ) (P : Test) := cnt (mark (n := n) P)

lemma groupEnd (P : Test) (m : ℕ)
    (h : ∀ (u : V (n+1)) (d : D (n+1)), d u = 1 → cnt (atEnd P u d) = m) :
    marks (n+1) P = (2^(n+1)-1) * (2^n * m) := by
  let r := fun (u : V (n+1)) (z : T (n+1)) =>
    z.2.2 u = 1 ∧ atEnd P u z.2.2 (z.1,z.2.1)
  rw [← neCnt, marks]
  apply part _ r
  · rintro u ⟨A,x,d⟩ ⟨hd,hu,hA,i,hi,hP⟩
    refine ⟨fun h0 => by simp [h0] at hd, hA,i,?_,?_,hP⟩
    · change (A ^ i) x = u at hi
      change (A ^ (i+1)) x = 0
      rw [pow_succ',Module.End.mul_apply,hi]; exact hu
    · exact (congrArg d hi).trans hd
  · rintro ⟨A,x,d⟩ ⟨hA,i,hi,hd,hP⟩
    change (A ^ (i+1)) x = 0 at hi
    change d ((A ^ i) x) = 1 at hd
    refine ⟨(A ^ i) x, ⟨hd,?_,hA,i,rfl,hP⟩,?_⟩
    · rwa [pow_succ',Module.End.mul_apply] at hi
    · rintro u ⟨hdu,hu,_,j,hj,_⟩
      change (A ^ j) x = u at hj
      have hj0 : (A ^ (j+1)) x = 0 := by
        rw [pow_succ',Module.End.mul_apply,hj]; exact hu
      have he := uniqueEnd hi (by intro hz; simp [hz] at hd) hj0
        (by rw [hj]; intro hz; simp [hz] at hdu)
      rw [he,hj]
  · intro u hu
    rw [← dualCnt hu]
    trans cnt (fun z : D (n+1) × E (n+1) × V (n+1) =>
      z.1 u = 1 ∧ atEnd P u z.1 z.2)
    · apply via (fun z => (z.2.1,z.2.2,z.1))
      · intro z; rfl
      · rintro ⟨d,A,x⟩ ⟨e,B,y⟩; simp; tauto
      · exact fun z _ => ⟨(z.2.2,z.1,z.2.1),rfl⟩
    · apply slices _ _ _ (fun _ _ hz => hz.1)
      intro d hd
      exact (congrCnt (q := atEnd P u d) (fun z => and_iff_right hd)).trans (h u d hd)

def nextTest (P : Test) : Test := fun i b => ∃ j, i = j+1 ∧ P j b

lemma packStep (P : Test) {u : V (n+1)} {d : D (n+1)}
    (e : Coord n) (hu : e u = (1,0)) (hd : ∀ w, (e w).1 = d w)
    (z : F × T n) : atEnd (nextTest P) u d (pack e z) ↔ mark P z.2 := by
  rcases z with ⟨t,B,y,a⟩
  have h0 : block e B a u = 0 := by
    apply e.injective
    simp [block_eq,hu]
  have test (j : ℕ) :
      (∀ w, d ((block e B a ^ (j+1+1)) w) = 0) ↔
        ∀ w, a ((B ^ (j+1)) w) = 0 := by
    simp only [← hd, block_step]
    exact ⟨fun h w => by simpa using h (e.symm (0,w)),fun h w => h _⟩
  have eq (j : ℕ) :
      (block e B a ^ (j+1)) (e.symm (t,y)) = u ↔
        a ((B ^ j) y) = 1 ∧ (B ^ (j+1)) y = 0 := by
    rw [← e.injective.eq_iff, block_step, e.apply_symm_apply,hu,Prod.mk.injEq]
  simp only [atEnd, pack, nextTest, mark, h0, true_and, block_nil]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨_,hx,j,rfl,hP⟩
    rw [test] at hP
    exact ⟨j,((eq j).1 hx).2,((eq j).1 hx).1,hP⟩
  · rintro ⟨j,hz,ha,hP⟩
    exact ⟨j+1,(eq j).2 ⟨ha,hz⟩,j,rfl, by rwa [test]⟩

lemma step (n : ℕ) (P : Test) :
    marks (n+1) (nextTest P) = (2^(n+1)-1) * (2^n * (2 * marks n P)) := by
  apply groupEnd
  intro u d h
  obtain ⟨e,hu,hd⟩ := coords h
  trans cnt (fun z : F × T n => mark P z.2)
  · apply via (pack e) (packStep P e hu hd) (pack_inj e)
    exact fun z hz => pack_sur e hu z.1 z.2 hz.1
  · rw [← cardF, ← allCnt F]
    exact slices _ _ _ (fun _ _ _ => trivial) (fun _ _ => rfl)

def first (strict : Prop) : Test := fun i b => i = 0 ∧ (strict → b)
lemma base (n : ℕ) (strict : Prop) :
    marks (n+1) (first strict) =
      (2^(n+1)-1) * (2^n * (nilpotents n * cnt (fun a : D n => strict → a = 0))) := by
  apply groupEnd
  intro u d h
  obtain ⟨e,hu,hd⟩ := coords h
  trans cnt (fun z : E n × D n => IsNilpotent z.1 ∧ (strict → z.2 = 0))
  · apply via (fun z => (block e z.1 z.2,u))
    · rintro ⟨B,a⟩
      have h0 : block e B a u = 0 := by
        apply e.injective
        simp [block_eq,hu]
      have test : (∀ w, d (block e B a w) = 0) ↔ a = 0 := by
        simp only [← hd, block_eq]
        exact ⟨fun H => LinearMap.ext fun w => by simpa using H (e.symm (0,w)),
          by rintro rfl w; rfl⟩
      simp [atEnd, first, h0, block_nil, test]
    · rintro ⟨B,a⟩ ⟨C,b⟩ he
      have hf := congrArg Prod.fst he
      have he' : pack e (1,B,0,a) = pack e (1,C,0,b) :=
        Prod.ext hf rfl
      simpa using pack_inj e he'
    · rintro ⟨A,x⟩ ⟨hA,_,i,hi,hi0,_⟩
      change i = 0 at hi0
      change (A ^ i) x = u at hi
      simp [hi0] at hi
      obtain ⟨⟨t,B,y,a⟩,he⟩ := pack_sur e hu A x hA
      have hf := congrArg Prod.fst he
      exact ⟨(B,a),Prod.ext hf hi.symm⟩
  · apply slices _ IsNilpotent _ (fun _ _ hz => hz.1)
    exact fun B hB => congrCnt fun a => and_iff_right hB

def freeTest : Test := fun _ _ => True
lemma anyCount (n : ℕ) :
    marks n freeTest = nilpotents n * ((2^n-1) * 2^(n-1)) := by
  rw [← neCnt]
  apply slices _ IsNilpotent _ (fun _ _ h => h.1)
  intro A hA
  apply slices
  · rintro x d ⟨_,i,_,hd,_⟩ rfl
    simp at hd
  intro x hx
  cases n with
  | zero => exact (hx (Subsingleton.elim ..)).elim
  | succ n =>
    have h : ∃ i : ℕ, (A ^ i) x = 0 := by
      obtain ⟨i,hi⟩ := hA
      exact ⟨i, by rw [hi]; rfl⟩
    have hi := Nat.find_spec h
    cases he : Nat.find h with
    | zero => simp [he] at hi; contradiction
    | succ i =>
      rw [he] at hi
      have hn : (A ^ i) x ≠ 0 := Nat.find_min h (by omega)
      rw [Nat.add_sub_cancel, ← dualCnt hn]
      apply congrCnt
      intro d
      constructor
      · rintro ⟨_,j,hj,hd,_⟩
        change d ((A ^ j) x) = 1 at hd
        have hij := uniqueEnd hi hn hj (by intro hz; simp [hz] at hd)
        rwa [hij]
      · exact fun hd => ⟨hA,i,hi,hd,trivial⟩

lemma splitAny (n : ℕ) :
    marks n freeTest = marks n (first False) + marks n (nextTest freeTest) := by
  let p := mark (n := n) (first False)
  let q := mark (n := n) (nextTest freeTest)
  have hh : Disjoint p q := by
    apply disjoint_iff.mpr
    funext z
    apply propext
    change p z ∧ q z ↔ False
    refine iff_false_intro ?_
    rintro ⟨⟨_,i,hi,_,hi0,_⟩,_,j,_,hd,l,hj,_⟩
    have hz := after hi (show i+1 ≤ j by omega)
    simp [hz] at hd
  trans cnt (fun z => p z ∨ q z)
  · apply congrCnt
    intro z
    constructor
    · rintro ⟨hA,i,hi,hd,_⟩
      cases i with
      | zero => exact Or.inl ⟨hA,0,hi,hd,rfl,False.elim⟩
      | succ i => exact Or.inr ⟨hA,i+1,hi,hd,i,rfl,trivial⟩
    · rintro (⟨hA,i,hi,hd,_⟩ | ⟨hA,i,hi,hd,_⟩) <;> exact ⟨hA,i,hi,hd,trivial⟩
  · let := Fintype.ofFinite (T n)
    unfold marks cnt
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or_disjoint p q hh

lemma nilStep (n : ℕ) :
    nilpotents (n+1) = nilpotents n * 2^n * 2^n := by
  have hc : cnt (fun a : D n => False → a = 0) = 2^n := by
    simp only [false_implies, allCnt, cardD]
  have ht : 2 * marks n freeTest = nilpotents n * ((2^n-1) * 2^n) := by
    rw [anyCount]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ]; ring
  have h := splitAny (n+1)
  rw [anyCount, Nat.add_sub_cancel,base,hc,step,ht] at h
  have hpos : 0 < 2^(n+1)-1 := by
    have : 0 < 2^n := by positivity
    rw [pow_succ]; omega
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2^(n+1)-1)*2^n by positivity)
  rw [h]
  have h1 : 2^n - 1 + 1 = 2^n := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  generalize 2^n - 1 = c at *
  calc
    _ = nilpotents n * 2^n * (c+1) * ((2^(n+1)-1)*2^n) := by ring
    _ = _ := by rw [h1]

lemma nilZero : nilpotents 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun a b => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim ..)⟩,
    ⟨⟨0,1,by simp⟩⟩⟩

lemma nilCount (n : ℕ) : nilpotents n = 2^(n*(n-1)) := by
  induction n with
  | zero => simp [nilZero]
  | succ n ih =>
    rw [nilStep,ih,← pow_add,← pow_add]
    congr 1
    cases n <;> simp
    ring

/- 长链的末端空间。每下降一级，像的维数至少减少该空间的维数。 -/
def ends (A : E n) (k : ℕ) := LinearMap.ker A ⊓ LinearMap.range (A ^ k)

lemma nested (A : E n) {i j : ℕ} (h : i ≤ j) :
    LinearMap.range (A ^ j) ≤ LinearMap.range (A ^ i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact LinearMap.range_comp_le_range (A ^ r) (A ^ i)

lemma dimEnds (A : E n) (h : n < 2*(k+1)) : finrank F (ends A k) ≤ 1 := by
  let r := finrank F (ends A k)
  have bound (i : ℕ) (hi : i ≤ k+1) :
      finrank F (LinearMap.range (A^i)) + i*r ≤ n := by
    induction i with
    | zero =>
      rw [zero_mul,add_zero]
      exact (LinearMap.finrank_range_le _).trans_eq (dimV n)
    | succ i ih =>
      let U := LinearMap.range (A ^ i)
      have hr := (A.domRestrict U).finrank_range_add_finrank_ker
      rw [range_domRestrict, ← range_comp, ker_domRestrict,
        ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq,
        Submodule.range_subtype] at hr
      have hm : r ≤ finrank F (ker A ⊓ U : Submodule F (V n)) :=
        Submodule.finrank_mono (inf_le_inf_left _ (nested A (by omega : i ≤ k)))
      have he : A.comp (A ^ i) = A ^ (i+1) := (pow_succ' A i).symm
      rw [he,inf_comm] at hr
      change finrank F (LinearMap.range (A^(i+1))) + finrank F (ker A ⊓ U : Submodule F (V n)) =
        finrank F U at hr
      have hprev : finrank F U + i*r ≤ n := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have hb := bound (k+1) le_rfl
  change r ≤ 1
  by_contra! hr
  have := Nat.mul_le_mul_left (k+1) hr
  nlinarith

lemma strictEnd {A : E n} {x : V n} {d : D n}
    (h : n < 2*(k+1)) (hA : IsNilpotent A) (hx : (A ^ (k+1)) x = 0)
    (hd : d ((A ^ k) x) = 1) (hz : ∀ w, d ((A ^ (k+1)) w) = 0) :
    A ^ (k+1) = 0 := by
  have mem : (A ^ k) x ∈ ends A k := by
    refine ⟨?_,x,rfl⟩
    change A ((A ^ k) x) = 0
    rwa [pow_succ',Module.End.mul_apply] at hx
  let g := d.domRestrict (ends A k)
  have gs : Function.Surjective g := by
    intro a
    refine ⟨a • (⟨_,mem⟩ : ends A k),?_⟩
    rw [map_smul]
    change a • d ((A ^ k) x) = a
    simp [hd]
  have hr := g.finrank_range_add_finrank_ker
  rw [range_eq_top_of_surjective _ gs,finrank_top,finrank_self] at hr
  have gi : Function.Injective g := ker_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (by have := dimEnds A h; omega))
  have down (i : ℕ) (hi : k+1 ≤ i) (hi0 : A ^ (i+1) = 0) : A ^ i = 0 := by
    apply LinearMap.ext
    intro w
    have hm : (A ^ i) w ∈ ends A k := by
      refine ⟨?_,nested A (by omega : k ≤ i) ⟨w,rfl⟩⟩
      change A ((A ^ i) w) = 0
      rw [← Module.End.mul_apply, ← pow_succ',hi0]; rfl
    have he : g ⟨_,hm⟩ = g 0 := by
      rw [map_zero]
      obtain ⟨v,hv⟩ := nested A hi (show (A ^ i) w ∈ LinearMap.range (A ^ i) from ⟨w,rfl⟩)
      change d ((A ^ i) w) = 0
      rw [← hv]; exact hz v
    exact congrArg Subtype.val (gi he)
  obtain ⟨m,hm⟩ := hA
  suffices ∀ j : ℕ, A ^ (k+1+j) = 0 → A ^ (k+1) = 0 by
    apply this m
    rw [pow_add,hm,mul_zero]
  intro j
  induction j with
  | zero => exact fun h0 => h0
  | succ j ih => exact fun h0 => ih (down _ (by omega : k+1 ≤ k+1+j) h0)

lemma half {A : E (n+1)} (h : n+1 < 2*(k+1)) (hz : A ^ (k+1) = 0)
    (hne : A ^ k ≠ 0) :
    cnt (fun x => (A ^ k) x ≠ 0) = 2^n := by
  have le : LinearMap.range (A ^ k) ≤ ker A := by
    rw [range_le_ker_iff]
    exact (pow_succ' A k).symm.trans hz
  have hr := dimEnds A h
  rw [ends,inf_eq_right.mpr le] at hr
  have hp : finrank F (LinearMap.range (A ^ k)) ≠ 0 := by
    rwa [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  have hd := (A ^ k).finrank_range_add_finrank_ker
  change finrank F (LinearMap.range (A^k)) + finrank F (ker (A^k)) = finrank F (V (n+1)) at hd
  rw [dimV] at hd
  rw [complement (fun x => (A ^ k) x = 0),cardV]
  change 2^(n+1) - Nat.card (ker (A ^ k)) = _
  rw [Module.natCard_eq_pow_finrank (K := F),cardF, show finrank F (ker (A ^ k)) = n by omega,
    pow_succ]
  omega

def exactTest (k : ℕ) : Test := fun i b => i = k ∧ b

lemma markExact (A : E n) (x : V n) (d : D n) (h : n < 2*(k+1)) :
    mark (exactTest k) (A,x,d) ↔
      (0 < k+1 ∧ A ^ (k+1) = 0 ∧ A ^ k ≠ 0) ∧ d ((A ^ k) x) = 1 := by
  constructor
  · rintro ⟨hA,i,hx,hd,rfl,hz⟩
    refine ⟨⟨by omega,strictEnd h hA hx hd hz,?_⟩,hd⟩
    change d ((A ^ i) x) = 1 at hd
    intro he
    simp [he] at hd
  · rintro ⟨⟨_,hz,_⟩,hd⟩
    refine ⟨⟨k+1,hz⟩,k,?_,hd,rfl,?_⟩ <;> simp [hz]

lemma exactCount (h : n+1 < 2*(k+1)) :
    marks (n+1) (exactTest k) = table (n+1) (k+1) * (2^n * 2^n) := by
  unfold marks table
  rw [Nat.add_sub_cancel]
  apply slices _ (fun A : E (n+1) => 0 < k+1 ∧ A ^ (k+1) = 0 ∧ A ^ k ≠ 0)
  · exact fun A z hz => ((markExact A z.1 z.2 h).1 hz).1
  intro A hA
  apply slices _ (fun x => (A ^ k) x ≠ 0) (2^n) _ _ |>.trans
  · rw [half h hA.2.1 hA.2.2]
  · intro x d hz hx
    have hd := ((markExact A x d h).1 hz).2
    simp [hx] at hd
  · intro x hx
    rw [← dualCnt hx]
    exact congrCnt fun d => (markExact A x d h).trans (and_iff_right hA)

lemma glStep (n : ℕ) :
    glOrder (n+1) = (2^(n+1)-1) * 2^n * glOrder n := by
  unfold glOrder
  rw [Finset.prod_range_succ',pow_zero]
  have he (i : ℕ) : 2^(n+1) - 2^(i+1) = 2 * (2^n - 2^i) := by
    rw [pow_succ', pow_succ', Nat.mul_sub]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

lemma solveMarks (j k : ℕ) :
    marks (j+k+1) (exactTest k) * glOrder j =
      glOrder (j+k+1) * 2^k * nilpotents j := by
  induction k with
  | zero =>
    have he : exactTest 0 = first True := by
      funext i b; simp [exactTest,first]
    have hc : cnt (fun a : D j => True → a = 0) = 1 := by
      simp only [true_implies]
      apply Nat.card_eq_one_iff_unique.mpr
      exact ⟨⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩,⟨⟨0,rfl⟩⟩⟩
    rw [he,Nat.add_zero,base,hc,glStep]
    ring
  | succ k ih =>
    have he : exactTest (k+1) = nextTest (exactTest k) := by
      funext i b; simp [exactTest,nextTest]
    rw [he, Nat.add_succ j k, step, glStep, pow_succ 2 k]
    calc
      _ = (2^(j+k+1+1)-1) * 2^(j+k+1) * 2 *
          (marks (j+k+1) (exactTest k) * glOrder j) := by ring
      _ = _ := by rw [ih]; ring

lemma finiteFormula (n j : ℕ) (h : 2*j < n) :
    table n (n-j) * glOrder j * 2^n = glOrder n * 2^((Nat.dist j 1)^2) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = j+k+1 := ⟨n-j-1,by omega⟩
  have hm := solveMarks j k
  rw [exactCount (by omega),nilCount] at hm
  rw [show j+k+1-j = k+1 by omega]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^(j+k)*2^(j+k) by positivity)
  calc
    _ = table (j+k+1) (k+1) * (2^(j+k)*2^(j+k)) * glOrder j * 2^(j+k+1) := by ring
    _ = _ := by
      rw [hm, mul_assoc (glOrder _), mul_assoc (glOrder _), mul_assoc (glOrder _)]
      simp only [← pow_add]
      congr 2
      cases j with
      | zero => simp [Nat.dist]; omega
      | succ j =>
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]
        simp
        ring

lemma glPos (n : ℕ) : 0 < glOrder n := by
  induction n with
  | zero => simp [glOrder]
  | succ n ih =>
    have h : 0 < 2^(n+1)-1 := by
      have : 0 < 2^n := by positivity
      rw [pow_succ]; omega
    rw [glStep]
    positivity

def factor (i : ℕ) : ℝ := 1 - 1 / 2^(i+1)

lemma glReal (n : ℕ) :
    (glOrder n : ℝ) = (∏ i ∈ Finset.range n, factor i) * 2^n * nilpotents n := by
  induction n with
  | zero => simp [glOrder,nilZero]
  | succ n ih =>
    rw [glStep, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (Nat.succ_le_of_lt (by positivity)), Nat.cast_pow, Nat.cast_pow, ih,
      Finset.prod_range_succ, nilStep, factor]
    push_cast
    rw [pow_succ]
    field_simp

lemma probEq (n j : ℕ) (h : 2*j < n) :
    probability n j = (∏ i ∈ Finset.range n, factor i) * 2^((Nat.dist j 1)^2) / glOrder j := by
  have hf : (table n (n-j) : ℝ) * glOrder j * 2^n =
      (glOrder n : ℝ) * 2^((Nat.dist j 1)^2) := by
    exact_mod_cast finiteFormula n j h
  have hg : (glOrder j : ℝ) ≠ 0 := by exact_mod_cast (glPos j).ne'
  have hn : (nilpotents n : ℝ) ≠ 0 := by rw [nilCount]; positivity
  rw [probability, if_pos (by omega : j < n), div_eq_div_iff hn hg]
  rw [glReal n] at hf
  apply mul_right_cancel₀ (show (2:ℝ)^n ≠ 0 by positivity)
  rw [hf]
  ring

lemma productLimit :
    Filter.Tendsto (fun n => ∏ i ∈ Finset.range n, factor i) Filter.atTop
      (nhds (∏' i, factor i)) := by
  have hs : Summable (fun i : ℕ => ‖-((1:ℝ) / 2^(i+1))‖) := by
    have hg := (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_right
      ((1:ℝ)/2)
    apply hg.congr
    intro i
    rw [norm_neg,Real.norm_eq_abs,abs_of_pos (by positivity), ← pow_succ, div_pow,one_pow]
  have hm : Multipliable factor := by
    unfold factor
    simp only [sub_eq_add_neg]
    exact multipliable_one_add_of_summable hs
  exact hm.hasProd.tendsto_prod_nat

end CountNil
open CountNil

theorem OMA.solution : type_of% @OMA.S_oeis_a346214_c2.main := by
  refine ⟨fun j => ?_, finiteFormula⟩
  apply Filter.Tendsto.congr' _ ((productLimit.mul_const
    ((2:ℝ)^((Nat.dist j 1)^2))).div_const (glOrder j : ℝ))
  filter_upwards [Filter.eventually_gt_atTop (2*j)] with n hn
  exact (probEq n j hn).symm

