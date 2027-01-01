import OMAStatements.S_mo_455028_c2

/-!
若有限组模式至多用 m 个坐标（取 m ≥ 3），就在 m+3 维构造反例。
每种颜色有 m+2 个编号。把颜色排列为恒等映射的原子拆成整数多份。
在至多 m 个活动坐标上，若固定坐标排除了被拆原子，可直接用有限编号。
否则每种颜色在固定坐标中至多出现一次，活动坐标看不出编号的上限。
此时用整数作编号，编号之和加常数给出标记，改变一个坐标就能指定标记。
故每个小坐标集上都有分离点的集合代数同态，足以验证柱状代数公理和所有候选模式。
全局表示则会迫使同色的 m+3 个互异值同时出现，矛盾。
-/

open OMA.S_mo_455028_c2
namespace SplitCA
open Function Finset
variable {I U A : Type}

lemma square (I U : Type) : IsCA (full I U) := by
  classical
  have swap (i j : I) (X : Set (I → U)) :
      (full I U).c i ((full I U).c j X) ≤ (full I U).c j ((full I U).c i X) := by
    rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    refine ⟨update x j (z j), ⟨z, hz, ?_⟩, fun l h => (update_of_ne h _ _).symm⟩
    intro l hl
    by_cases h : l = j
    · subst l
      exact update_self ..
    rw [update_of_ne h, hxy l hl, hyz l h]
  refine ⟨?_, ?_, ?_, fun i j X => le_antisymm (swap i j X) (swap j i X), ?_, ?_, ?_⟩
  · intro i
    exact Set.eq_empty_of_forall_notMem fun x ⟨_, h, _⟩ => h
  · exact fun i X x h => ⟨x, h, fun _ _ => rfl⟩
  · intro i X Y
    ext x
    constructor
    · rintro ⟨y, ⟨hy, z, hz, hyz⟩, hxy⟩
      exact ⟨⟨y, hy, hxy⟩, z, hz, fun l h => (hxy l h).trans (hyz l h)⟩
    · rintro ⟨⟨y, hy, hxy⟩, z, hz, hxz⟩
      exact ⟨y, ⟨hy, z, hz, fun l h => (hxy l h).symm.trans (hxz l h)⟩, hxy⟩
  · intro i
    ext x
    exact iff_of_true rfl trivial
  · intro i j k hi hj
    ext x
    change x i = x j ↔ ∃ y : I → U, (y i = y k ∧ y k = y j) ∧ Away k x y
    constructor
    · intro h
      refine ⟨update x k (x i), ?_, fun l hl => (update_of_ne hl _ _).symm⟩
      simp [hi.symm, hj.symm, h]
    · rintro ⟨y, ⟨h, h'⟩, a⟩
      rw [a i hi.symm, a j hj.symm, h, h']
  · intro i j X h
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨y, ⟨hy, hyX⟩, ay⟩, z, ⟨hz, hzX⟩, az⟩
    change y i = y j at hy
    change z i = z j at hz
    have he : y = z := by
      funext l
      by_cases e : l = i
      · subst l
        rw [hy, hz, ← ay j h.symm, az j h.symm]
      exact (ay l e).symm.trans (az l e)
    exact hzX (he ▸ hyX)

section Transfer
variable [BooleanAlgebra A] {o : Ops I A}

def LocalRep (o : Ops I A) (m : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ m → ∀ a b : A, a ≠ b →
    ∃ (U : Type) (f : A → Set (I → U)), HomOn o (↑s) f ∧ f a ≠ f b

lemma localCA {m : ℕ} (hm : 3 ≤ m) (L : LocalRep o m) : IsCA o := by
  classical
  have lift (i j k : I) (x y : A)
      (e : ∀ (U : Type) (f : A → Set (I → U)), HomOn o {i,j,k} f → f x = f y) : x = y := by
    by_contra ne
    have b : ({i,j,k} : Finset I).card ≤ m := by
      have := card_insert_le i ({j,k} : Finset I)
      have h := card_insert_le j ({k} : Finset I)
      rw [card_singleton] at h
      omega
    obtain ⟨U,f,H,n⟩ := L _ b _ _ ne
    exact n (e U f (by simpa using H))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    apply lift i i i
    intro U f h
    rw [h.cyl i (by simp), h.zero, (square I U).1]
  · intro i x
    apply inf_eq_left.mp
    apply lift i i i
    intro U f h
    rw [h.meet, h.cyl i (by simp), inf_eq_left.mpr ((square I U).2.1 i _)]
  · intro i x y
    apply lift i i i
    intro U f h
    simp only [h.meet, h.cyl i (by simp), (square I U).2.2.1]
  · intro i j x
    apply lift i j i
    intro U f h
    simp only [h.cyl i (by simp), h.cyl j (by simp)]
    exact (square I U).2.2.2.1 i j _
  · intro i
    apply lift i i i
    intro U f h
    rw [h.diag i (by simp) i (by simp), (square I U).2.2.2.2.1]
    simpa [h.zero] using (h.neg ⊥).symm
  · intro i j k hi hj
    apply lift i j k
    intro U f h
    rw [h.diag i (by simp) j (by simp), h.cyl k (by simp), h.meet,
      h.diag i (by simp) k (by simp), h.diag k (by simp) j (by simp)]
    exact (square I U).2.2.2.2.2.1 i j k hi hj
  · intro i j x ne
    apply lift i j i
    intro U f h
    simp only [h.meet, h.cyl i (by simp), h.diag i (by simp) j (by simp), h.neg, h.zero]
    exact (square I U).2.2.2.2.2.2 i j _ ne

lemma transfer {m : ℕ} (L : LocalRep o m) (e : Schema) (b : e.arity ≤ m)
    (valid : ∀ U : Type, Satisfies (full I U) e) : Satisfies o e := by
  classical
  intro ρ v
  by_contra ne
  have bound : (univ.image ρ).card ≤ m := card_image_le.trans (by simpa using b)
  obtain ⟨U,f,h,n⟩ := L _ bound _ _ ne
  have mem (i) : ρ i ∈ (↑(univ.image ρ) : Set I) := mem_image_of_mem ρ (mem_univ i)
  have comm (t : Term (Fin e.arity)) :
      f (t.eval o ρ v) = t.eval (full I U) ρ (f ∘ v) := by
    induction t with
    | var => rfl
    | zero => exact h.zero
    | meet x y hx hy => simp only [Term.eval, h.meet, hx, hy]
    | neg x hx => simp only [Term.eval, h.neg, hx]
    | cyl i x hx => simp only [Term.eval, h.cyl _ (mem i), hx]
    | diag i j => exact h.diag _ (mem i) _ (mem j)
  exact n ((comm _).trans ((valid U ρ _).trans (comm _).symm))

end Transfer

/- 每个坐标的值由颜色和编号组成。只记录颜色和相等关系。
   仅在颜色恰好逐坐标等于坐标名时，额外记录一个整数标记。 -/
structure Key (I : Type) where
  col : I → I
  rel : I → I → Prop
  tag : ℤ

abbrev Row (I U : Type) := I → I × U

open scoped Classical in
noncomputable def key (x : Row I U) (t : ℤ) : Key I :=
  ⟨fun i => (x i).1, fun i j => x i = x j, if ∀ i, (x i).1 = i then t else 0⟩

def Edge (i : I) (a b : Key I) : Prop :=
  (∀ j, j ≠ i → a.col j = b.col j) ∧
  (∀ j, j ≠ i → ∀ k, k ≠ i → (a.rel j k ↔ b.rel j k))

abbrev Atom (I : Type) (n : ℕ) :=
  {a : Key I // ∃ (x : Row I (Fin n)) (t : ℤ), key x t = a}

def alg (I : Type) (n : ℕ) : Ops I (Set (Atom I n)) where
  c i X := {a | ∃ b ∈ X, Edge i a.val b.val}
  d i j := {a | a.val.rel i j}

variable {V : Type} {n : ℕ} {i : I} {x : Row I U} {y : Row I V} {t u : ℤ}

lemma edgeOfAway {z : Row I U} (h : Away i x z) : Edge i (key x t) (key z u) := by
  refine ⟨fun j hj => congrArg Prod.fst (h j hj), ?_⟩
  intro j hj k hk
  change x j = x k ↔ z j = z k
  rw [h j hj, h k hk]

def Fresh (i : I) (x : Row I U) (b : I × U) : Prop :=
  ∀ j, j ≠ i → x j ≠ b

lemma replaceOne (e : Edge i (key x t) (key y u))
    (room : Fresh i y (y i) → ∃ v : U, Fresh i x ((y i).1, v)) :
    ∃ z : Row I U, Away i x z ∧ key z u = key y u := by
  classical
  have hc : ∀ j, j ≠ i → (x j).1 = (y j).1 := e.1
  have hr : ∀ j, j ≠ i → ∀ k, k ≠ i → (x j = x k ↔ y j = y k) := e.2
  have pick : ∃ b : I × U, b.1 = (y i).1 ∧ ∀ j, j ≠ i → (x j = b ↔ y j = y i) := by
    by_cases h : Fresh i y (y i)
    · obtain ⟨v,hv⟩ := room h
      exact ⟨_, rfl, fun j hj => iff_of_false (hv j hj) (h j hj)⟩
    · unfold Fresh at h
      push Not at h
      obtain ⟨k,hk,hki⟩ := h
      exact ⟨x k, (hc k hk).trans (congrArg Prod.fst hki), fun j hj => by
        rw [← hki]; exact hr j hj k hk⟩
  obtain ⟨b,hb,he⟩ := pick
  let z := update x i b
  have az : Away i x z := fun j hj => (update_of_ne hj _ _).symm
  have zi : z i = b := update_self ..
  have cols : (fun j => (z j).1) = (fun j => (y j).1) := by
    funext j
    by_cases hj : j = i
    · subst j; rw [zi, hb]
    rw [← az j hj, hc j hj]
  have rels : (fun j k => z j = z k) = (fun j k => y j = y k) := by
    funext j k
    apply propext
    by_cases hj : j = i
    · subst j
      by_cases hk : k = i
      · subst k; simp
      rw [zi, ← az k hk, eq_comm, he k hk, eq_comm]
    rw [← az j hj]
    by_cases hk : k = i
    · subst k; rw [zi, he j hj]
    rw [← az k hk, hr j hj k hk]
  refine ⟨z, az, ?_⟩
  have cond : (∀ j, (z j).1 = j) ↔ (∀ j, (y j).1 = j) := by
    exact forall_congr' fun j => by rw [show (z j).1 = (y j).1 from congrFun cols j]
  simp only [key, cols, rels, cond]

lemma roomSame {x y : Row I (Fin n)} (e : Edge i (key x t) (key y u))
    (h : Fresh i y (y i)) : ∃ v : Fin n, Fresh i x ((y i).1, v) := by
  classical
  by_contra no
  unfold Fresh at no
  push Not at no
  choose j hj he using no
  let f (v : Fin n) := (y (j v)).2
  have hc (v) : (y (j v)).1 = (y i).1 :=
    (e.1 _ (hj v)).symm.trans (by change (x (j v)).1 = _; rw [he])
  have inj : Injective f := by
    intro a b hab
    have eq : x (j a) = x (j b) :=
      (e.2 _ (hj a) _ (hj b)).mpr (Prod.ext ((hc a).trans (hc b).symm) hab)
    rw [he, he] at eq
    exact congrArg Prod.snd eq
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj (y i).2
  exact h _ (hj v) (Prod.ext (hc v) hv)

lemma roomSmall [Fintype I] {s : Finset I} {x : Row I (Fin n)}
    (hs : s.card + 1 < n) (outside : ∀ j ∉ s, (x j).1 = j) (c : I) :
    ∃ v : Fin n, Fresh i x (c,v) := by
  classical
  have b : ((insert c s).image (fun j => (x j).2)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (card_insert_le _ _)) hs
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card b
  refine ⟨v, fun j _ eq => hv (mem_image.mpr ⟨j, ?_, congrArg Prod.snd eq⟩)⟩
  by_cases hj : j ∈ s
  · exact mem_insert_of_mem hj
  exact mem_insert.mpr (Or.inl ((outside j hj).symm.trans (congrArg Prod.fst eq)))

lemma walk [DecidableEq I] {B : Type} (p : (I → B) → Prop) (x : I → B) (s : Finset I)
    (start : p x) (step : ∀ i ∈ s, ∀ a b, p a → Away i a b → p b) :
    ∀ y, (∀ j ∉ s, y j = x j) → p y := by
  induction s using Finset.induction_on with
  | empty =>
    intro y h
    rwa [show y = x from funext fun j => h j (by simp)]
  | @insert i s hi ih =>
    intro y h
    apply step i (by simp) (update y i (x i)) y
    · apply ih (fun j hj => step j (mem_insert_of_mem hj))
      intro j hj
      by_cases e : j = i
      · subst j; exact update_self ..
      rw [update_of_ne e, h j (by simp [e,hj])]
    · exact fun j hj => update_of_ne hj _ _

def Fixed (s : Finset I) (base x : Row I U) : Prop := ∀ j ∉ s, x j = base j

/- 把局部的赋值空间投到原子。未使用的坐标固定在给定的基点上。 -/
lemma chart (s : Finset I) (a : Atom I n) (base : Row I U) (g : Row I U → ℤ)
    (init : key base (g base) = a.val)
    (cover : ∀ x, Fixed s base x → ∃ (w : Row I (Fin n)) (t : ℤ), key w t = key x (g x))
    (back : ∀ i ∈ s, ∀ x, Fixed s base x → ∀ (w : Row I (Fin n)) (t : ℤ),
      Edge i (key x (g x)) (key w t) →
        ∃ y, Away i x y ∧ key y (g y) = key w t)
    (X Y : Set (Atom I n)) (diff : ¬ (a ∈ X ↔ a ∈ Y)) :
    ∃ (B : Type) (f : Set (Atom I n) → Set (I → B)),
      HomOn (alg I n) (↑s) f ∧ f X ≠ f Y := by
  classical
  let p (x : Row I U) (j : I) := if j ∈ s then x j else base j
  have fixed (x) : Fixed s base (p x) := fun j hj => if_neg hj
  let q (x : Row I U) : Atom I n := ⟨key (p x) (g (p x)), cover _ (fixed x)⟩
  refine ⟨I × U, fun Z => q ⁻¹' Z, ⟨rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩, ?_⟩
  · intro i hi Z
    ext x
    change (∃ b ∈ Z, Edge i (key (p x) (g (p x))) b.val) ↔ ∃ y, q y ∈ Z ∧ Away i x y
    constructor
    · rintro ⟨b,hb,eb⟩
      obtain ⟨w,t,hw⟩ := b.property
      rw [← hw] at eb
      obtain ⟨y,hy,ey⟩ := back i hi _ (fixed x) w t eb
      let z := update x i (y i)
      have eq : p z = y := by
        funext j
        by_cases h : j = i
        · subst j; simp [p,z,show i ∈ s from hi]
        rw [← hy j h]
        simp [p,z,h]
      have qb : q z = b := Subtype.ext (by
        change key (p z) (g (p z)) = b.val
        rw [eq,ey,hw])
      exact ⟨z, qb.symm ▸ hb, fun j hj => (update_of_ne hj _ _).symm⟩
    · rintro ⟨y,hy,hxy⟩
      refine ⟨q y,hy,edgeOfAway (x := p x) (z := p y) ?_⟩
      intro j hj
      simp [p,hxy j hj]
  · intro i hi j hj
    ext x
    change p x i = p x j ↔ x i = x j
    simp [p,show i ∈ s from hi,show j ∈ s from hj]
  · intro eq
    have q0 : q base = a := Subtype.ext (by
      change key (p base) (g (p base)) = _
      rw [show p base = base by funext j; simp [p]]
      exact init)
    have h : q base ∈ X ↔ q base ∈ Y := Set.ext_iff.mp eq base
    exact diff (q0 ▸ h)

variable [Fintype I]

noncomputable def weight (r : ℤ) (x : Row I ℤ) : ℤ := r + ∑ j, (x j).2

lemma backInt (i : I) (x : Row I ℤ) (r : ℤ) (w : Row I (Fin n)) (t : ℤ)
    (e : Edge i (key x (weight r x)) (key w t)) :
    ∃ y, Away i x y ∧ key y (weight r y) = key w t := by
  classical
  by_cases h : ∀ j, (w j).1 = j
  · let v := t - r - ∑ j ∈ univ.erase i, (x j).2
    let y := update x i (i,v)
    have ay : Away i x y := fun j hj => (update_of_ne hj _ _).symm
    have cy (j) : (y j).1 = j := by
      by_cases hj : j = i
      · subst j; simp [y]
      rw [← ay j hj]
      exact (e.1 j hj).trans (h j)
    have wt : weight r y = t := by
      unfold weight
      rw [← add_sum_erase _ _ (mem_univ i)]
      have eq : ∑ j ∈ univ.erase i, (y j).2 = ∑ j ∈ univ.erase i, (x j).2 := by
        apply sum_congr rfl
        intro j hj
        rw [ay j (mem_erase.mp hj).1]
      rw [eq, show (y i).2 = v by simp [y]]
      unfold v
      ring
    have inj {B : Type} (z : Row I B) (hz : ∀ j, (z j).1 = j) : Injective z := by
      intro a b hab
      rw [← hz a, hab, hz]
    refine ⟨y,ay,?_⟩
    simp only [key, cy, h, (inj y cy).eq_iff, (inj w h).eq_iff, wt]
  · have room : ∃ v : ℤ, Fresh i x ((w i).1,v) := by
      obtain ⟨v,hv⟩ := Infinite.exists_notMem_finset (univ.image fun j => (x j).2)
      exact ⟨v,fun j _ hj => hv (mem_image.mpr ⟨j,mem_univ _,congrArg Prod.snd hj⟩)⟩
    obtain ⟨y,ay,eq⟩ := replaceOne e (fun _ => room)
    refine ⟨y,ay,?_⟩
    have hy : ¬ ∀ j, (y j).1 = j := by
      intro he
      apply h
      intro j
      exact (congrArg (fun a : Key I => a.col j) eq).symm.trans (he j)
    rw [← eq]
    simp [key,hy]

lemma localRep {m : ℕ} (bound : m + 1 < n) : LocalRep (alg I n) m := by
  classical
  intro s hs X Y ne
  obtain ⟨a,diff⟩ := not_forall.mp (mt Set.ext ne)
  obtain ⟨w,t,hw⟩ := a.property
  by_cases h : ∀ j ∉ s, (w j).1 = j
  · let b : Row I ℤ := fun j => ((w j).1, ((w j).2.val : ℤ))
    let r := t - ∑ j, (b j).2
    have init : key b (weight r b) = a.val := by
      rw [show weight r b = t by simp [weight,r], ← hw]
      have rel : (fun j k => b j = b k) = (fun j k => w j = w k) := by
        funext j k
        simp [b, Prod.ext_iff, Fin.val_inj]
      simp only [key,rel]
      rfl
    refine chart s a b (weight r) init ?_ (fun i _ x _ => backInt i x r) X Y diff
    intro x hx
    let P (z : Row I ℤ) := Fixed s b z ∧
      ∃ (v : Row I (Fin n)) (u : ℤ), key v u = key z (weight r z)
    suffices P x from this.2
    apply walk P b s ⟨fun _ _ => rfl, w,t,hw.trans init.symm⟩ _ _ hx
    rintro i hi z y ⟨fz,v,u,ev⟩ zy
    have out (j) (hj : j ∉ s) : (v j).1 = j := by
      have eq : (v j).1 = (z j).1 := congrArg (fun a : Key I => a.col j) ev
      rw [eq, fz j hj]
      exact h j hj
    have e : Edge i (key v u) (key y (weight r y)) := ev.symm ▸ edgeOfAway zy
    obtain ⟨v',_,he⟩ := replaceOne e (fun _ => roomSmall (s := s) (by omega) out _)
    exact ⟨fun j hj => (zy j (by rintro rfl; contradiction)).symm.trans (fz j hj),
      v',_,he⟩
  · refine chart s a w (fun _ => t) hw (fun x _ => ⟨x,t,rfl⟩) ?_ X Y diff
    intro i hi x fx v u e
    obtain ⟨y,ay,eq⟩ := replaceOne e (roomSame e)
    have hy : ¬ ∀ j, (y j).1 = j := by
      intro bad
      apply h
      intro j hj
      rw [← fx j hj, ay j (by rintro rfl; contradiction), bad]
    exact ⟨y, ay, by rw [← eq]; simp [key,hy]⟩

section Obstruction

variable {f : Set (Atom I n) → Set (I → U)}

omit [Fintype I] in
lemma monoMap (h : HomOn (alg I n) Set.univ f) {X Y : Set (Atom I n)}
    (le : X ≤ Y) : f X ≤ f Y :=
  inf_eq_left.mp ((h.meet X Y).symm.trans (congrArg f (inf_eq_left.mpr le)))

/- 表示不必完全。只需同时反映有限多个在一个点成立的条件。 -/
omit [Fintype I] in
lemma reflectFinite (h : HomOn (alg I n) Set.univ f) (z : I → U)
    {J : Type} [Fintype J] (C : J → Set (Atom I n)) (hz : ∀ j, z ∈ f (C j)) :
    ∃ a, ∀ j, a ∈ C j := by
  classical
  have aux (s : Finset J) : z ∈ f {a | ∀ j ∈ s, a ∈ C j} := by
    induction s using Finset.induction_on with
    | empty =>
      have ht : f ⊤ = ⊤ := by simpa only [h.zero, compl_bot] using h.neg ⊥
      rw [show {a | ∀ j ∈ (∅ : Finset J), a ∈ C j} = ⊤ by ext; simp, ht]
      trivial
    | @insert i s _ ih =>
      rw [show {a | ∀ j ∈ insert i s, a ∈ C j} = C i ⊓ {a | ∀ j ∈ s, a ∈ C j} by
            ext; simp, h.meet]
      exact ⟨hz i,ih⟩
  by_contra bad
  have ee : {a | ∀ j ∈ (univ : Finset J), a ∈ C j} = ⊥ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun a ha => bad ⟨a,fun j => ha j (mem_univ j)⟩
  have hu := aux univ
  rw [ee,h.zero] at hu
  exact hu

def colour (n : ℕ) (i c : I) : Set (Atom I n) := {a | a.val.col i = c}

lemma transport (h : HomOn (alg I n) Set.univ f) {x y : I → U} {i c : I}
    (hx : x ∈ f (colour n i c)) (e : y i = x i) : y ∈ f (colour n i c) := by
  classical
  apply walk (fun z => z ∈ f (colour n i c)) x (univ.erase i) hx _ y
  · intro j hj
    have eq : j = i := by simpa using hj
    exact eq.symm ▸ e
  · intro j hj z w hz az
    have incl : (alg I n).c j (colour n i c) ≤ colour n i c := by
      rintro a ⟨b,hb,ab⟩
      exact (ab.1 i (mem_erase.mp hj).1.symm).trans hb
    apply monoMap h incl
    rw [h.cyl _ (Set.mem_univ _)]
    exact ⟨z,hz,fun l hl => (az l hl).symm⟩

lemma force (h : HomOn (alg I n) Set.univ f) (i : I) (z : I → U)
    (inj : Injective z) (hz : ∀ j, z ∈ f (colour n j i)) :
    Fintype.card I ≤ n := by
  classical
  let C (p : I × I) : Set (Atom I n) :=
    if p.1 = p.2 then colour n p.1 i else ((alg I n).d p.1 p.2)ᶜ
  have all (p) : z ∈ f (C p) := by
    unfold C
    split
    · exact hz _
    · rename_i ne
      rw [h.neg,h.diag _ (Set.mem_univ _) _ (Set.mem_univ _)]
      exact fun eq => ne (inj eq)
  obtain ⟨a,ha⟩ := reflectFinite h z C all
  obtain ⟨w,t,hw⟩ := a.property
  have col (j) : (w j).1 = i := by
    have hj : a.val.col j = i := by
      have := ha (j,j)
      simpa [C,colour] using this
    rw [← hw] at hj
    exact hj
  have sep : Injective fun j => (w j).2 := by
    intro j k hjk
    by_contra ne
    have hn : ¬ a.val.rel j k := by
      have := ha (j,k)
      simpa [C,ne,alg] using this
    rw [← hw] at hn
    exact hn (Prod.ext ((col j).trans (col k).symm) hjk)
  simpa using Fintype.card_le_of_injective _ sep

lemma impossible (i : I) (v : Fin n) (big : n < Fintype.card I)
    (labels : I ↪ ℤ) : ¬ Representable (alg I n) := by
  classical
  let w : Row I (Fin n) := fun j => (j,v)
  let a (j : I) : Atom I n := ⟨key w (labels j),w,labels j,rfl⟩
  have distinct : Injective a := by
    intro j k eq
    apply labels.injective
    have tag := congrArg (fun b : Atom I n => b.val.tag) eq
    simpa [a,key,w] using tag
  intro rep
  obtain ⟨U,f,h,ne⟩ := rep {a i} ⊥ (Set.singleton_ne_empty _)
  rw [h.zero] at ne
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr ne
  have pick (j : I) : ∃ y : I → U, y ∈ f {a j} ∧ Away i x y := by
    have le : ({a i} : Set (Atom I n)) ≤ (alg I n).c i {a j} := by
      apply Set.singleton_subset_iff.mpr
      exact ⟨a j,rfl,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩
    have he := monoMap h le hx
    rw [h.cyl _ (Set.mem_univ _)] at he
    exact he
  choose y hy ay using pick
  let z := fun j => y j i
  have inj : Injective z := by
    intro j k eq
    have e : y j = y k := by
      funext l
      by_cases hl : l = i
      · subst l; exact eq
      exact (ay j l hl).symm.trans (ay k l hl)
    have both : y j ∈ f (({a j} : Set (Atom I n)) ⊓ {a k}) := by
      rw [h.meet]
      exact ⟨hy j, e.symm ▸ hy k⟩
    by_contra bad
    have dis : ({a j} : Set (Atom I n)) ⊓ {a k} = ⊥ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun _ hm => bad (distinct (hm.1.symm.trans hm.2))
    rw [dis,h.zero] at both
    exact both
  apply big.not_ge (force h i z inj ?_)
  intro j
  have ci : y j ∈ f (colour n i i) :=
    monoMap h (X := {a j}) (Y := colour n i i) (Set.singleton_subset_iff.mpr rfl) (hy j)
  let b : I → U := fun _ => z j
  have bc : b ∈ f (colour n i i) := transport h ci rfl
  have bd : b ∈ f ((alg I n).d i j) := by
    rw [h.diag _ (Set.mem_univ _) _ (Set.mem_univ _)]
    exact rfl
  have incl : colour n i i ⊓ (alg I n).d i j ≤ colour n j i := by
    rintro a' ⟨ha,hij⟩
    obtain ⟨w',t',he⟩ := a'.property
    change a'.val.col i = i at ha
    change a'.val.rel i j at hij
    change a'.val.col j = i
    rw [← he] at ha hij ⊢
    change w' i = w' j at hij
    exact (congrArg Prod.fst hij.symm).trans ha
  have bj : b ∈ f (colour n j i) := monoMap h incl (by rw [h.meet]; exact ⟨bc,bd⟩)
  exact transport h bj rfl

end Obstruction
end SplitCA

open SplitCA
theorem OMA.solution : type_of% @OMA.S_mo_455028_c2.main := by
  classical
  rintro ⟨book,defines⟩
  let m := max 3 (book.toFinset.sup Schema.arity)
  let I := Fin (m + 3)
  let n := m + 2
  have L : LocalRep (alg I n) m := localRep (by unfold n; omega)
  have ca := localCA (show 3 ≤ m from le_max_left _ _) L
  have rep : Representable (alg I n) := by
    apply (defines I _ _ ca).mpr
    intro e he
    have b : e.arity ≤ m :=
      (Finset.le_sup (f := Schema.arity) (List.mem_toFinset.mpr he)).trans (le_max_right _ _)
    apply transfer L e b
    intro U
    apply (defines I _ _ (square I U)).mp _ e he
    intro X Y ne
    exact ⟨U,id,⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩,ne⟩
  let labels : I ↪ ℤ := ⟨fun i => i.val, fun _ _ h => Fin.ext (Int.ofNat_injective h)⟩
  exact impossible (I := I) (n := n) ⟨0,by omega⟩ ⟨0,by unfold n; omega⟩
    (by simp [I,n]) labels rep
