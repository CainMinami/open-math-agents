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

section
open OMA.S_mo_455028_c2
namespace SplitCA
open Function Finset
variable {I U A : Type}

lemma square (I U : Type) : IsCA (full I U) := by
  classical
  have swap (i j : I) (X : Set (I → U)) :
      (full I U).c i ((full I U).c j X) ≤ (full I U).c j ((full I U).c i X) := by
    rintro x ⟨y, ⟨z, hz, hyz⟩, hxy⟩
    refine ⟨update x j (z j), ⟨z, hz, fun l hl => ?_⟩, fun l h => by simp [h]⟩
    by_cases h : l = j <;> simp [h, hxy l hl, hyz l]
  refine ⟨fun _ => by simp [full], fun i X x h => ⟨x, h, fun _ _ => rfl⟩,
    fun i X Y => Set.ext fun x => ⟨fun ⟨y, ⟨hy, z, hz, a⟩, b⟩ => ⟨⟨y, hy, b⟩, z, hz, fun l h => (b l h).trans (a l h)⟩,
      fun ⟨⟨y, hy, a⟩, z, hz, b⟩ => ⟨y, ⟨hy, z, hz, fun l h => (a l h).symm.trans (b l h)⟩, a⟩⟩,
    fun i j X => le_antisymm (swap i j X) (swap j i X), fun _ => by simp [full],
    fun i j k hi hj => Set.ext fun x => ⟨fun (h : x i = x j) => ⟨update x k (x i), by simp [full, hi.symm, hj.symm, h], fun l hl => by simp [hl]⟩,
      fun ⟨y, ⟨h, h'⟩, a⟩ => (a i hi.symm).trans (Eq.trans h (Eq.trans h' (a j hj.symm).symm))⟩,
    fun i j X h => Set.eq_empty_of_forall_notMem ?_⟩
  rintro x ⟨⟨y, ⟨(hy : y i = y j), hyX⟩, ay⟩, z, ⟨(hz : z i = z j), hzX⟩, az⟩
  have e : y = z := funext fun l => by
    obtain e | e := eq_or_ne l i
    · rw [e, hy, hz, ← ay j h.symm, az j h.symm]
    exact (ay l e).symm.trans (az l e)
  exact hzX (e ▸ hyX)

variable [BooleanAlgebra A] {o : Ops I A}

def LocalRep (o : Ops I A) (m : ℕ) : Prop :=
  ∀ s : Finset I, s.card ≤ m → ∀ a b : A, a ≠ b →
    ∃ (U : Type) (f : A → Set (I → U)), HomOn o (↑s) f ∧ f a ≠ f b

lemma localCA {m : ℕ} (hm : 3 ≤ m) (L : LocalRep o m) : IsCA o := by
  classical
  have lift (i j k : I) (x y : A)
      (e : ∀ (U : Type) (f : A → Set (I → U)), HomOn o ({i,j,k} : Finset I) f → f x = f y) : x = y := by
    by_contra ne
    obtain ⟨U,f,H,n⟩ := L {i,j,k} (card_le_three.trans hm) _ _ ne
    exact n (e U f H)
  refine ⟨fun i => lift i i i _ _ fun U f h => ?_, fun i x => inf_eq_left.1 (lift i i i _ _ fun U f h => ?_),
    fun i x y => lift i i i _ _ fun U f h => ?_, fun i j x => lift i j i _ _ fun U f h => ?_,
    fun i => compl_eq_bot.1 (lift i i i _ _ fun U f h => ?_), fun i j k hi hj => lift i j k _ _ fun U f h => ?_,
    fun i j x ne => lift i j i _ _ fun U f h => ?_⟩
  all_goals
    obtain ⟨c0,c1,c2,c3,c4,c5,c6⟩ := square I U
    simp (disch := simp) only [h.meet, h.cyl, h.diag, h.neg, h.zero]
  exacts [c0 i, inf_eq_left.2 (c1 i _), c2 i _ _, c3 i j _, compl_eq_bot.2 (c4 i), c5 i j k hi hj, c6 i j _ ne]

lemma transfer {m : ℕ} (L : LocalRep o m) (e : Schema) (b : e.arity ≤ m)
    (valid : ∀ U : Type, Satisfies (full I U) e) : Satisfies o e := by
  classical
  intro ρ v
  by_contra ne
  obtain ⟨U,f,h,n⟩ := L (univ.image ρ) (card_image_le.trans (by simpa)) _ _ ne
  have comm (t : Term (Fin e.arity)) : f (t.eval o ρ v) = t.eval (full I U) ρ (f ∘ v) := by
    induction t <;> simp (disch := simp) [Term.eval, h.zero, h.meet, h.neg, h.cyl, h.diag, *]
  exact n ((comm _).trans ((valid U ρ _).trans (comm _).symm))

/- 每个坐标的值由颜色和编号组成。只记录颜色和相等关系。
   仅在颜色恰好逐坐标等于坐标名时，额外记录一个整数标记。 -/
abbrev Key (I : Type) := (I → I) × (I → I → Prop) × (ℤ → Prop)

abbrev Row (I U : Type) := I → I × U

def key (x : Row I U) (t : ℤ) : Key I :=
  (fun i => (x i).1, fun i j => x i = x j, fun s => s = t ∧ ∀ i, (x i).1 = i)

def Edge (i : I) (a b : Key I) : Prop :=
  (∀ j ≠ i, a.1 j = b.1 j) ∧ ∀ j ≠ i, ∀ k ≠ i, (a.2.1 j k ↔ b.2.1 j k)

abbrev Atom (I : Type) (n : ℕ) :=
  {a : Key I // ∃ (x : Row I (Fin n)) (t : ℤ), key x t = a}

def alg (I : Type) (n : ℕ) : Ops I (Set (Atom I n)) :=
  ⟨fun i X => {a | ∃ b ∈ X, Edge i a.1 b.1}, fun i j => {a | a.1.2.1 i j}⟩

variable {V : Type} {n : ℕ} {i : I} {x : Row I U} {y : Row I V} {t u : ℤ}

lemma edgeOfAway {z : Row I U} (h : Away i x z) : Edge i (key x t) (key z u) :=
  ⟨fun j hj => congrArg Prod.fst (h j hj), fun j hj k hk => by simp only [key, h j hj, h k hk]⟩

lemma keyEq (c : ∀ j, (x j).1 = (y j).1) (r : ∀ j k, x j = x k ↔ y j = y k)
    (d : (∀ j, (y j).1 = j) → t = u) : key x t = key y u := by
  simp only [key, c, r]
  exact Prod.ext rfl (Prod.ext rfl (funext fun _ => propext (and_congr_left fun h => by rw [d h])))

def Fresh (i : I) (x : Row I U) (b : I × U) : Prop :=
  ∀ j ≠ i, x j ≠ b

lemma replaceOne (e : Edge i (key x t) (key y u))
    (room : Fresh i y (y i) → ∃ v : U, Fresh i x ((y i).1, v))
    (hy : ¬ ∀ j, (y j).1 = j) (g : Row I U → ℤ) :
    ∃ z : Row I U, Away i x z ∧ key z (g z) = key y u := by
  classical
  have pick : ∃ b : I × U, b.1 = (y i).1 ∧ ∀ j ≠ i, (x j = b ↔ y j = y i) := by
    by_cases h : Fresh i y (y i)
    · obtain ⟨v,hv⟩ := room h
      exact ⟨_, rfl, fun j hj => iff_of_false (hv j hj) (h j hj)⟩
    · simp [Fresh] at h
      obtain ⟨k,hk,hki⟩ := h
      exact ⟨x k, (e.1 k hk).trans (congrArg Prod.fst hki), fun j hj => hki ▸ e.2 j hj k hk⟩
  obtain ⟨b,hb,he⟩ := pick
  refine ⟨update x i b, fun j hj => by simp [hj], keyEq (fun j => ?_) (fun j k => ?_) (absurd · hy)⟩
  · by_cases hj : j = i
    · simp [hj, hb]
    rw [update_of_ne hj]
    exact e.1 j hj
  · by_cases hj : j = i <;> by_cases hk : k = i <;> simp [hj, hk]
    · exact eq_comm.trans ((he k hk).trans eq_comm)
    · exact he j hj
    · exact e.2 j hj k hk

lemma roomSame {x y : Row I (Fin n)} (e : Edge i (key x t) (key y u))
    (h : Fresh i y (y i)) : ∃ v : Fin n, Fresh i x ((y i).1, v) := by
  by_contra no
  simp [Fresh] at no
  choose j hj he using no
  have hc v : (y (j v)).1 = (y i).1 := (e.1 _ (hj v)).symm.trans (congrArg Prod.fst (he v) :)
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective (f := fun v => (y (j v)).2) (fun a b hab =>
    congrArg Prod.snd ((he a).symm.trans (Eq.trans ((e.2 _ (hj a) _ (hj b)).2
      (Prod.ext ((hc a).trans (hc b).symm) hab)) (he b)))) (y i).2
  exact h _ (hj v) (Prod.ext (hc v) hv)

/- 把局部的赋值空间投到原子。未使用的坐标固定在给定的基点上。 -/
lemma chart (s : Finset I) {a : Atom I n} {X Y : Set (Atom I n)} (diff : ¬ (a ∈ X ↔ a ∈ Y))
    (base : Row I U) (g : Row I U → ℤ) (init : key base (g base) = a.val)
    (cover : ∀ x, (∀ j ∉ s, x j = base j) → ∃ (w : Row I (Fin n)) (t : ℤ), key w t = key x (g x))
    (back : ∀ i ∈ s, ∀ x, (∀ j ∉ s, x j = base j) → ∀ (w : Row I (Fin n)) (t : ℤ),
      Edge i (key x (g x)) (key w t) → ∃ y, Away i x y ∧ key y (g y) = key w t) :
    ∃ (B : Type) (f : Set (Atom I n) → Set (I → B)),
      HomOn (alg I n) (↑s) f ∧ f X ≠ f Y := by
  classical
  let p x := s.piecewise x base
  have fixed x : ∀ j ∉ s, p x j = base j := fun _ => s.piecewise_eq_of_notMem _ _
  let q x : Atom I n := ⟨key (p x) (g (p x)), cover _ (fixed x)⟩
  refine ⟨I × U, fun Z => q ⁻¹' Z, ⟨rfl, fun _ _ => rfl, fun _ => rfl,
    fun i (hi : i ∈ s) Z => Set.ext fun x => ⟨?_, ?_⟩,
    fun i (hi : i ∈ s) j (hj : j ∈ s) => Set.ext fun x => ?_⟩, fun eq => diff ?_⟩
  · rintro ⟨⟨_,w,t,rfl⟩,hb,eb⟩
    obtain ⟨y,hy,ey⟩ := back i hi _ (fixed x) w t eb
    have e : p (update x i (y i)) = y :=
      (s.update_piecewise_of_mem _ _ hi _).symm.trans (update_eq_iff.2 ⟨rfl, hy⟩)
    have qb : q (update x i (y i)) = ⟨_,w,t,rfl⟩ :=
      Subtype.ext (show key (p _) (g (p _)) = _ by rw [e, ey])
    exact ⟨_, show q _ ∈ Z from qb ▸ hb, fun j hj => by simp [hj]⟩
  · rintro ⟨y,hy,hxy⟩
    exact ⟨q y, hy, edgeOfAway fun j hj => by simp [p, piecewise, hxy j hj]⟩
  · show p x i = p x j ↔ x i = x j
    simp [p, hi, hj]
  · have : q base = a := Subtype.ext (by simp only [q, p, piecewise_same, init])
    simpa only [Set.mem_preimage, this] using Set.ext_iff.1 eq base

variable {f : Set (Atom I n) → Set (I → U)}

lemma monoMap (h : HomOn (alg I n) Set.univ f) {X Y : Set (Atom I n)}
    (le : X ⊆ Y) : f X ≤ f Y :=
  inf_eq_left.mp ((h.meet X Y).symm.trans (congrArg f (inf_eq_left.mpr le)))

variable [Fintype I]

def weight (r : ℤ) (x : Row I ℤ) : ℤ := r + ∑ j, (x j).2

lemma backInt (i : I) (x : Row I ℤ) (r : ℤ) (w : Row I (Fin n)) (t : ℤ)
    (e : Edge i (key x (weight r x)) (key w t)) :
    ∃ y, Away i x y ∧ key y (weight r y) = key w t := by
  classical
  by_cases h : ∀ j, (w j).1 = j
  · let y := update x i (i, t - r - ∑ j ∈ univ \ {i}, (x j).2)
    have cy j : (y j).1 = j := by
      by_cases hj : j = i
      · simp [y, hj]
      simp only [y, update_of_ne hj]
      exact (e.1 j hj).trans (h j)
    have wt : weight r y = t := by
      simp [weight, y, apply_update (fun _ => Prod.snd), sum_update_of_mem]
    exact ⟨y, fun _ hj => by simp [y, hj], keyEq (fun j => (cy j).trans (h j).symm)
      (fun _ _ => (LeftInverse.injective (g := Prod.fst) cy).eq_iff.trans
        (LeftInverse.injective (g := Prod.fst) h).eq_iff.symm) fun _ => wt⟩
  · obtain ⟨v,hv⟩ := (Set.finite_range fun j => (x j).2).exists_notMem
    exact replaceOne e (fun _ => ⟨v, fun j _ hj => hv ⟨j, by simp [hj]⟩⟩) h _

lemma localRep {m : ℕ} (bound : m + 1 < n) : LocalRep (alg I n) m := by
  classical
  intro s hs X Y ne
  obtain ⟨⟨_,w,t,rfl⟩,diff⟩ := not_forall.mp (mt Set.ext ne)
  by_cases h : ∀ j ∉ s, (w j).1 = j
  · let b : Row I ℤ := fun j => ((w j).1, (w j).2.val)
    refine chart s diff b (weight (t - ∑ j, (b j).2))
      (keyEq (fun _ => rfl) (fun _ _ => by simp [b, Prod.ext_iff, Fin.val_inj]) fun _ => by simp [weight])
      (fun x fx => ?_) (fun i _ x _ => backInt i x _)
    let l j := (insert (x j).1 s).toList.map x
    have mem j : x j ∈ l j := List.mem_map_of_mem (mem_toList.2 (mem_insert.2 (or_iff_not_imp_right.2
      fun hj => ((congrArg Prod.fst (fx j hj)).trans (h j hj)).symm)))
    have lt j : (l j).idxOf (x j) < n := (List.idxOf_lt_length_of_mem (mem j)).trans_le (by
      simp only [l, List.length_map, length_toList]
      exact (card_insert_le _ _).trans (by omega))
    refine ⟨fun j => ((x j).1, ⟨_, lt j⟩), _, keyEq (fun _ => rfl) (fun j k => ?_) fun _ => rfl⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq]
    exact ⟨fun ⟨a, c⟩ => (List.idxOf_inj (mem j)).1 (by simpa only [l, a] using c),
      fun e => by simp only [l, e, and_self]⟩
  · exact chart s diff w (fun _ => t) rfl (fun x _ => ⟨x,t,rfl⟩) fun i hi x fx v u e =>
      replaceOne e (roomSame e) (fun bad => h fun j hj => (congrArg Prod.fst (fx j hj)).symm.trans
        ((e.1 j (hj <| · ▸ hi)).trans (bad j))) _

def colour (n : ℕ) (i c : I) : Set (Atom I n) := {a | a.1.1 i = c}

lemma transport (h : HomOn (alg I n) Set.univ f) {x y : I → U} {i c : I}
    (hx : x ∈ f (colour n i c)) (e : y i = x i) : y ∈ f (colour n i c) := by
  classical
  have all (s : Finset I) : s.piecewise y x ∈ f (colour n i c) := by
    induction s using Finset.induction_on with
    | empty => simpa
    | insert j s _ ih =>
      rw [piecewise_insert]
      by_cases hj : j = i
      · rw [hj, show y i = s.piecewise y x i by simp [piecewise, e], update_eq_self]
        exact ih
      apply monoMap h (show (alg I n).c j (colour n i c) ⊆ colour n i c from
        fun a ⟨b,hb,ab⟩ => (ab.1 i (Ne.symm hj)).trans hb)
      rw [h.cyl j trivial]
      exact ⟨_, ih, fun l hl => by simp [hl]⟩
  simpa using all univ

/- 表示不必完全。只需同时反映有限多个在一个点成立的条件。 -/
lemma force (h : HomOn (alg I n) Set.univ f) (i : I) (z : I → U)
    (inj : Injective z) (hz : ∀ j, z ∈ f (colour n j i)) : Fintype.card I ≤ n := by
  classical
  let C (p : I × I) : Set (Atom I n) := if p.1 = p.2 then colour n p.1 i else ((alg I n).d p.1 p.2)ᶜ
  have : z ∈ f (univ.inf C) := inf_induction (p := (z ∈ f ·))
    ((show f ⊤ = ⊤ by simpa only [h.zero, compl_bot] using h.neg ⊥).ge trivial)
    (fun _ a _ b => (h.meet _ _).ge ⟨a,b⟩) fun p _ => by
      unfold C
      split_ifs with e
      · exact hz _
      rw [h.neg, h.diag _ trivial _ trivial]
      exact fun q => e (inj q)
  obtain ⟨⟨_,w,t,rfl⟩,ha⟩ := Set.nonempty_iff_ne_empty.2
    (show univ.inf C ≠ ⊥ from fun e => h.zero.le (e ▸ this))
  have col j : (w j).1 = i := (if_pos rfl : C (j,j) = colour n j i).le (inf_le (f := C) (mem_univ _) ha)
  have sep : Injective fun j => (w j).2 := fun j k hjk => by
    by_contra ne
    have := (if_neg ne : C (j,k) = ((alg I n).d j k)ᶜ).le (inf_le (f := C) (mem_univ (j,k)) ha)
    exact this (Prod.ext ((col j).trans (col k).symm) hjk)
  simpa using Fintype.card_le_of_injective _ sep

lemma impossible (i : I) (v : Fin n) (big : n < Fintype.card I)
    (labels : I ↪ ℤ) : ¬ Representable (alg I n) := by
  classical
  let w : Row I (Fin n) := fun j => (j,v)
  let a (j : I) : Atom I n := ⟨key w (labels j),w,labels j,rfl⟩
  have distinct : Injective a := fun j k eq => labels.injective
    ((congrArg (fun b : Atom I n => b.1.2.2 (labels j)) eq).mp ⟨rfl, fun _ => rfl⟩).1
  intro rep
  obtain ⟨U,f,h,ne⟩ := rep {a i} ⊥ (Set.singleton_ne_empty _)
  rw [h.zero] at ne
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.2 ne
  have pick j : ∃ y ∈ f {a j}, Away i x y :=
    (h.cyl i trivial {a j}).le (monoMap h (Set.singleton_subset_iff.2
      (show a i ∈ (alg I n).c i {a j} from ⟨a j,rfl,fun _ _ => rfl,fun _ _ _ _ => .rfl⟩)) hx)
  choose y hy ay using pick
  have inj : Injective fun j => y j i := fun j k eq => by
    have e : y j = y k := funext fun l =>
      if hl : l = i then hl ▸ eq else (ay j l hl).symm.trans (ay k l hl)
    by_contra bad
    have both : y j ∈ f ({a j} ⊓ {a k}) := (h.meet _ _).ge ⟨hy j, e ▸ hy k⟩
    exact h.zero.le ((Set.disjoint_singleton.2 (distinct.ne bad)).eq_bot ▸ both)
  refine big.not_ge (force h i _ inj fun j => ?_)
  have ci : y j ∈ f (colour n i i) :=
    monoMap h (Set.singleton_subset_iff.2 (show a j ∈ colour n i i from rfl)) (hy j)
  refine transport h (x := fun _ => y j i) (monoMap h
    (show colour n i i ⊓ (alg I n).d i j ⊆ colour n j i from ?_)
    ((h.meet _ _).ge ⟨transport h ci rfl, (h.diag _ trivial _ trivial).ge rfl⟩)) rfl
  rintro ⟨_,w',t',rfl⟩ ⟨ha,hij⟩
  exact (congrArg Prod.fst (show w' i = w' j from hij)).symm.trans ha

end SplitCA

open SplitCA
theorem OMA.solution : type_of% @OMA.S_mo_455028_c2.main := by
  rintro ⟨book,defines⟩
  let m := (book.map Schema.arity).sum + 3
  have L : LocalRep (alg (Fin (m+3)) (m+2)) m := localRep (by omega)
  exact impossible 0 0 (by simp) ⟨_, Nat.cast_injective.comp Fin.val_injective⟩
    ((defines _ _ _ (localCA (Nat.le_add_left 3 _) L)).2 fun e he => transfer L e
      ((List.le_sum_of_mem (List.mem_map_of_mem he)).trans (Nat.le_add_right _ _)) fun U =>
      (defines _ _ _ (square _ U)).1
        (fun _ _ ne => ⟨U, id, ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ne⟩) e he)
end
