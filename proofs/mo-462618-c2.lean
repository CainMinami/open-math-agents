import OMAStatements.S_mo_462618_c2
open OMA.S_mo_462618_c2
namespace GlobeProof
variable {m n f : ℕ} {R : Type} [Ring R] {G : Type} [Group G]

private def normal (m n f : ℕ) : ℕ → Option (Letter m n f) → Finset (List (Letter m n f))
  | 0, _ => {[]}
  | d+1, p => insert [] (Finset.univ.biUnion fun a : Letter m n f =>
      if allowed p a then (normal m n f d (some a)).image (a :: ·) else ∅)

private theorem size_normal (d : ℕ) (p : Option (Letter m n f)) :
    (normal m n f d p).card ≤ count m n f d p := by
  induction d generalizing p with
  | zero => simp [normal, count]
  | succ d ih =>
    rw [normal, count, add_comm 1]
    refine (Finset.card_insert_le ..).trans (Nat.add_le_add_right ?_ 1)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro a _
    split
    · exact Finset.card_image_le.trans (ih _)
    · simp

private theorem cons_mem {d : ℕ} {p : Option (Letter m n f)}
    {a : Letter m n f} {w : List (Letter m n f)} :
    a :: w ∈ normal m n f (d+1) p ↔ allowed p a ∧ w ∈ normal m n f d (some a) := by
  rw [normal, Finset.mem_insert, Finset.mem_biUnion]
  constructor
  · rintro (h | ⟨b,_,hb⟩)
    · contradiction
    split at hb
    · rename_i h
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hb
      cases he
      exact ⟨h,hu⟩
    · simp at hb
  · rintro ⟨h,hw⟩
    refine .inr ⟨a, Finset.mem_univ _, ?_⟩
    rw [if_pos h]
    exact Finset.mem_image.mpr ⟨w,hw,rfl⟩

private theorem short {w : List (Letter m n f)} {d : ℕ} {p : Option (Letter m n f)}
    (h : w ∈ normal m n f d p) : w.length ≤ d := by
  induction d generalizing w p with
  | zero => simp [normal] at h; simp [h]
  | succ d ih =>
    cases w with
    | nil => simp
    | cons a w => exact Nat.succ_le_succ (ih (cons_mem.mp h).2)

private theorem vcons {M : Type} [Monoid M] {α : Type} (g : α → M) (a : α) (w : List α) :
    value g (a :: w) = g a * value g w := by simp [value]

private def rankL : Letter m n f → ℕ
  | .inl (i,j) => i.val * n + j.val
  | .inr _ => 0

/-- 把禁用的相邻对改写成首字母更小的项。同列时单独使用交换关系。 -/
private theorem straighten {x : Letter m n f → R} (hx : Manin x)
    (P : AddSubgroup R) (a b : Letter m n f) (z : R)
    (bad : ¬ allowed (some a) b)
    (sm : ∀ c e, rankL c < rankL a → x c * x e * z ∈ P) :
    x a * x b * z ∈ P := by
  rcases a with ⟨i,j⟩ | a <;> rcases b with ⟨k,l⟩ | b <;> simp [allowed] at bad
  obtain ⟨hki, hlj⟩ := bad
  have smaller (r : Fin n) : rankL (f := f) (.inl (k,r)) < rankL (.inl (i,j) : Letter m n f) := by
    have h := Nat.mul_le_mul_right n (show k.val + 1 ≤ i.val from hki)
    rw [Nat.add_mul, one_mul] at h
    simp only [rankL]
    omega
  rcases hlj.eq_or_lt with he | hl
  · subst l
    rw [(hx.1 i k j).eq]
    exact sm _ _ (smaller j)
  · have hr := hx.2 i k j l
    rw [sub_eq_iff_eq_add.mp hr, add_mul, sub_mul]
    refine P.add_mem (P.sub_mem (sm _ _ (smaller j)) (sm _ _ ?_)) (sm _ _ (smaller l))
    exact Nat.add_lt_add_left (show l.val < j.val from hl) _

private theorem nil_mem (d : ℕ) (p : Option (Letter m n f)) : [] ∈ normal m n f d p := by
  cases d <;> simp [normal]

private theorem span_normal {x : Letter m n f → R} (hx : Manin x)
    (d : ℕ) (P : AddSubgroup R) (hp : ∀ w ∈ normal m n f d none, value x w ∈ P)
    (w : List (Letter m n f)) (hw : w.length ≤ d) : value x w ∈ P := by
  induction d generalizing P w with
  | zero =>
    have : w = [] := by simpa using hw
    subst w
    exact hp _ (nil_mem _ _)
  | succ d ih =>
    have step (r : ℕ) (a : Letter m n f) (ha : rankL a < r)
        (u : List (Letter m n f)) (hu : u.length ≤ d) : x a * value x u ∈ P := by
      induction r generalizing a u with
      | zero => omega
      | succ r ihr =>
        refine ih (P.comap (AddMonoidHom.mulLeft (x a))) ?_ u hu
        intro v hv
        change x a * value x v ∈ P
        rw [← vcons]
        by_cases ok : v ∈ normal m n f d (some a)
        · exact hp _ (cons_mem.mpr ⟨rfl,ok⟩)
        cases v with
        | nil => exact (ok (nil_mem _ _)).elim
        | cons b v =>
          have bad : ¬ allowed (some a) b := by
            intro h
            cases d with
            | zero => simp [normal] at hv
            | succ d => exact ok (cons_mem.mpr ⟨h,(cons_mem.mp hv).2⟩)
          rw [vcons, vcons, ← mul_assoc]
          apply straighten hx P a b _ bad
          intro c e hc
          rw [mul_assoc, ← vcons]
          exact ihr c (by omega) (e :: v) (by simpa using short hv)
    cases w with
    | nil => exact hp _ (nil_mem _ _)
    | cons a u =>
      rw [vcons]
      exact step _ a (Nat.lt_succ_self _) u (Nat.le_of_succ_le_succ hw)

private theorem delta_prod (u v : G) : delta u * delta v = delta (u * v) := by
  simp [delta, MonoidAlgebra.single_mul_single]

private theorem delta_value (g : Letter m n f → G) (w : List (Letter m n f)) :
    value (delta ∘ g) w = delta (value g w) := by
  induction w with
  | nil => exact MonoidAlgebra.one_def
  | cons a w ih => rw [vcons, vcons g, ih]; exact delta_prod _ _

/-- 检查每个基向量的系数，把加法生成性质转化为群元素的覆盖性质。 -/
private theorem group_bound (d : ℕ) (g : Letter m n f → G) (hg : Manin (delta ∘ g)) :
    (ball g d).Finite ∧ (ball g d).ncard ≤ count m n f d none := by
  classical
  let S := (normal m n f d none).image (value g)
  let P : AddSubgroup (MonoidAlgebra ℤ G) :=
    { carrier := {x | ∀ u ∉ S, x.coeff u = 0}
      zero_mem' := by intros u _; simp
      add_mem' := by
        intro x y hx hy u hu
        simp [MonoidAlgebra.coeff_add, hx u hu, hy u hu]
      neg_mem' := by
        intro x hx u hu
        simp [MonoidAlgebra.coeff_neg, hx u hu] }
  have hp : ∀ w ∈ normal m n f d none, value (delta ∘ g) w ∈ P := by
    intro w hw
    rw [delta_value]
    intro u hu
    have hne : value g w ≠ u := fun he => hu (Finset.mem_image.mpr ⟨w,hw,he⟩)
    simp [delta, hne]
  have sub : ball g d ⊆ (S : Set G) := by
    rintro _ ⟨w,hw,rfl⟩
    by_contra h
    have hz := span_normal hg d P hp w hw
    rw [delta_value] at hz
    have hh := hz (value g w) h
    simp [delta] at hh
  refine ⟨S.finite_toSet.subset sub, (Set.ncard_le_ncard sub S.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (size_normal _ _)

section Globe
variable {A B : ℕ} [NeZero B]

private theorem rotComm (i k : Fin (A+1)) (t u : Fin (2*B)) :
    Commute (rotate i t) (rotate k u) := by
  show rotate i t * rotate k u = rotate k u * rotate i t
  ext ⟨a,b⟩ : 1
  by_cases hi : a = i <;> by_cases hk : a = k <;>
    simp only [Equiv.Perm.mul_apply, rotate, Equiv.coe_fn_mk, hi, hk, if_true, if_false,
      add_right_comm] <;> simp_all [add_right_comm]

private theorem globeManin :
    Manin (delta ∘ (gen : Move A B → Equiv.Perm (Tile A B))) := by
  have h (i k : Fin ((A+1)*2)) (j l : Fin 1) :
      Commute (delta (gen (A := A) (B := B) (.inl (i,j))))
        (delta (gen (A := A) (B := B) (.inl (k,l)))) := by
    unfold Commute SemiconjBy
    rw [delta_prod, delta_prod]
    exact congrArg delta (rotComm _ _ _ _).eq
  refine ⟨fun i k j => h i k j j, ?_⟩
  intro i k j l
  simp only [Function.comp_apply, (h i k j l).eq, (h k i j l).eq, sub_self]

private def startRow : Option (Move A B) → Fin ((A+1)*2)
  | some (.inl (i,_)) => i
  | _ => 0

omit [NeZero B] in
private theorem specialize_count (d : ℕ) (p : Option (Move A B)) :
    count ((A+1)*2) 1 (2*B) d p = globeCount A B d (startRow p) := by
  induction d generalizing p with
  | zero => simp [count, globeCount]
  | succ d ih =>
    rw [count, globeCount, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have rot (i : Fin ((A+1)*2)) (j : Fin 1) :
        allowed p (.inl (i,j)) = true ↔ startRow p ≤ i := by
      rcases p with _ | (⟨k,l⟩ | b)
      · simp [allowed, startRow]
      · rw [Subsingleton.elim l j]
        simp [allowed, startRow]
      · simp [allowed, startRow]
    have free (b : Fin (2*B)) : allowed p (.inr b) = true := by
      rcases p with _ | (⟨k,l⟩ | u) <;> rfl
    simp [rot, free, ih, startRow, Finset.sum_const]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · exact (if_pos h).symm
    · exact (if_neg h).symm

private theorem upper (A B : ℕ) [NeZero B] (d : ℕ) :
    (ball (gen (A := A) (B := B)) d).ncard ≤ globeCount A B d 0 := by
  exact (group_bound d _ (globeManin (A := A) (B := B))).2.trans_eq
    (specialize_count (A := A) (B := B) d none)

private abbrev Mark (A B : ℕ) := Fin (A+1) × Fin B

private def tile (p : Mark A B) : Tile A B :=
  (p.1, ⟨p.2.val, by omega⟩)

/-- 先把所选位置转至零经度，再翻转。此时对面行含有所选拼块，
且不含本行先前标记的拼块和其他行的任何标记拼块。 -/
private def setupMove (p : Mark A B) : Equiv.Perm (Tile A B) :=
  flip 0 * (rotate p.1 (tile p).2)⁻¹

private def kick (p : Mark A B) (t : Fin (2*B)) : Equiv.Perm (Tile A B) :=
  (setupMove p)⁻¹ * (rotate p.1.rev t * setupMove p)

private theorem distinct (p : Mark A B) (hp : p.1.rev ≠ p.1) :
    Function.Injective (fun t => kick p t (tile p)) := by
  have e : (setupMove p (tile p)).1 = p.1.rev := by
    change (turn 0 (if (tile p).1 = p.1 then ((tile p).1, (tile p).2 - (tile p).2)
      else tile p)).1 = _
    rw [if_pos (show (tile p).1 = p.1 from rfl), sub_self, turn, if_pos ⟨hp, by simp [NeZero.pos B]⟩]
    rfl
  intro t u h
  simp only [kick, Equiv.Perm.mul_apply] at h
  have hr := ((setupMove p)⁻¹).injective h
  simp [rotate, e] at hr
  exact hr

private theorem fixed (p q : Mark A B) (hp : p.1.rev ≠ p.1) (t : Fin (2*B))
    (h : q.1 ≠ p.1 ∨ q.2 < p.2) : kick p t (tile q) = tile q := by
  have ha : (setupMove p (tile q)).1 ≠ p.1.rev := by
    change (turn 0 (if q.1 = p.1 then (q.1, (tile q).2 - (tile p).2)
      else tile q)).1 ≠ _
    split
    · rename_i he
      have lt : q.2.val < p.2.val := h.resolve_left (not_not.mpr he)
      have large : B ≤ ((tile q).2 - (tile p).2).val := by
        simp only [Fin.val_sub, tile]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [turn, if_neg (by simp [large.not_gt])]
      change q.1 ≠ p.1.rev
      rw [he]
      exact hp.symm
    · rename_i he
      rw [turn]
      split
      · intro hrev
        apply he
        simpa [tile] using congrArg Fin.rev hrev
      · rename_i hn
        intro eq
        apply hn
        change q.1.rev ≠ q.1 ∧ ((tile q).2 - 0).val < B
        rw [sub_zero]
        exact ⟨by rw [show q.1 = p.1.rev from eq, Fin.rev_rev]; exact hp.symm, q.2.isLt⟩
  have er : rotate p.1.rev t (setupMove p (tile q)) = setupMove p (tile q) := if_neg ha
  simp only [kick, Equiv.Perm.mul_apply, er]
  exact (setupMove p).symm_apply_apply _

private def reached (g : Equiv.Perm (Tile A B)) : Prop :=
  ∃ w : List (Move A B), value gen w = g

open scoped Fin.CommRing in
private theorem reach_rot (i : Fin (A+1)) (t : Fin (2*B)) : reached (rotate i t) := by
  let a : Move A B := .inl (finProdFinEquiv (i, (0 : Fin 2)), 0)
  have ha : gen a = rotate i 1 := by simp [a, gen]
  have powers (n : ℕ) : reached (rotate i (Nat.cast n : Fin (2*B))) := by
    induction n with
    | zero =>
      refine ⟨[], ?_⟩
      ext p : 1
      simp [value, rotate]
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      refine ⟨a :: w, ?_⟩
      rw [vcons, ha, hw]
      ext p : 1
      by_cases h : p.1 = i <;> simp [rotate, h, add_assoc]
  simpa using powers t.val

private theorem reach_mul {u v : Equiv.Perm (Tile A B)} (hu : reached u) (hv : reached v) :
    reached (u * v) := by
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  exact ⟨w ++ v, by simp [value]⟩

private theorem reach_kick (p : Mark A B) (t : Fin (2*B)) : reached (kick p t) := by
  have hf : reached (flip (A := A) (B := B) 0) :=
    ⟨[.inr 0], by simp [value, gen]⟩
  have hr : reached (rotate p.1 (tile p).2)⁻¹ := by
    have e : (rotate p.1 (tile p).2)⁻¹ = rotate p.1 (-(tile p).2) := by
      ext q : 1
      by_cases h : q.1 = p.1 <;> simp [rotate, h, sub_eq_add_neg]
    rw [e]
    exact reach_rot _ _
  have hi : reached (setupMove p)⁻¹ := by
    rw [setupMove, mul_inv_rev, inv_inv]
    exact reach_mul (reach_rot _ _) hf
  exact reach_mul hi (reach_mul (reach_rot _ _) (reach_mul hf hr))

/-- 选取经度最小的标记。其余操作都固定它，故从它的像就能恢复第一步的选择。 -/
private theorem family (s : Finset (Mark A B))
    (valid : ∀ p ∈ s, p.1.rev ≠ p.1) :
    ∃ C : Finset (Equiv.Perm (Tile A B)), C.card = (2*B)^s.card ∧
      (∀ g ∈ C, reached g) ∧
      ∀ q : Mark A B, (∀ p ∈ s, q.1 ≠ p.1 ∨ q.2 < p.2) →
        ∀ g ∈ C, g (tile q) = tile q := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | h
    · refine ⟨{1}, by simp, ?_, ?_⟩
      · intro g hg
        obtain rfl := Finset.mem_singleton.mp hg
        exact ⟨[],rfl⟩
      · simp
    obtain ⟨p,hp,hm⟩ := s.exists_min_image Prod.snd h
    obtain ⟨C,hC,hr,hf⟩ := ih _ (Finset.erase_ssubset hp)
      (fun q hq => valid q (Finset.mem_of_mem_erase hq))
    have fp : ∀ g ∈ C, g (tile p) = tile p := by
      apply hf
      intro q hq
      obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hq
      by_cases he : p.1 = q.1
      · exact Or.inr ((hm q hs).lt_of_ne fun h2 => hne (Prod.ext he.symm h2.symm))
      · exact Or.inl he
    let U := (Finset.univ : Finset (Fin (2*B))) ×ˢ C
    let act : Fin (2*B) × Equiv.Perm (Tile A B) → Equiv.Perm (Tile A B) :=
      fun z => kick p z.1 * z.2
    refine ⟨U.image act, ?_, ?_, ?_⟩
    · have inj : Set.InjOn act ↑U := by
        rintro ⟨t,g⟩ hg ⟨u,k⟩ hk e
        have et := congrArg (fun x : Equiv.Perm (Tile A B) => x (tile p)) e
        simp only [act, Equiv.Perm.mul_apply, fp g (Finset.mem_product.mp hg).2,
          fp k (Finset.mem_product.mp hk).2] at et
        have ht : t = u := distinct p (valid p hp) et
        subst u
        exact Prod.ext rfl (mul_left_cancel (show kick p t * g = kick p t * k from e))
      rw [Finset.card_image_iff.mpr inj, Finset.card_product, Finset.card_fin, hC,
        ← Finset.card_erase_add_one hp, pow_succ, mul_comm]
    · intro x hx
      obtain ⟨⟨t,g⟩,hg,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w,hw⟩ := reach_kick p t
      obtain ⟨v,hv⟩ := hr g (Finset.mem_product.mp hg).2
      refine ⟨w ++ v, ?_⟩
      rw [show value gen (w ++ v) = value gen w * value gen v by simp [value], hw, hv]
    · intro q hq x hx
      obtain ⟨⟨t,g⟩,hg,rfl⟩ := Finset.mem_image.mp hx
      have eg := hf q (fun r h => hq r (Finset.mem_of_mem_erase h)) g
        (Finset.mem_product.mp hg).2
      change kick p t (g (tile q)) = tile q
      rw [eg, fixed p q (valid p hp) t (hq p hp)]

private theorem volume {d : ℕ} (hd : covers A B d) :
    (2*B) ^ (B * (2*((A+1)/2))) ≤ globeCount A B d 0 := by
  let rows := Finset.univ.filter (fun i : Fin (A+1) => i.rev ≠ i)
  have nr : 2*((A+1)/2) ≤ rows.card := by
    let mid := Finset.univ.filter (fun i : Fin (A+1) => ¬ i.rev ≠ i)
    have total : rows.card + mid.card = A+1 := by
      unfold rows mid
      rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
    have center (i : Fin (A+1)) (hi : i ∈ mid) : A = 2*i.val := by
      have eq := not_not.mp (Finset.mem_filter.mp hi).2
      have e := congrArg Fin.val eq
      rw [Fin.val_rev] at e
      omega
    rcases mid.eq_empty_or_nonempty with e | ⟨i,hi⟩
    · rw [e, Finset.card_empty] at total
      omega
    · have one : mid.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        have := center x hx
        have := center y hy
        apply Fin.ext
        omega
      have := center i hi
      omega
  obtain ⟨C,hC,hr,_⟩ := family (rows ×ˢ (Finset.univ : Finset (Fin B)))
    (fun _ hp => (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2)
  have sub : (C : Set (Equiv.Perm (Tile A B))) ⊆ ball gen d := by
    intro g hg
    obtain ⟨w,rfl⟩ := hr g hg
    exact hd w
  have h := (Set.ncard_le_ncard sub).trans (upper A B d)
  rw [Set.ncard_coe_finset, hC, Finset.card_product, Finset.card_fin, mul_comm rows.card] at h
  exact (Nat.pow_le_pow_right (by have := NeZero.pos B; omega) (Nat.mul_le_mul_left B nr)).trans h

private theorem has_radius (A B : ℕ) [NeZero B] : {d | covers A B d}.Nonempty := by
  classical
  let T := {g : Equiv.Perm (Tile A B) // reached g}
  let w : T → List (Move A B) := fun g => Classical.choose g.property
  obtain ⟨d,hd⟩ := (Set.finite_range (fun g : T => (w g).length)).bddAbove
  refine ⟨d, ?_⟩
  intro v
  let x : T := ⟨value gen v, v, rfl⟩
  exact ⟨w x, hd (Set.mem_range_self x), Classical.choose_spec x.property⟩

omit [NeZero B] in
/-- 限制首个旋转的最小编号不会增加计数。 -/
private theorem unrestricted (d : ℕ) (i : Fin ((A+1)*2)) :
    globeCount A B d i ≤ globeCount A B d 0 := by
  cases d with
  | zero => simp [globeCount]
  | succ d =>
    rw [globeCount, globeCount]
    apply Nat.add_le_add_left
    apply Nat.add_le_add_right
    apply Finset.sum_le_sum
    intro j _
    simp only [Fin.zero_le, if_true]
    split <;> simp

omit [NeZero B] in
private theorem pos_count (A B d : ℕ) : 1 ≤ globeCount A B d 0 := by
  cases d <;> rw [globeCount]
  omega

omit [NeZero B] in
/-- 在第 k 个字母后截断规范词，切口处的约束可以去掉。 -/
private theorem split_count (k d : ℕ) (i : Fin ((A+1)*2)) :
    globeCount A B (k+d) i ≤ globeCount A B k i * globeCount A B d 0 := by
  induction k generalizing i with
  | zero => simpa [globeCount] using unrestricted (B := B) d i
  | succ k ih =>
    rw [Nat.succ_add, globeCount]
    conv =>
      rhs
      rw [globeCount, add_mul 1, one_mul, add_mul _ (2*B * _), Finset.sum_mul,
        mul_assoc (2*B)]
    refine Nat.add_le_add (pos_count _ _ _) (Nat.add_le_add (Finset.sum_le_sum ?_)
      (Nat.mul_le_mul_left _ (ih 0)))
    intro j _
    split
    · exact ih j
    · simp

omit [NeZero B] in
private theorem count_one (i : Fin ((A+1)*2)) :
    globeCount A B 1 i = 1 + (((A+1)*2 - i.val) + 2*B) := by
  rw [globeCount, globeCount, mul_one]
  have eq : Finset.univ.filter (fun j => i ≤ j) = Finset.Ici i := by ext; simp
  simp [globeCount, Finset.sum_boole, eq, Fin.card_Ici]

omit [NeZero B] in
private theorem count_two (A B : ℕ) : globeCount A B 2 0 = pairBase A B := by
  let r := (A+1)*2
  have sum : (∑ i : Fin r, globeCount A B 1 i) + r*(r-1)/2 = r * (1+(r+2*B)) := by
    have e : (∑ i : Fin r, i.val) = r*(r-1)/2 :=
      (Fin.sum_univ_eq_sum_range (fun n => n) r).trans (Finset.sum_range_id r)
    rw [← e, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, (1+(r+2*B)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [count_one]
        dsimp [r] at *
        omega
      _ = _ := by simp
  rw [globeCount, count_one (B := B) (0 : Fin ((A+1)*2))]
  simp only [Fin.zero_le, if_true, Fin.val_zero, Nat.sub_zero]
  unfold pairBase
  apply Nat.eq_sub_of_add_eq
  change 1 + ((∑ i : Fin r, globeCount A B 1 i) + 2*B * (1+(r+2*B))) +
    r*(r-1)/2 = 1 + (r+2*B) + (r+2*B)^2
  linear_combination sum

private theorem log_bound {D : ℕ} (hd : covers A B D) :
    Nat.clog (pairBase A B) ((2*B) ^ (B * (2*((A+1)/2)))) ≤ (D+1)/2 := by
  have high : 1 < pairBase A B := by
    rw [← count_two, globeCount]
    have hp := Nat.mul_pos (show 0 < 2*B from by have := NeZero.pos B; omega)
      (pos_count A B 1)
    omega
  have blocks (n : ℕ) : globeCount A B (2*n) 0 ≤ pairBase A B ^ n := by
    induction n with
    | zero => simp [globeCount]
    | succ n ih =>
      rw [Nat.mul_succ, add_comm, pow_succ', ← count_two]
      exact (split_count 2 (2*n) 0).trans (Nat.mul_le_mul_left _ (by rw [count_two]; exact ih))
  apply (Nat.clog_le_iff_le_pow high).mpr
  apply le_trans _ (blocks ((D+1)/2))
  apply volume
  intro w
  obtain ⟨v,hv,e⟩ := hd w
  exact ⟨v, by omega, e⟩

end Globe

end GlobeProof

open GlobeProof

theorem OMA.solution : type_of% @OMA.S_mo_462618_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B inst _
    let S := {d | covers A B d}
    have hd : covers A B (sInf S) := Nat.sInf_mem (has_radius A B)
    refine ⟨sInf S, ⟨hd, fun _ h => Nat.sInf_le h⟩, log_bound hd, ?_⟩
    intro d h
    by_contra! le
    have cov : covers A B d := by
      intro w
      obtain ⟨v,hv,e⟩ := hd w
      exact ⟨v,hv.trans le,e⟩
    exact h.not_ge (volume cov)
  · intro m n f d R inst x hx
    refine ⟨normal m n f d none, size_normal _ _, fun _ h => short h, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine span_normal hx d (AddSubgroup.closure
      (value x '' (normal m n f d none : Set (List (Letter m n f))))) ?_ w hw
    intro v hv
    apply AddSubgroup.subset_closure
    exact ⟨v,hv,rfl⟩
  · intro m n f d G inst g hg
    exact group_bound d g hg
