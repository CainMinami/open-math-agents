import OMAStatements.S_mo_432230_c2

namespace Caterpillar
open OMA.S_mo_432230_c2
noncomputable section

/-- 对每种分支只保留两个最大得分及其顶点数。 -/
def compress (p : Profile) : State :=
  ⟨p.vertices, p.arms.sup id, p.covers.sup id⟩

lemma shift (s : Finset ℕ) (hs : s.Nonempty) (k : ℕ) :
    (s.image (k + ·)).sup id = k + s.sup id := by
  rw [Finset.sup_image]
  apply le_antisymm
  · exact Finset.sup_le fun i hi => Nat.add_le_add_left (Finset.le_sup (f := id) hi) k
  · obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup s hs id
    rw [h]
    exact Finset.le_sup (f := id ∘ (k + ·)) hi

lemma arm_max (s : Multiset Profile) :
    (extensions s).sup id = oneArm (s.map compress) := by
  classical
  simp [extensions, oneArm, Finset.sup_biUnion, Multiset.toFinset_map,
    Finset.sup_image, Function.comp_def, compress]

lemma split_map (s : Multiset Profile) :
    (s.map compress).antidiagonal =
      s.antidiagonal.map (Prod.map (Multiset.map compress) (Multiset.map compress)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.antidiagonal_cons, ih,
      Multiset.map_add, Multiset.map_map]
    congr 1 <;> apply congrArg (fun f => Multiset.map f s.antidiagonal) <;>
      funext p <;> rcases p with ⟨l, r⟩ <;> simp [Prod.map]

lemma ext_nonempty (s : Multiset Profile) : (extensions s).Nonempty :=
  ⟨0, by simp [extensions]⟩

lemma pairs_nonempty (s : Multiset Profile) : (pairs s).Nonempty := by
  classical
  refine ⟨0, Finset.mem_biUnion.mpr ⟨(s, 0), ?_, Finset.mem_biUnion.mpr
    ⟨0, by simp [extensions], Finset.mem_image.mpr ⟨0, by simp [extensions], rfl⟩⟩⟩⟩
  simp [Multiset.mem_antidiagonal]

/-- 最优的双臂可以依次选取。两臂不必属于不同的同构类型。 -/
lemma choose_two (s : Multiset State) :
    twoArms s = s.antidiagonal.toFinset.sup (fun p => oneArm p.1 + oneArm p.2) := by
  let score (p : Multiset State × Multiset State) := oneArm p.1 + oneArm p.2
  have bound (l r : Multiset State) (h : l + r = s) :
      oneArm l + oneArm r ≤ s.antidiagonal.toFinset.sup score :=
    Finset.le_sup (f := score) (b := (l,r)) (by simp [h])
  unfold twoArms
  apply le_antisymm
  · apply max_le
    · exact (Nat.le_add_right _ _).trans (bound s 0 (add_zero s))
    · apply Finset.sup_le
      intro a ha
      have hm := Multiset.mem_toFinset.mp ha
      have h : ({a} : Multiset State) + s.erase a = s := by
        rw [Multiset.singleton_add, Multiset.cons_erase hm]
      change a.arm + oneArm (s.erase a) ≤ s.antidiagonal.toFinset.sup score
      rw [← show oneArm {a} = a.arm by simp [oneArm]]
      exact bound {a} (s.erase a) h
  · apply Finset.sup_le
    rintro ⟨l,r⟩ h
    have hs : l + r = s := Multiset.mem_antidiagonal.mp (Multiset.mem_toFinset.mp h)
    subst s
    change oneArm l + oneArm r ≤ _
    by_cases hl : l.toFinset.Nonempty
    · obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup _ hl State.arm
      have hm := Multiset.mem_toFinset.mp ha
      apply le_max_of_le_right
      refine le_trans ?_ (Finset.le_sup (f := fun x => x.arm + oneArm ((l+r).erase x))
        (b := a) (by simp [hm]))
      rw [Multiset.erase_add_left_pos r hm, show oneArm l = a.arm from he]
      apply Nat.add_le_add_left
      exact Finset.sup_le fun b hb => Finset.le_sup (f := State.arm) (b := b)
        (Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (.inr (Multiset.mem_toFinset.mp hb))))
    · have h0 : l = 0 := by simpa using Finset.not_nonempty_iff_eq_empty.mp hl
      subst l
      simp [oneArm]

lemma pair_max (s : Multiset Profile) :
    (pairs s).sup id = twoArms (s.map compress) := by
  classical
  rw [pairs, Finset.sup_biUnion, choose_two, split_map, Multiset.toFinset_map, Finset.sup_image]
  apply Finset.sup_congr rfl
  intro p _
  change ((extensions p.1).biUnion fun a => (extensions p.2).image (a + ·)).sup id =
    oneArm (p.1.map compress) + oneArm (p.2.map compress)
  rw [Finset.sup_biUnion, ← arm_max, ← arm_max]
  simp_rw [shift _ (ext_nonempty p.2)]
  conv_lhs => arg 2; ext a; rw [Nat.add_comm]
  rw [Nat.add_comm]
  simpa only [Finset.sup_image, Function.id_comp] using
    shift _ (ext_nonempty p.1) ((extensions p.2).sup id)

lemma cover_max (b : ℕ) (s : Multiset Profile) :
    (retained b s).sup id = optimum b (s.map compress) := by
  classical
  rw [retained, Finset.sup_union, shift _ (pairs_nonempty s), pair_max,
    Finset.sup_biUnion, optimum, Multiset.toFinset_map, Finset.sup_image]
  rfl

lemma plant_eq (s : Multiset Profile) :
    compress (plant s) = advance (s.map compress) := by
  unfold compress plant advance
  simp only [Multiset.map_map, Multiset.card_map, shift _ (ext_nonempty s),
    arm_max, cover_max]
  rfl

def tally (L : Layer) : State →₀ ℕ :=
  ∑ t : L.Shape, Finsupp.single (compress (L.profile t)) 1

lemma monomial_prod {ι : Type} (A : Finset ι) (m : ι → Multiset State) :
    (∏ i ∈ A, (AddMonoidAlgebra.single (m i) 1 : Series)) =
      AddMonoidAlgebra.single (∑ i ∈ A, m i) 1 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha,
      AddMonoidAlgebra.single_mul_single, one_mul]

/-- 截断只需在小于等于目标次数的系数上保持一致。 -/
def agrees (n : ℕ) (p q : Series) : Prop :=
  ∀ s, weight s ≤ n → p.coeff s = q.coeff s

lemma mul_agrees {n : ℕ} {p p' q q' : Series} (hp : agrees n p p') (hq : agrees n q q') :
    agrees n (truncate n (p * q)) (p' * q') := by
  intro s hs
  change (p * q).coeff.filter (fun x => weight x ≤ n) s = _
  rw [Finsupp.filter_apply, if_pos hs]
  have ht : ∀ {t : Multiset State × Multiset State},
      t ∈ s.antidiagonal.toFinset ↔ t.1 + t.2 = s := by simp
  rw [AddMonoidAlgebra.coeff_mul_antidiag _ _ _ _ ht,
    AddMonoidAlgebra.coeff_mul_antidiag p' q' _ _ ht]
  apply Finset.sum_congr rfl
  intro t h
  have hw : weight t.1 + weight t.2 ≤ n := by
    rw [← ht.mp h] at hs
    simpa [weight] using hs
  rw [hp t.1 (by omega), hq t.2 (by omega)]

lemma power_agrees (n : ℕ) (p : Series) (c : ℕ) :
    agrees n (power n p c) (p ^ c) := by
  induction c using Nat.binaryRec' with
  | zero => simp [power, agrees]
  | bit b k h ih =>
    have sq := mul_agrees ih ih
    unfold power at *
    rw [Nat.bits_append_bit k b h, List.foldr_cons]
    cases b with
    | false =>
      rw [show Nat.bit false k = k + k by simp [Nat.bit, two_mul], pow_add]
      exact sq
    | true =>
      rw [show Nat.bit true k = k + k + 1 by simp [Nat.bit, two_mul], pow_succ, pow_add]
      exact mul_agrees sq (fun _ _ => rfl)

def fullProduct (n : ℕ) (H : State →₀ ℕ) : Series :=
  H.prod fun a c => factor n a ^ c

lemma product_agrees (n : ℕ) (H : State →₀ ℕ) :
    agrees n (eulerProduct n H) (fullProduct n H) := by
  unfold eulerProduct fullProduct Finsupp.prod
  rw [← Finset.prod_map_toList]
  induction H.support.toList with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.map_cons, List.prod_cons]
    exact mul_agrees (power_agrees _ _ _) ih

open Classical in
/-- 将相同状态的幂按树形展开。每个重数向量贡献一个单项式，系数为一。 -/
lemma expand (n : ℕ) (L : Layer) :
    (fullProduct n (tally L)).coeff =
      ∑ f : Forest n L, Finsupp.single ((branches f).map compress) 1 := by
  classical
  let z (a : State) (k : Fin (n+1)) : Series :=
    AddMonoidAlgebra.single (Multiset.replicate k.val a) 1
  change ((∑ t : L.Shape, Finsupp.single (compress (L.profile t)) (1 : ℕ)).prod
    (fun a c => (∑ k, z a k) ^ c)).coeff = _
  rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp_rw [Finsupp.prod_single_index (h := fun a (c : ℕ) => (∑ k, z a k) ^ c) (pow_zero _), pow_one]
  rw [Fintype.prod_sum (fun t k => z (compress (L.profile t)) k), AddMonoidAlgebra.coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  unfold z
  rw [monomial_prod, AddMonoidAlgebra.coeff_single]
  unfold branches
  rw [← Multiset.mapAddMonoidHom_apply, map_sum]
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_replicate]

open Classical in
/-- 对超出顶点预算的项取零时，按系数求和等于按重数向量求和。 -/
lemma collect {M : Type} [AddCommMonoid M] (n : ℕ) (L : Layer)
    (w : Multiset State → ℕ → M) (h0 : ∀ s, w s 0 = 0)
    (ha : ∀ s a b, w s (a + b) = w s a + w s b)
    (hw : ∀ s, n < weight s → ∀ c, w s c = 0) :
    (eulerProduct n (tally L)).coeff.sum w =
      ∑ f : Forest n L, w ((branches f).map compress) 1 := by
  have cut (p : Series) : p.coeff.sum w = (truncate n p).coeff.sum w := by
    change p.coeff.sum w = (p.coeff.filter (fun s => weight s ≤ n)).sum w
    rw [Finsupp.sum, Finsupp.sum, Finsupp.support_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finsupp.filter_apply]
    split
    · rfl
    · exact hw _ (by omega) _
  have he : (truncate n (eulerProduct n (tally L))).coeff =
      (truncate n (fullProduct n (tally L))).coeff := by
    ext s
    change (Finsupp.filter _ _ : Multiset State →₀ ℕ) s = (Finsupp.filter _ _ : Multiset State →₀ ℕ) s
    rw [Finsupp.filter_apply, Finsupp.filter_apply]
    split
    · exact product_agrees n _ s (by assumption)
    · rfl
  rw [cut, he, ← cut, expand, ← Finsupp.sum_finsetSum_index h0 ha]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.sum_single_index (h0 _)

/-- 按高度归纳，证明生成函数递推得到各状态的精确树形个数。 -/
lemma distribution (n h : ℕ) : histogram n h = tally (rooted n h) := by
  classical
  induction h with
  | zero =>
    rw [histogram, rooted, tally]
    exact (Finset.sum_of_isEmpty _).symm
  | succ h ih =>
    rw [histogram, ih, collect, rooted]
    · let L := rooted n h
      let P (f : Forest n L) := (plant (branches f)).vertices ≤ n
      let g (f : Forest n L) := Finsupp.single (compress (plant (branches f))) (1 : ℕ)
      simp_rw [← plant_eq]
      change (∑ f : Forest n L, if P f then g f else 0) = tally (grow n L)
      rw [← Finset.sum_filter]
      let _ : Fintype {f // P f} := (grow n L).ft
      exact Finset.sum_subtype _ (p := P) (fun f => by simp) g
    · intro s
      simp
    · intro s a b
      split <;> simp [Finsupp.single_add]
    · intro s hs c
      have hh : ¬(advance s).size ≤ n := by
        change ¬weight s + 1 ≤ n
        omega
      simp [hh]

open Classical in
lemma moment_eq (n : ℕ) (b : Bool) (g : ℕ → ℚ) :
    moment n b g =
      ∑ f : Forest n (rooted n n) with central n ((branches f).map Profile.vertices) ∧
        (b = false ∨ 0 < deletion n (branches f)), g (deletion n (branches f)) := by
  rw [moment, distribution, collect, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro f _
    simp only [deletion, cover_max, Multiset.map_map, Nat.cast_one, one_mul]
    rfl
  · intro s
    simp
  · intro s a c
    dsimp only
    split <;> simp [add_mul]
  · intro s hs c
    have hh : ¬central n (s.map State.size) := by
      unfold central
      unfold weight at hs
      omega
    simp [hh]

end
end Caterpillar

open OMA.S_mo_432230_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_432230_c2.main := by
  intro n _ b
  rw [expected, Caterpillar.moment_eq, Caterpillar.moment_eq]
  simp [freeMean]
