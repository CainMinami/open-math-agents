import OMAStatements.S_mo_346972_c2

/-!
三维证明采用 Will Sawin 在原帖中考虑法向量与点积的思路。
这里把每个射影方向上的代表按重数分层，用关联矩阵的秩给出非零叉积数的下界。
若遗漏非零值 c，则每个法向量 u 给出的仿射平面 u · z = c 都在点集的补集中。
关联数的二阶矩表明补集装不下这么多平面。高维用投影逐次降至三维。

二维把遗漏的值归一化为 1，用同样的二阶矩估计给出上界，再以容斥求精确值。
-/

open Finset Matrix OMA.S_mo_346972_c2

namespace DeterminantBound

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
private lemma space_card (d : ℕ) :
    Fintype.card (Fin d → K) = Fintype.card K ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin]

omit [Fintype K] [DecidableEq K] in
private lemma missing {d : ℕ} {P : Finset (Fin d → K)} :
    values K P ≠ Set.univ ↔ ∃ c : K, c ∉ values K P := by
  simp only [Set.eq_univ_iff_forall, ne_eq, not_forall]

omit [Fintype K] [DecidableEq K] in
private lemma plane_mem {P : Finset (Fin 2 → K)} {c : K} :
    c ∈ values K P ↔ ∃ x ∈ P, ∃ y ∈ P, x 0 * y 1 - x 1 * y 0 = c := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v 0, hv 0, v 1, hv 1, by rw [det_fin_two]; simp [mul_comm]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨![x,y], by intro i; fin_cases i <;> assumption, by
      rw [det_fin_two]; simp [mul_comm]⟩

omit [Fintype K] in
private lemma plane_normalize (P : Finset (Fin 2 → K)) (hp : values K P ≠ Set.univ) :
    ∃ Q : Finset (Fin 2 → K), Q.card = P.card ∧ 1 ∉ values K Q := by
  obtain ⟨c, hc⟩ := missing.mp hp
  by_cases hz : c = 0
  · refine ⟨P, rfl, fun h => ?_⟩
    obtain ⟨x,hx,_⟩ := plane_mem.mp h
    exact hc (plane_mem.mpr ⟨x,hx,x,hx,by rw [hz, mul_comm, sub_self]⟩)
  let f : (Fin 2 → K) → Fin 2 → K := fun x => ![x 0 / c, x 1]
  have hi : Function.Injective f := by
    intro x y h
    funext i
    fin_cases i
    · exact (div_left_inj' hz).mp (congrFun h 0)
    · exact congrFun h 1
  refine ⟨P.image f, card_image_of_injective _ hi, fun h => ?_⟩
  obtain ⟨_, hx, _, hy, he⟩ := plane_mem.mp h
  obtain ⟨x,hpx,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hpy,rfl⟩ := mem_image.mp hy
  refine hc (plane_mem.mpr ⟨x,hpx,y,hpy,?_⟩)
  change x 0 / c * y 1 - x 1 * (y 0 / c) = 1 at he
  field_simp at he
  linear_combination he

/- B 表示未选入的点集。若 B 属于 S e，边 e 的两个端点便都入选。
   逐边排除这些事件后，剩下的 B 正好使其补集漏掉 1。 -/
private lemma count_plane (k : ℕ) (hk : k ≤ Fintype.card K ^ 2) :
    0 < coefficient K k ↔
      ∃ P : Finset (Fin 2 → K), P.card = k ∧ 1 ∉ values K P := by
  let N := Fintype.card K ^ 2
  let S : Finset (Fin 2 → K) → Finset (Finset (Fin 2 → K)) := fun e => eᶜ.powerset
  let W := (edges K).inf fun e => (S e)ᶜ
  let f : Finset (Fin 2 → K) → ℤ := fun B => if B.card = N - k then 1 else 0
  have count (U : Finset (Finset (Fin 2 → K))) :
      ∑ B ∈ U, f B = ((U.filter (fun B => B.card = N - k)).card : ℤ) := by
    simp [f]
  have term (T : Finset (Finset (Fin 2 → K))) :
      (T.inf S).filter (fun B => B.card = N - k) =
        powersetCard (N - k) (T.biUnion id)ᶜ := by
    ext B
    simp only [mem_filter, mem_inf, S, mem_powerset, mem_powersetCard]
    apply and_congr_left'
    simp only [Finset.subset_iff, mem_compl, mem_biUnion, id]
    grind
  have hIE : ((W.filter (fun B => B.card = N - k)).card : ℤ) = coefficient K k := by
    rw [← count]
    unfold W
    rw [inclusion_exclusion_sum_inf_compl]
    unfold coefficient
    apply sum_congr rfl
    intro T _
    rw [count, term, card_powersetCard, card_compl, space_card, zsmul_eq_mul]
    simp [N]
  have good (B : Finset (Fin 2 → K)) : B ∈ W ↔ 1 ∉ values K Bᶜ := by
    simp only [W, mem_inf, mem_compl, S, mem_powerset, edges, forall_mem_image,
      mem_filter, mem_univ, true_and, Prod.forall, plane_mem]
    constructor
    · rintro h ⟨x,hx,y,hy,he⟩
      apply h x y he
      intro z hz
      rw [mem_compl, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hx hz
      · exact hy hz
    · intro h x y he hs
      exact h ⟨x,fun hx => mem_compl.mp (hs hx) (by simp),y,
        fun hy => mem_compl.mp (hs hy) (by simp),he⟩
  rw [← hIE, Int.natCast_pos, card_pos]
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨hw,hb⟩ := mem_filter.mp hB
    refine ⟨Bᶜ, ?_, (good B).mp hw⟩
    rw [card_compl, space_card, hb]
    exact Nat.sub_sub_self hk
  · rintro ⟨P,hp,hm⟩
    refine ⟨Pᶜ, mem_filter.mpr ⟨(good _).mpr (by simpa), ?_⟩⟩
    rw [card_compl, space_card, hp]

/- 同一层中两点恰好共一条线。不同层使用互不相交的线。
   对每层的关联矩阵应用 Fisher 不等式的秩论证。 -/
private lemma fisher {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (a : X → ℕ) (s : X → Finset Y) (many : ∀ x, 1 < (s x).card)
    (pairs : ∀ x z, x ≠ z → (s x ∩ s z).card = if a x = a z then 1 else 0) :
    Fintype.card X ≤ Fintype.card Y := by
  classical
  let v : X → Y → ℚ := fun x y => if y ∈ s x then 1 else 0
  have lin : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let L (x : X) := univ.filter (fun z => a x = a z)
    let b (x : X) : ℚ := ∑ z ∈ L x, c z
    have rel (x : X) : 0 = b x + ((s x).card - 1 : ℚ) * c x := by
      have hv (y : Y) : ∑ z, c z * v z y = 0 := by
        simpa [Finset.sum_apply] using congrFun hc y
      calc
        0 = ∑ y ∈ s x, ∑ z, c z * v z y := by simp [hv]
        _ = ∑ z, c z * ((s x ∩ s z).card : ℚ) := by
          rw [sum_comm]
          apply sum_congr rfl
          intro z _
          rw [← mul_sum]
          simp [v, ← Finset.filter_mem_eq_inter]
        _ = ∑ z, ((if a x = a z then c z else 0) +
              (if x = z then ((s x).card - 1 : ℚ) * c x else 0)) := by
          apply sum_congr rfl
          intro z _
          by_cases e : x = z
          · subst z; simp; ring
          · rw [pairs x z e]; split <;> simp [*]
        _ = _ := by rw [sum_add_distrib]; simp [b, L, sum_filter]
    have pos (x : X) : 0 < ((s x).card - 1 : ℚ) := sub_pos.mpr (by exact_mod_cast many x)
    intro x
    have nonpos : (b x) ^ 2 ≤ 0 := by
      calc
        (b x) ^ 2 = ∑ z ∈ L x, b x * c z := by rw [← mul_sum, sq]
        _ ≤ 0 := by
          apply sum_nonpos
          intro z hz
          have he : a x = a z := (mem_filter.mp hz).2
          have hb : b x = b z := by simp [b, L, he]
          rw [hb, show b z = -(((s z).card - 1 : ℚ) * c z) by linarith [rel z]]
          nlinarith [mul_nonneg (pos z).le (sq_nonneg (c z))]
    have hb : b x = 0 := by nlinarith
    have h := rel x
    rw [hb, zero_add, eq_comm, mul_eq_zero] at h
    exact h.resolve_left (pos x).ne'
  simpa using lin.fintype_card_le_finrank


/- 在同一条过原点的直线上给点编号。编号从零开始，连续且不重复。 -/
private lemma number_fibers {X Z : Type} [Fintype X] [DecidableEq Z] (p : X → Z) :
    ∃ a : X → ℕ, (∀ x, a x < Fintype.card {z // p z = p x}) ∧
      (∀ x y, p x = p y → a x = a y → x = y) ∧
      ∀ l i, i < Fintype.card {z // p z = l} → ∃ x, p x = l ∧ a x = i := by
  let e (l : Z) := Fintype.equivFin {z // p z = l}
  let a (x : X) := (e (p x) ⟨x,rfl⟩).val
  have eq (x : X) (l : Z) (h : p x = l) : a x = (e l ⟨x,h⟩).val := by subst l; rfl
  refine ⟨a, fun x => (e (p x) ⟨x,rfl⟩).isLt, ?_, ?_⟩
  · intro x y h ha
    rw [eq x _ h] at ha
    exact congrArg Subtype.val ((e (p y)).injective (Fin.ext ha))
  · intro l i hi
    obtain ⟨⟨x,h⟩,he⟩ := (e l).surjective ⟨i,hi⟩
    exact ⟨x,h,(eq x l h).trans (congrArg Fin.val he)⟩

private abbrev V (F : Type) := Fin 3 → F

private def perp (x : V K) : Finset (V K) := univ.filter fun y => x ⬝ᵥ y = 0

private lemma ortho {x y : V K} : y ∈ perp x ↔ x ⬝ᵥ y = 0 := by simp [perp]

omit [Fintype K] [DecidableEq K] in
private lemma unit_dot {d : ℕ} {x : Fin d → K} (hx : x ≠ 0) : ∃ w, x ⬝ᵥ w = 1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  exact ⟨Pi.single i (x i)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hi]⟩

omit [Fintype K] [DecidableEq K] in
private lemma scalar_of_cross {x y : V K} (hx : x ≠ 0) (h : x ⨯₃ y = 0) :
    ∃ t : K, y = t • x := by
  obtain ⟨w,hw⟩ := unit_dot hx
  refine ⟨y ⬝ᵥ w, sub_eq_zero.mp ?_⟩
  have e := cross_cross_eq_smul_sub_smul x y w
  rw [h, hw, one_smul, map_zero, LinearMap.zero_apply] at e
  exact e.symm

private lemma perp_of_cross {x y : V K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ⨯₃ y = 0) : perp x = perp y := by
  obtain ⟨t,rfl⟩ := scalar_of_cross hx h
  have ht : t ≠ 0 := by intro e; simp [e] at hy
  ext u
  simp [ortho, smul_dotProduct, ht]

private lemma cross_of_perp {x y : V K} (h : perp x = perp y) : x ⨯₃ y = 0 := by
  by_contra hn
  obtain ⟨w,hw⟩ := unit_dot hn
  rw [dotProduct_comm, triple_product_permutation] at hw
  have h0 : y ⨯₃ w ∈ perp x := h.symm ▸ (ortho.mpr (dot_self_cross y w))
  exact one_ne_zero (hw.symm.trans (ortho.mp h0))

private lemma unique_normal {x z u : V K} (hu : u ≠ 0) (hxz : x ⨯₃ z ≠ 0)
    (hx : u ⬝ᵥ x = 0) (hz : u ⬝ᵥ z = 0) : perp u = perp (x ⨯₃ z) := by
  apply perp_of_cross hu hxz
  rw [cross_cross_eq_smul_sub_smul', hz, dotProduct_comm x u, hx, zero_smul, zero_smul, sub_self]

private def normals (P : Finset (V K)) : Finset (V K) :=
  ((P ×ˢ P).image (fun p => p.1 ⨯₃ p.2)).erase 0

omit [Fintype K] in
private lemma normal_in {P : Finset (V K)} {x y : V K} (hx : x ∈ P) (hy : y ∈ P)
    (h : x ⨯₃ y ≠ 0) : x ⨯₃ y ∈ normals P := by
  exact mem_erase.mpr ⟨h,mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩⟩

private lemma multiplicity {P : Finset (V K)} (hn : ∀ x ∈ P, x ≠ 0)
    (x y : P) (h : (x : V K) ⨯₃ (y : V K) ≠ 0) :
    Fintype.card {z : P // perp z.val = perp x.val} ≤
    Fintype.card {u : normals P // perp u.val = perp (x.val ⨯₃ y.val)} := by
  have scale (z : {z : P // perp z.val = perp x.val}) :
      ∃ t : K, z.val.val = t • x.val :=
    scalar_of_cross (hn _ x.property) (cross_of_perp z.property.symm)
  have mult (t : K) : (t • x.val) ⨯₃ y.val = t • (x.val ⨯₃ y.val) := by
    rw [map_smul, LinearMap.smul_apply]
  have nzero (z : {z : P // perp z.val = perp x.val}) : z.val.val ⨯₃ y.val ≠ 0 := by
    obtain ⟨t,ht⟩ := scale z
    rw [ht, mult]
    exact smul_ne_zero (by intro e; exact hn _ z.val.property (by rw [ht,e,zero_smul])) h
  have same (z : {z : P // perp z.val = perp x.val}) :
      perp (z.val.val ⨯₃ y.val) = perp (x.val ⨯₃ y.val) := by
    apply perp_of_cross (nzero z) h
    obtain ⟨t,ht⟩ := scale z
    rw [ht, mult, map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  apply Fintype.card_le_of_injective
    (fun z => ⟨⟨_,normal_in z.val.property y.property (nzero z)⟩,same z⟩)
  intro z w e
  have eq : z.val.val ⨯₃ y.val = w.val.val ⨯₃ y.val :=
    congrArg (fun u => u.val.val) e
  obtain ⟨t,ht⟩ := scale z
  obtain ⟨s,hs⟩ := scale w
  rw [ht, hs, mult, mult] at eq
  exact Subtype.ext (Subtype.ext (by rw [ht,hs,smul_left_injective K h eq]))


/- 若非零点集张成三维空间，则其非零叉积至少和点一样多。
   每个射影点的第 i 个代表只与每条射影直线的第 i 个法向量配对。
   上面的 multiplicity 保证了连接两点时，总能取到这个编号。 -/
private theorem normals_card (P : Finset (V K)) (hn : ∀ x ∈ P, x ≠ 0)
    (hp : Fintype.card K ^ 2 ≤ P.card)
    (spanP : ∀ u : V K, u ≠ 0 → ∃ z : P, u ⬝ᵥ z.val ≠ 0) :
    P.card ≤ (normals P).card := by
  obtain ⟨a,ha,ia,_⟩ := number_fibers (fun x : P => perp x.val)
  obtain ⟨b,_,ib,sb⟩ := number_fibers (fun u : normals P => perp u.val)
  let s (x : P) := univ.filter (fun u : normals P => b u = a x ∧ x.val ∈ perp u.val)
  have mem (x : P) (u : normals P) :
      u ∈ s x ↔ b u = a x ∧ x.val ∈ perp u.val := by simp [s]
  have line (x y : P) (h : x.val ⨯₃ y.val ≠ 0) :
      ∃ u ∈ s x, perp u.val = perp (x.val ⨯₃ y.val) := by
    obtain ⟨u,hu,he⟩ := sb (perp (x.val ⨯₃ y.val)) (a x)
      (lt_of_lt_of_le (ha x) (multiplicity hn x y h))
    refine ⟨u, (mem x u).mpr ⟨he,?_⟩, hu⟩
    rw [hu, ortho, dotProduct_comm, dot_self_cross]
  have many (x : P) : 1 < (s x).card := by
    have ex : ∃ y : P, x.val ⨯₃ y.val ≠ 0 := by
      by_contra! h
      have sub : P ⊆ univ.image (fun t : K => t • x.val) := by
        intro y hy
        obtain ⟨t,ht⟩ := scalar_of_cross (hn _ x.property) (h ⟨y,hy⟩)
        exact mem_image.mpr ⟨t,mem_univ _,ht.symm⟩
      have hq := Fintype.one_lt_card (α := K)
      have hle := (hp.trans (card_le_card sub)).trans card_image_le
      rw [card_univ] at hle
      nlinarith
    obtain ⟨y,hy⟩ := ex
    obtain ⟨z,hz⟩ := spanP _ hy
    have hxz : x.val ⨯₃ z.val ≠ 0 := by
      intro h
      obtain ⟨t,ht⟩ := scalar_of_cross (hn _ x.property) h
      apply hz
      rw [ht, dotProduct_smul, dotProduct_comm, dot_self_cross, smul_zero]
    obtain ⟨u,hu,eu⟩ := line x y hy
    obtain ⟨v,hv,ev⟩ := line x z hxz
    refine one_lt_card.mpr ⟨u,hu,v,hv,?_⟩
    rintro rfl
    apply hz
    rw [← ortho, ← eu, ev, ortho, dotProduct_comm, dot_cross_self]
  have pairs (x z : P) (hne : x ≠ z) :
      (s x ∩ s z).card = if a x = a z then 1 else 0 := by
    by_cases eq : a x = a z
    · rw [if_pos eq]
      have hxz : x.val ⨯₃ z.val ≠ 0 :=
        fun h => hne (ia x z (perp_of_cross (hn _ x.property) (hn _ z.property) h) eq)
      obtain ⟨u,hu,eu⟩ := line x z hxz
      refine card_eq_one.mpr ⟨u,?_⟩
      ext v
      rw [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hv,hw⟩
        have hv' := (mem _ _).mp hv
        have hw' := (mem _ _).mp hw
        exact ib v u ((unique_normal (mem_erase.mp v.property).1 hxz
          (ortho.mp hv'.2) (ortho.mp hw'.2)).trans eu.symm)
          (hv'.1.trans ((mem _ _).mp hu).1.symm)
      · rintro rfl
        refine ⟨hu, (mem _ _).mpr ⟨((mem _ _).mp hu).1.trans eq, ?_⟩⟩
        rw [eu,ortho,dotProduct_comm,dot_cross_self]
    · rw [if_neg eq, card_eq_zero, eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨hx,hz⟩ := mem_inter.mp hu
      exact eq (((mem _ _).mp hx).1.symm.trans ((mem _ _).mp hz).1)
  simpa using fisher a s many pairs

/- 平移给出每个仿射超平面与标量域的直积到全空间的双射。 -/
private def level {d : ℕ} (x : Fin d → K) (c : K) := univ.filter (fun z => x ⬝ᵥ z = c)

private lemma mem_level {d : ℕ} {x z : Fin d → K} {c : K} : z ∈ level x c ↔ x ⬝ᵥ z = c := by
  simp [level]

private lemma card_level {d : ℕ} {x : Fin (d+1) → K} (hx : x ≠ 0) (c : K) :
    (level x c).card = Fintype.card K ^ d := by
  obtain ⟨w,hw⟩ := unit_dot hx
  let A := level x c ×ˢ (univ : Finset K)
  have e : A.card = (univ : Finset (Fin (d+1) → K)).card := by
    apply card_bij' (fun p _ => p.1 + p.2 • w)
      (fun z _ => (z - (x ⬝ᵥ z - c) • w, x ⬝ᵥ z - c))
    · exact fun _ _ => mem_univ _
    · intro z _
      refine mem_product.mpr ⟨mem_level.mpr ?_, mem_univ _⟩
      rw [dotProduct_sub, dotProduct_smul, hw, smul_eq_mul, mul_one]
      ring
    · rintro ⟨z,t⟩ hp
      have hz : x ⬝ᵥ z = c := mem_level.mp (mem_product.mp hp).1
      simp [dotProduct_add, dotProduct_smul, hw, hz]
    · intro z _
      exact sub_add_cancel _ _
  unfold A at e
  rw [card_product, card_univ, card_univ, space_card, pow_succ _ d] at e
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos e

private lemma two_levels {d : ℕ} {x y : Fin (d+2) → K} (hxy : x ≠ y) {c : K} (hc : c ≠ 0) :
    (level x c ∩ level y c).card ≤ Fintype.card K ^ d := by
  let B := level x c ∩ level y c
  by_cases hn : B.Nonempty
  · obtain ⟨w,hw⟩ := hn
    have hx : x ⬝ᵥ w = c := mem_level.mp (mem_inter.mp hw).1
    have hy : y ⬝ᵥ w = c := mem_level.mp (mem_inter.mp hw).2
    have bound : (B ×ˢ (univ : Finset K)).card ≤ (level (x-y) 0).card := by
      apply card_le_card_of_injOn (fun p => p.1 + p.2 • w)
      · intro p hp
        obtain ⟨hz,ht⟩ := mem_inter.mp (mem_product.mp hp).1
        apply mem_level.mpr
        rw [sub_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
          dotProduct_smul, hx, hy, mem_level.mp hz, mem_level.mp ht, sub_self]
      · intro p hp q hq he
        have e := congrArg (fun z => x ⬝ᵥ z) he
        simp only [dotProduct_add, dotProduct_smul, hx, smul_eq_mul,
          mem_level.mp (mem_inter.mp (mem_product.mp hp).1).1,
          mem_level.mp (mem_inter.mp (mem_product.mp hq).1).1] at e
        have et : p.2 = q.2 := mul_right_cancel₀ hc (add_left_cancel e)
        dsimp only at he
        rw [et] at he
        exact Prod.ext (add_right_cancel he) et
    rw [card_product, card_univ, card_level (sub_ne_zero.mpr hxy), pow_succ] at bound
    exact Nat.le_of_mul_le_mul_right bound Fintype.card_pos
  · rw [show level x c ∩ level y c = ∅ from not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _


/- 若每个法向量对应的仿射超平面都避开 P，它们的并就包含于补集。
   对补集上的覆盖次数用 Cauchy–Schwarz，二阶矩由两个超平面交的大小控制。 -/
private lemma covering {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (D : Finset X) (B : Finset Y) (L : X → Finset Y) (r s t : ℕ) (hr : r ≤ s + t)
    (sub : ∀ x ∈ D, L x ⊆ B)
    (one : ∀ x ∈ D, (L x).card = r)
    (two : ∀ x y, x ≠ y → (L x ∩ L y).card ≤ s) :
    (D.card * r)^2 ≤ B.card * (D.card * (D.card * s + t)) := by
  let f (x : X) (z : Y) : ℕ := if z ∈ L x then 1 else 0
  let m (z : Y) := ∑ x ∈ D, f x z
  have mass : ∑ z ∈ B, m z = D.card * r := by
    unfold m
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ D, r := by
        apply sum_congr rfl
        intro x hx
        unfold f
        rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (sub x hx), one x hx]
        simp
      _ = _ := by simp
  have cross_sum (x y : X) (hx : x ∈ D) :
      ∑ z ∈ B, f x z * f y z ≤ s + if y = x then t else 0 := by
    have eq : ∑ z ∈ B, f x z * f y z = (L x ∩ L y).card := by
      calc
        _ = ∑ z ∈ B, if z ∈ L x ∩ L y then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro z _
          by_cases h : z ∈ L x <;> simp [f,h]
        _ = _ := by
          rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr
            (Subset.trans inter_subset_left (sub x hx))]
          simp
    rw [eq]
    by_cases h : y = x
    · subst y; simpa [one x hx] using hr
    · simpa [h] using two x y (Ne.symm h)
  have energy : ∑ z ∈ B, m z ^ 2 ≤ D.card * (D.card * s + t) := by
    calc
      _ = ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ B, f x z * f y z := by
        simp only [m, sq, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        simp only [mul_comm]
      _ ≤ ∑ _x ∈ D, (D.card * s + t) := by
        apply sum_le_sum
        intro x hx
        calc
          _ ≤ ∑ y ∈ D, (s + if y = x then t else 0) :=
            sum_le_sum fun y _ => cross_sum x y hx
          _ = _ := by simp [sum_add_distrib,hx]
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) m
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, mass] at cs
  exact cs.trans (Nat.mul_le_mul_left _ energy)

private lemma numerical {q n b : ℕ} (hq : 0 < q) (hn : q^2 ≤ n)
    (hb : b + q^2 ≤ q^3) (h : (n * q^2)^2 ≤ b * (n * (n * q + q^2))) : False := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have h1 : b * (q + 1) < q^4 := by
    nlinarith [Nat.mul_le_mul_right (q+1) hb, sq_pos_of_pos hq]
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hpos)
  have h3 := Nat.mul_le_mul_left (b*n) hn
  nlinarith

omit [Fintype K] [DecidableEq K] in
private lemma triple_mem {P : Finset (V K)} {x y z : V K}
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) : (x ⨯₃ y) ⬝ᵥ z ∈ values K P := by
  refine ⟨![z,x,y], by intro i; fin_cases i <;> assumption, ?_⟩
  rw [dotProduct_comm, triple_product_eq_det, ← det_transpose]
  rfl

private theorem three (P : Finset (V K)) (hp : Fintype.card K ^ 2 < P.card) :
    values K P = Set.univ := by
  by_contra hn
  obtain ⟨c,hc⟩ := missing.mp hn
  obtain ⟨p,hp'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hp)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc (by simpa using triple_mem hp' hp' hp')
  let A := P.erase 0
  have ha : Fintype.card K ^ 2 ≤ A.card := by
    unfold A
    by_cases e : 0 ∈ P
    · rw [card_erase_of_mem e]; omega
    · rw [erase_eq_of_notMem e]; exact hp.le
  have spans (u : V K) (hu : u ≠ 0) : ∃ z : A, u ⬝ᵥ z.val ≠ 0 := by
    by_contra! he
    have sub : P ⊆ level u 0 := by
      intro z hz
      apply mem_level.mpr
      by_cases h : z = 0
      · simp [h]
      exact he ⟨z,mem_erase.mpr ⟨h,hz⟩⟩
    exact hp.not_ge ((card_le_card sub).trans_eq (card_level hu _))
  have bound := ha.trans (normals_card A (fun _ h => (mem_erase.mp h).1) ha spans)
  have sub (u : V K) (hu : u ∈ normals A) : level u c ⊆ Pᶜ := by
    intro z hz
    rw [mem_compl]
    intro h
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp (mem_erase.mp hu).2
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply hc
    rw [← mem_level.mp hz]
    exact triple_mem (mem_erase.mp hx).2 (mem_erase.mp hy).2 h
  apply numerical Fintype.card_pos bound (b := Pᶜ.card)
  · rw [card_compl, space_card]
    have h := card_le_univ P
    rw [space_card] at h
    omega
  · exact covering (normals A) Pᶜ (fun u => level u c)
      (Fintype.card K ^ 2) (Fintype.card K) (Fintype.card K ^ 2) (by omega) sub
      (fun u h => card_level (mem_erase.mp h).1 c)
      (fun _ _ h => by simpa using two_levels (d := 1) h hc0)


/- 沿 P 中首坐标非零的向量投影。每个像点最多有 q 个原像，
   并且补上这一个向量后，行列式只乘上其首坐标。 -/
private def project {n : ℕ} (v z : Fin (n+1) → K) : Fin n → K :=
  fun i => z i.succ - v i.succ / v 0 * z 0

private lemma proj_card {n : ℕ} (v : Fin (n+1) → K) (P : Finset (Fin (n+1) → K)) :
    P.card ≤ Fintype.card K * (P.image (project v)).card := by
  rw [← card_univ, ← card_product]
  apply card_le_card_of_injOn (fun z => (z 0, project v z))
  · intro z hz
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  · intro x _ y _ he
    have h : x 0 = y 0 := congrArg Prod.fst he
    have h' : project v x = project v y := congrArg Prod.snd he
    funext i
    refine Fin.cases h (fun j => ?_) i
    have e := congrFun h' j
    simp only [project,h] at e
    exact (sub_left_inj).mp e

private abbrev cols {n : ℕ} (x : Fin n → Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => x j i)

omit [Fintype K] [DecidableEq K] in
private lemma proj_det {n : ℕ} (v : Fin (n+1) → K) (hv : v 0 ≠ 0)
    (x : Fin n → Fin (n+1) → K) :
    (cols (Fin.cons v x)).det = v 0 * (cols (fun j => project v (x j))).det := by
  let A := cols (Fin.cons v x)
  let t (i : Fin (n+1)) := if i = 0 then 0 else -(v i / v 0)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of (fun i j => A i j + t i * A 0 j)
  have e : B.det = A.det :=
    det_eq_of_forall_row_eq_smul_add_const t 0 (by simp [t]) (by intros; rfl)
  change A.det = _
  rw [← e, det_succ_column_zero, sum_eq_single 0]
  · have sub : B.submatrix (Fin.succAbove 0) Fin.succ =
        cols (fun j => project v (x j)) := by
      ext i j
      simp [B, A, t, cols, project, sub_eq_add_neg]
    have h0 : B 0 0 = v 0 := by simp [B, A, t, cols]
    rw [sub, h0]
    simp
  · intro i _ hi
    have hzero : B i 0 = 0 := by
      simp [A,B,cols,t,hi,div_mul_cancel₀ _ hv]
    rw [hzero, mul_zero, zero_mul]
  · simp

omit [Fintype K] in
private lemma proj_full {n : ℕ} {P : Finset (Fin (n+1) → K)}
    {v : Fin (n+1) → K} (hv : v ∈ P) (h0 : v 0 ≠ 0)
    (h : values K (P.image (project v)) = Set.univ) : values K P = Set.univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro c
  have hm : c / v 0 ∈ values K (P.image (project v)) := h.symm ▸ Set.mem_univ _
  obtain ⟨y,hy,he⟩ := hm
  choose x hx hxy using fun j => mem_image.mp (hy j)
  refine ⟨Fin.cons v x, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hv
    | succ i => simpa using hx i
  · change (cols (Fin.cons v x)).det = c
    rw [proj_det v h0 x, funext hxy]
    change (cols y).det = c / v 0 at he
    rw [he,mul_div_cancel₀ _ h0]

omit [DecidableEq K] in
private lemma tail_bound {n : ℕ} (P : Finset (Fin (n+1) → K))
    (h : ∀ z ∈ P, z 0 = 0) : P.card ≤ Fintype.card K ^ n := by
  rw [← space_card, ← card_univ]
  apply card_le_card_of_injOn (fun z i => z i.succ) (fun _ _ => mem_univ _)
  intro x hx y hy he
  funext i
  exact Fin.cases ((h x hx).trans (h y hy).symm) (congrFun he) i

private theorem high (n : ℕ) (P : Finset (Fin (n+3) → K))
    (hp : Fintype.card K ^ (n+2) < P.card) : values K P = Set.univ := by
  induction n with
  | zero => exact three P hp
  | succ n ih =>
    have ex : ∃ v ∈ P, v 0 ≠ 0 := by
      by_contra! h
      exact hp.not_ge (tail_bound P h)
    obtain ⟨v,hv,h0⟩ := ex
    apply proj_full hv h0
    apply ih
    by_contra! h
    apply hp.not_ge
    rw [pow_succ', show n.succ + 1 = n + 2 from rfl]
    exact (proj_card v P).trans (Nat.mul_le_mul_left _ h)

private theorem hyperplane (n : ℕ) (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    ∃ P : Finset (Fin (n+1) → K), P.card = Fintype.card K ^ n ∧ values K P ≠ Set.univ := by
  let f : (Fin n → K) → Fin (n+1) → K := fun x => Fin.cons 0 x
  have hi : Function.Injective f := by
    intro x y he
    funext i
    simpa [f] using congrFun he i.succ
  refine ⟨univ.image f, ?_, missing.mpr ⟨1,?_⟩⟩
  · rw [card_image_of_injective _ hi, card_univ, space_card]
  · rintro ⟨x,hx,he⟩
    apply one_ne_zero (α := K)
    rw [← he]
    apply det_eq_zero_of_row_eq_zero 0
    intro j
    change x j 0 = 0
    obtain ⟨z,_,hz⟩ := mem_image.mp (hx j)
    rw [← hz]
    simp [f]


private theorem dimension_zero (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    IsGreatest {n : ℕ | ∃ P : Finset (Fin 0 → K), P.card = n ∧
      values K P ≠ Set.univ} (answer K 0) := by
  change IsGreatest _ 1
  constructor
  · refine ⟨univ, by rw [card_univ, space_card, pow_zero], missing.mpr ⟨0, ?_⟩⟩
    rintro ⟨_,_,he⟩
    exact one_ne_zero (det_isEmpty.symm.trans he)
  · rintro n ⟨P,rfl,_⟩
    simpa [space_card] using card_le_univ P

private theorem dimension_one (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    IsGreatest {n : ℕ | ∃ P : Finset (Fin 1 → K), P.card = n ∧
      values K P ≠ Set.univ} (answer K 1) := by
  change IsGreatest _ (Fintype.card K - 1)
  constructor
  · refine ⟨univ.erase 0, ?_, missing.mpr ⟨0,?_⟩⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, space_card, pow_one]
    · rintro ⟨x,hx,he⟩
      rw [det_fin_one] at he
      apply (mem_erase.mp (hx 0)).1
      funext i
      fin_cases i
      exact he
  · rintro n ⟨P,rfl,hp⟩
    obtain ⟨c,hc⟩ := missing.mp hp
    have sub : P ⊆ univ.erase (fun _ => c) := by
      intro z hz
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact hc ⟨fun _ _ => c, fun _ => hz, by rw [det_fin_one]; rfl⟩
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,space_card,pow_one] at h
    exact h

/- 平面情形。若 P 避开单位行列式，每个非零点 x 都给出一条
   与 P 不相交的直线 det(x,z) = 1。不同点给出的直线至多交于一点。 -/
private lemma le_cap (q n : ℕ) :
    n + 1 ≤ planeCap q ↔ n^2 + q*n ≤ (q^2 - 1) * (q - 1) := by
  let R := q^2 + 4 * ((q^2 - 1) * (q - 1))
  have hq : q ≤ Nat.sqrt R := Nat.le_sqrt.mpr (by unfold R; nlinarith)
  change n + 1 ≤ (Nat.sqrt R - q) / 2 + 1 ↔ _
  rw [Nat.add_le_add_iff_right, Nat.le_div_iff_mul_le (by decide : 0 < 2),
    Nat.le_sub_iff_add_le hq, Nat.le_sqrt]
  unfold R
  constructor <;> intro h <;> nlinarith

private lemma cap_le {q : ℕ} (hq : 0 < q) : planeCap q ≤ q^2 := by
  by_contra! h
  have hl := (le_cap q (q^2)).mp h
  have hu := Nat.mul_le_mul (Nat.sub_le (q^2) 1) (Nat.sub_le q 1)
  nlinarith [pow_pos hq 4]

private lemma planar_count {q n b : ℕ} (hq : 0 < q) (hb : b + n + 1 = q^2)
    (h : (n * q)^2 ≤ b * (n * (n * 1 + (q-1)))) : n + 1 ≤ planeCap q := by
  apply (le_cap _ _).mpr
  by_cases hn : n = 0
  · simp [hn]
  have h1 : n * q^2 ≤ b * (n + (q-1)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
    nlinarith
  have e : q^2 - 1 = b + n := by omega
  rw [e]
  have e1 := congrArg (fun a => n * a) hb
  have e2 := congrArg (fun a => n * a) (Nat.sub_add_cancel hq)
  dsimp at e1 e2
  nlinarith

private lemma plane_upper (P : Finset (Fin 2 → K)) (hp : 1 ∉ values K P) :
    P.card ≤ planeCap (Fintype.card K) := by
  let A := P.erase 0
  let r (x : Fin 2 → K) : Fin 2 → K := ![-x 1,x 0]
  have inj : Function.Injective r := by
    intro x y he
    funext i
    fin_cases i
    · exact congrFun he 1
    · exact neg_injective (congrFun he 0)
  let B := (insert (0 : Fin 2 → K) A)ᶜ
  have ha : 0 ∉ A := notMem_erase _ _
  have hb : B.card + A.card + 1 = Fintype.card K ^ 2 := by
    rw [add_assoc, ← card_insert_of_notMem ha, card_compl_add_card, space_card]
  have sub (x : Fin 2 → K) (hx : x ∈ A) : level (r x) 1 ⊆ B := by
    intro z hz
    have e := mem_level.mp hz
    rw [mem_compl, mem_insert]
    rintro (rfl | hz')
    · simp at e
    · apply hp
      refine plane_mem.mpr ⟨x,(mem_erase.mp hx).2,z,(mem_erase.mp hz').2,?_⟩
      simp [r,dotProduct, Fin.sum_univ_two] at e
      linear_combination e
  have first (x : Fin 2 → K) (hx : x ∈ A) : (level (r x) 1).card = Fintype.card K := by
    have ne : r x ≠ 0 := by
      intro e
      exact (mem_erase.mp hx).1 (inj (e.trans (show 0 = r 0 by
        funext i; fin_cases i <;> simp [r])))
    simpa using card_level (d := 1) ne 1
  have second (x y : Fin 2 → K) (h : x ≠ y) :
      (level (r x) 1 ∩ level (r y) 1).card ≤ 1 := by
    simpa using two_levels (d := 0) (inj.ne h) one_ne_zero
  have hq := Fintype.card_pos (α := K)
  have bound := covering A B (fun x => level (r x) 1) (Fintype.card K) 1
    (Fintype.card K - 1) (by omega) sub first second
  refine le_trans ?_ (planar_count hq hb bound)
  unfold A
  by_cases h : 0 ∈ P
  · exact (card_erase_add_one h).symm.le
  · rw [erase_eq_of_notMem h]; omega

private theorem plane (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    IsGreatest {n : ℕ | ∃ P : Finset (Fin 2 → K), P.card = n ∧
      values K P ≠ Set.univ} (answer K 2) := by
  let q := Fintype.card K
  let S := (Icc q (planeCap q)).filter fun k => 0 < coefficient K k
  have eligible (P : Finset (Fin 2 → K)) (hs : q ≤ P.card) (hp : values K P ≠ Set.univ) :
      P.card ∈ S := by
    obtain ⟨Q,hQ,h1⟩ := plane_normalize P hp
    have he : P.card ≤ planeCap q := hQ ▸ plane_upper Q h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,he⟩,
      (count_plane _ (he.trans (cap_le Fintype.card_pos))).mpr ⟨Q,hQ,h1⟩⟩
  have start : q ∈ S := by
    obtain ⟨P,hp,h⟩ := hyperplane 1 K
    rw [pow_one] at hp
    change P.card = q at hp
    rw [← hp]
    exact eligible P hp.ge h
  let m := S.max' ⟨q,start⟩
  have hm : m ∈ S := max'_mem _ _
  have qm : q ≤ m := le_max' _ _ start
  obtain ⟨hb,hc⟩ := mem_filter.mp hm
  have hlim := (mem_Icc.mp hb).2
  obtain ⟨P,hP,h1⟩ := (count_plane m (hlim.trans (cap_le Fintype.card_pos))).mp hc
  have interval : ((Ioc q (planeCap q)).filter (fun k => 0 < coefficient K k)) = Ioc q m := by
    ext k
    rw [mem_filter, mem_Ioc, mem_Ioc]
    constructor
    · rintro ⟨⟨hl,hu⟩,hk⟩
      exact ⟨hl, le_max' S k (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.le,hu⟩,hk⟩)⟩
    · rintro ⟨hl,hu⟩
      have hle := hu.trans hlim
      refine ⟨⟨hl,hle⟩,(count_plane _ (hle.trans (cap_le Fintype.card_pos))).mpr ?_⟩
      have hpos : 0 < (powersetCard k P).card := by
        rw [card_powersetCard,hP]
        exact Nat.choose_pos hu
      obtain ⟨Q,hQ⟩ := card_pos.mp hpos
      obtain ⟨sub,size⟩ := mem_powersetCard.mp hQ
      refine ⟨Q,size,?_⟩
      rintro ⟨x,hx,he⟩
      exact h1 ⟨x,fun j => sub (hx j),he⟩
  have e : answer K 2 = m := by
    change q + ((Ioc q (planeCap q)).filter (fun k => 0 < coefficient K k)).card = m
    rw [interval,Nat.card_Ioc,Nat.add_sub_of_le qm]
  rw [e]
  refine ⟨⟨P,hP,missing.mpr ⟨1,h1⟩⟩,?_⟩
  rintro n ⟨Q,rfl,hQ⟩
  by_cases h : q ≤ Q.card
  · exact le_max' S Q.card (eligible Q h hQ)
  · exact (le_of_not_ge h).trans qm

end DeterminantBound

open DeterminantBound

theorem OMA.solution : type_of% @OMA.S_mo_346972_c2.main := by
  intro F _ _ _ d
  match d with
  | 0 => exact dimension_zero F
  | 1 => exact dimension_one F
  | 2 => exact plane F
  | n + 3 =>
    change IsGreatest _ (Fintype.card F ^ (n+2))
    refine ⟨hyperplane (n+2) F, ?_⟩
    rintro k ⟨P,rfl,h⟩
    exact le_of_not_gt fun hp => h (high n P hp)
