import OMAStatements.S_mo_118102_c2

namespace OMA.S_mo_118102_c2

variable {G Q : Type} [Group G] [Group Q] {π : G →* Q}
  {m n : Multiset (Q × G)} {q : Q} {x y z : G}

private theorem joinEdges (π : G →* Q) (q : Q) (u v : List G) :
    edges π q (u ++ v) = edges π q u + edges π (q * π u.prod) v := by
  induction u generalizing q with
  | nil => simp [edges]
  | cons x u ih =>
    simp only [List.cons_append, edges, ih, List.prod_cons, map_mul, mul_assoc,
      Multiset.cons_add]

private theorem splitEdge {a : Q} {w : List G} (h : (q, x) ∈ edges π a w) :
    ∃ u v : List G, w = u ++ x :: v ∧ a * π u.prod = q := by
  induction w generalizing a with
  | nil => simp [edges] at h
  | cons b w ih =>
    rw [edges, Multiset.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨[], w, rfl, by simp⟩
    · obtain ⟨u, v, rfl, hu⟩ := ih h
      exact ⟨b :: u, v, rfl, by simpa [mul_assoc] using hu⟩

private theorem central (hc : π.ker ≤ Subgroup.center G) (hx : π x = 1) (y : G) :
    y * x = x * y :=
  Subgroup.mem_center_iff.mp (hc (show x ∈ π.ker from hx)) y

private theorem closed (h : Cover π m z) : π z = 1 := by
  induction h with
  | empty => exact map_one π
  | add _ _ hw _ ih => rw [map_mul, hw, ih, one_mul]

private theorem combine (h : Cover π m x) (k : Cover π n y) :
    Cover π (m + n) (x * y) := by
  induction h with
  | empty => simpa using k
  | add a w hw _ ih =>
    rw [add_assoc, mul_assoc]
    exact .add a w hw ih

/- 在指定的边处剪开一条闭路。旋转不改变这条闭路的值，因为它在中心内。 -/
private theorem cut (hc : π.ker ≤ Subgroup.center G) (h : Cover π m z)
    (he : (q, x) ∈ m) :
    ∃ (v : List G) (n : Multiset (Q × G)) (t : G),
      m = (q, x) ::ₘ (edges π (q * π x) v + n) ∧ z = x * v.prod * t ∧ Cover π n t := by
  induction h with
  | empty => simp at he
  | @add a w m z hw h ih =>
    rcases Multiset.mem_add.mp he with he | he
    · obtain ⟨u, v, rfl, rfl⟩ := splitEdge he
      simp only [List.prod_append, List.prod_cons] at hw ⊢
      have rot : u.prod * (x * v.prod) = x * v.prod * u.prod := by
        apply mul_left_cancel (a := u.prod)
        rw [central hc hw u.prod, mul_assoc]
      refine ⟨v ++ u, m, z, ?_, ?_, h⟩
      · have back : a * π u.prod * π x * π v.prod = a := by
          simpa only [map_mul, mul_assoc, mul_one] using
            congrArg (fun b => a * b) hw
        rw [joinEdges, edges, joinEdges, back, Multiset.add_cons, Multiset.cons_add,
          add_comm (edges π a u)]
      · rw [List.prod_append, rot, mul_assoc x]
    · obtain ⟨v, n, t, rfl, rfl, ht⟩ := ih he
      refine ⟨v, edges π a w + n, w.prod * t, ?_, ?_, .add a w hw ht⟩
      · rw [Multiset.add_cons, add_left_comm]
      · rw [← mul_assoc, ← central hc hw (x * v.prod), mul_assoc (x * v.prod)]

/-- 一条从 q 出发的路径加上若干条闭路。 -/
private def Trail (π : G →* Q) (q : Q) (m : Multiset (Q × G)) (z : G) : Prop :=
  ∃ (w : List G) (n : Multiset (Q × G)) (t : G),
    m = edges π q w + n ∧ z = w.prod * t ∧ Cover π n t

private theorem step (hc : π.ker ≤ Subgroup.center G)
    (h : Trail π q ((q, x) ::ₘ m) z) : Trail π (q * π x) m (x⁻¹ * z) := by
  obtain ⟨w, n, t, hm, rfl, ht⟩ := h
  have he : (q, x) ∈ edges π q w + n := hm ▸ Multiset.mem_cons_self _ m
  rcases Multiset.mem_add.mp he with he | he
  · obtain ⟨u, v, rfl, hu⟩ := splitEdge he
    have hu' : π u.prod = 1 := mul_left_cancel (hu.trans (mul_one q).symm)
    rw [joinEdges, hu, edges, Multiset.add_cons, Multiset.cons_add,
      add_comm (edges π q u), add_assoc, Multiset.cons_inj_right] at hm
    refine ⟨v, edges π q u + n, u.prod * t, hm, ?_, .add q u hu' ht⟩
    rw [List.prod_append, List.prod_cons, ← central hc hu' (x * v.prod),
      mul_assoc (x * v.prod), mul_assoc x, inv_mul_cancel_left]
  · obtain ⟨v, k, s, rfl, rfl, hs⟩ := cut hc ht he
    rw [Multiset.add_cons, add_left_comm, Multiset.cons_inj_right] at hm
    refine ⟨v ++ w, k, s, ?_, ?_, hs⟩
    · have back : q * π x * π v.prod = q := by
        have hh := closed ht
        rw [map_mul, closed hs, mul_one, map_mul] at hh
        rw [mul_assoc, hh, mul_one]
      rw [joinEdges, back, add_assoc]
      exact hm
    · rw [central hc (closed ht), List.prod_append, mul_assoc (x * v.prod),
        ← central hc (closed hs) w.prod, mul_assoc x, inv_mul_cancel_left, mul_assoc]

private theorem followWord (hc : π.ker ≤ Subgroup.center G) (w : List G)
    (h : Trail π q (edges π q w + m) z) :
    Trail π (q * π w.prod) m (w.prod⁻¹ * z) := by
  induction w generalizing q z with
  | nil => simpa [edges] using h
  | cons x w ih =>
    rw [edges, Multiset.cons_add] at h
    simpa [mul_assoc] using ih (step hc h)

private theorem removeLoop (hc : π.ker ≤ Subgroup.center G) (a : Q) (w : List G)
    (hw : π w.prod = 1) (h : Cover π (edges π a w + m) z) :
    Cover π m (w.prod⁻¹ * z) := by
  have ht : Trail π a (edges π a w + m) z := ⟨[], _, z, by simp [edges], by simp, h⟩
  obtain ⟨v, n, t, rfl, hz, hn⟩ := followWord hc w ht
  have hv : π v.prod = 1 := by
    have e := congrArg π hz
    simpa only [map_mul, map_inv, hw, closed h, closed hn, inv_one, mul_one] using e.symm
  rw [hz]
  exact .add _ v hv hn

private theorem valueEmpty (h : Cover π m z) (hm : m = 0) : z = 1 := by
  induction h with
  | empty => rfl
  | @add a w m z _ _ ih =>
    cases w with
    | nil => simpa using ih (by simpa [edges] using hm)
    | cons x w => simp [edges] at hm

private theorem uniqueValue (hc : π.ker ≤ Subgroup.center G)
    (h : Cover π m x) (k : Cover π m y) : x = y := by
  induction h generalizing y with
  | empty => exact (valueEmpty k rfl).symm
  | add a w hw _ ih =>
    exact eq_inv_mul_iff_mul_eq.mp (ih (removeLoop hc a w hw k))

/- 把每个顶点出发的一整段词 w 当成一条长边。s 记录未使用的长边的起点，
   u 是已经接起来的路径。对每个顶点的指示函数，以下等式就是出入度平衡。 -/
private def Balanced (s : Finset Q) (a b d : Q) : Prop :=
  ∀ f : Q → ℕ, f b + ∑ r ∈ s, f (r * d) = f a + ∑ r ∈ s, f r

private theorem canContinue {s : Finset Q} {a b d : Q}
    (h : Balanced s a b d) (hne : b ≠ a) : b ∈ s := by
  classical
  by_contra hout
  have hb := h (fun r => if r = b then 1 else 0)
  rw [if_pos rfl, if_neg (Ne.symm hne), Finset.sum_ite_eq' s b (fun _ => 1),
    if_neg hout] at hb
  omega

private theorem walkCover (π : G →* Q) (w : List G) (s : Finset Q) (a : Q) (u : List G)
    (h : Balanced s a (a * π u.prod) (π w.prod)) :
    Cover π (edges π a u + ∑ r ∈ s, edges π r w) (u.prod * w.prod ^ s.card) := by
  classical
  induction s using Finset.strongInductionOn generalizing a u with
  | _ s ih =>
    have extend (b : Q) (v : List G) (hv : Balanced s b (b * π v.prod) (π w.prod))
        (hb : b * π v.prod ∈ s) :
        Cover π (edges π b v + ∑ r ∈ s, edges π r w) (v.prod * w.prod ^ s.card) := by
      let c := b * π v.prod
      have hn : Balanced (s.erase c) b (b * π (v ++ w).prod) (π w.prod) := by
        intro f
        rw [List.prod_append, map_mul, ← mul_assoc]
        have e := hv f
        rw [← s.add_sum_erase (fun r => f (r * π w.prod)) hb,
          ← s.add_sum_erase f hb] at e
        dsimp [c]
        omega
      have k := ih (s.erase c) (Finset.erase_ssubset hb) b (v ++ w) hn
      rw [joinEdges, List.prod_append, add_assoc, s.add_sum_erase (fun r => edges π r w) hb,
        mul_assoc, ← pow_succ', Finset.card_erase_add_one hb] at k
      exact k
    by_cases ha : a * π u.prod = a
    · have hu : π u.prod = 1 := mul_left_cancel (ha.trans (mul_one a).symm)
      apply Cover.add a u hu
      rcases s.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · simpa using (Cover.empty (π := π))
      · have hv : Balanced s b (b * π ([] : List G).prod) (π w.prod) := by
          intro f
          have e := h f
          rw [ha] at e
          simpa only [List.prod_nil, map_one, mul_one] using
            congrArg (fun n => f b + n) (Nat.add_left_cancel e)
        simpa [edges] using extend b [] hv (by simpa using hb)
    · exact extend a u h (canContinue h ha)

private theorem allStarts [Fintype Q] (π : G →* Q) (w : List G) :
    Cover π (∑ q : Q, edges π q w) (w.prod ^ Fintype.card Q) := by
  have h : Balanced Finset.univ (1 : Q) (1 * π ([] : List G).prod) (π w.prod) := by
    intro f
    simp only [List.prod_nil, map_one, mul_one]
    exact congrArg (fun n => f 1 + n) (Equiv.sum_comp (Equiv.mulRight (π w.prod)) f)
  simpa [edges] using walkCover π w Finset.univ 1 [] h

/- 对同一批边，先按 [g,h] 走，再分别按 [g] 和 [h] 走。第二步的起点
   q * π g 恰好遍历所有顶点一次。 -/
private theorem twoLetters [Fintype Q] (π : G →* Q) (hc : π.ker ≤ Subgroup.center G)
    (g h : G) : (g * h) ^ Fintype.card Q = g ^ Fintype.card Q * h ^ Fintype.card Q := by
  have both := allStarts π ([g] ++ [h])
  have shift : (∑ q : Q, edges π (q * π g) [h]) = ∑ q : Q, edges π q [h] :=
    Equiv.sum_comp (Equiv.mulRight (π g)) (fun r => edges π r [h])
  simp only [joinEdges, List.prod_append, List.prod_singleton, Finset.sum_add_distrib,
    shift] at both
  have apart := combine (allStarts π [g]) (allStarts π [h])
  simp only [List.prod_singleton] at apart
  exact uniqueValue hc both apart

private theorem powerMap (G : Type) [Group G] (C : Subgroup G)
    (hc : C ≤ Subgroup.center G) (hi : C.index ≠ 0) (g h : G) :
    g ^ C.index ∈ C ∧ (g * h) ^ C.index = g ^ C.index * h ^ C.index := by
  let : C.Normal := by
    constructor
    intro x hx y
    rw [Subgroup.mem_center_iff.mp (hc hx) y, mul_inv_cancel_right]
    exact hx
  let : Finite (G ⧸ C) := Nat.finite_of_card_ne_zero (by rwa [← C.index_eq_card])
  let : Fintype (G ⧸ C) := Fintype.ofFinite _
  rw [C.index_eq_card, Nat.card_eq_fintype_card]
  constructor
  · apply (QuotientGroup.eq_one_iff (N := C) _).mp
    change (QuotientGroup.mk' C) (g ^ Fintype.card (G ⧸ C)) = 1
    simpa only [List.prod_singleton] using closed (allStarts (QuotientGroup.mk' C) [g])
  · exact twoLetters (QuotientGroup.mk' C) (by rwa [QuotientGroup.ker_mk']) g h

end OMA.S_mo_118102_c2

open OMA.S_mo_118102_c2

theorem OMA.solution : type_of% @OMA.S_mo_118102_c2.main := by
  constructor
  · intro G Q _ _ _ π hc
    exact ⟨fun _ _ _ hx hy => uniqueValue hc hx hy, allStarts π⟩
  · exact powerMap
