import OMAStatements.S_mo_74557_c2

open Finset Filter OMA.S_mo_74557_c2
open scoped Classical Topology

namespace PosetEnumeration

variable {V I : Type}

/- 对任意有限族按编码取最大的纤维。 -/
lemma popular {B : Type} {F : Finset I} (hF : F.Nonempty)
    (f : I → B) (U : Finset B) (hf : ∀ i ∈ F, f i ∈ U) :
    ∃ i ∈ F, ∃ H : Finset I, H ⊆ F ∧ H.Nonempty ∧
      F.card ≤ H.card * U.card ∧ ∀ j ∈ H, f j = f i := by
  let c := fun b => (F.filter fun i => f i = b).card
  obtain ⟨b, hb, hmax⟩ := (F.image f).exists_max_image c (hF.image f)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  refine ⟨i, hi, F.filter fun j => f j = f i, filter_subset _ _,
    ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩, ?_, fun j hj => (mem_filter.mp hj).2⟩
  exact (card_le_mul_card_image (f := f) F (c (f i)) hmax).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.mpr hf)))

def TriFree (g : V → V → Prop) : Prop :=
  (∀ x y, g x y → g y x) ∧ (∀ x y z, g x y → g x z → g y z → False)

noncomputable def row (g : V → V → Prop) (D : Finset V) (x : V) :=
  D.filter (g x)

noncomputable def pool (t : ℕ) (A B : Finset V) : Finset (Finset V) :=
  if B = ∅ then (A.powersetCard t).biUnion powerset else A.powerset ∪ B.powerset

lemma bigBlock (t : ℕ) (ht : 1 ≤ t) :
    2 * ((4*t+1)*t) ≤ 2^(4*t) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 4*(k+1) = 4*k + 4 by ring, pow_add]
    nlinarith [Nat.mul_le_mul_right 16 ih, Nat.mul_le_mul_right k hk]

lemma smallPool (t : ℕ) (ht : 1 ≤ t) (A : Finset V) (ha : A.card = 2^(4*t)) :
    (pool t A ∅).card ≤ 2^(A.card / 2 + 1) := by
  rw [pool, if_pos rfl]
  calc
    _ ≤ ∑ X ∈ A.powersetCard t, X.powerset.card := card_biUnion_le
    _ = (A.card.choose t) * 2^t := by
      rw [← card_powersetCard, ← smul_eq_mul, ← sum_const]
      exact sum_congr rfl fun X hX => by rw [card_powerset, (mem_powersetCard.mp hX).2]
    _ ≤ A.card^t * 2^t := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = 2^((4*t+1)*t) := by rw [ha, ← pow_mul, ← pow_add]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [ha]; have := bigBlock t ht; omega)

/- 在大块中找完全二分子图。若找不到，则除常数个例外外，
   每行在大块上都不到 t 个邻点，因而可用很小的集合族编码。 -/
lemma block (t : ℕ) (ht : 1 ≤ t) (s : Finset V) (hs : 2^(4*t) ≤ s.card)
    (g : V → V → Prop) (hg : TriFree g) :
    ∃ A B T : Finset V, A ⊆ s ∧ B ⊆ s ∧ T ⊆ s ∧
      2*t ≤ (A ∪ B).card ∧ (A ∪ B).card ≤ 2^(4*t) ∧
      T.card ≤ 2^(2^(4*t)) * t ∧
      (pool t A B).card ≤ 2^((A ∪ B).card / 2 + 1) ∧
      ∀ x ∈ s, x ∉ T → row g (A ∪ B) x ∈ pool t A B := by
  have hm : 2*t ≤ 2^(4*t) := by
    have := bigBlock t ht
    nlinarith
  obtain ⟨D, _, hD, hd⟩ := exists_subsuperset_card_eq (empty_subset s)
    (by simp : (∅ : Finset V).card ≤ 2^(4*t)) hs
  let C := fun A : Finset V => s.filter fun x => ∀ a ∈ A, g x a
  by_cases h : ∃ A ∈ D.powersetCard t, t ≤ (C A).card
  · obtain ⟨A, ha, hca⟩ := h
    obtain ⟨hAD, hA⟩ := mem_powersetCard.mp ha
    obtain ⟨B, _, hB, hb⟩ := exists_subsuperset_card_eq (empty_subset (C A))
      (by simp : (∅ : Finset V).card ≤ t) hca
    have edge : ∀ b ∈ B, ∀ a ∈ A, g b a := fun b h => (mem_filter.mp (hB h)).2
    have dis : Disjoint A B := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have ex := edge x hy x hx
      exact hg.2 x x x ex ex ex
    have hu : (A ∪ B).card = 2*t := by
      rw [card_union_of_disjoint dis, hA, hb]; omega
    have bn : B ≠ ∅ := by intro he; rw [he, card_empty] at hb; omega
    refine ⟨A, B, ∅, hAD.trans hD, hB.trans (filter_subset _ _), empty_subset _,
      hu.ge, hu.le.trans hm, by simp, ?_, ?_⟩
    · rw [pool, if_neg bn, hu, show 2*t/2 = t by omega, pow_succ]
      apply (card_union_le _ _).trans
      rw [card_powerset, card_powerset, hA, hb]; omega
    · intro x _ _
      rw [pool, if_neg bn, mem_union, mem_powerset, mem_powerset]
      by_cases hxb : ∃ b ∈ B, g x b
      · obtain ⟨b, hb', hxb⟩ := hxb
        right
        intro y hy
        obtain ⟨hyu, hxy⟩ := mem_filter.mp hy
        exact (mem_union.mp hyu).resolve_left fun hya =>
          hg.2 x b y hxb hxy (edge b hb' y hya)
      · left
        intro y hy
        obtain ⟨hyu, hxy⟩ := mem_filter.mp hy
        exact (mem_union.mp hyu).resolve_right fun hyb => hxb ⟨y, hyb, hxy⟩
  · let T := (D.powersetCard t).biUnion C
    have hT : T ⊆ s := by
      intro x hx
      obtain ⟨A, _, hxa⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hxa).1
    refine ⟨D, ∅, T, hD, empty_subset _, hT, ?_⟩
    rw [union_empty]
    refine ⟨by omega, hd.le, ?_, smallPool t ht D hd, ?_⟩
    · calc
        T.card ≤ ∑ A ∈ D.powersetCard t, (C A).card := card_biUnion_le
        _ ≤ ∑ _A ∈ D.powersetCard t, t := sum_le_sum fun A ha =>
          (lt_of_not_ge (fun h' => h ⟨A, ha, h'⟩)).le
        _ = (D.powersetCard t).card * t := by simp
        _ ≤ _ := by
          apply Nat.mul_le_mul_right
          rw [← hd, ← card_powerset]
          exact card_le_card fun A ha => mem_powerset.mpr (mem_powersetCard.mp ha).1
    · intro x hx hxt
      have hr : (row g D x).card ≤ t := by
        by_contra! hgt
        obtain ⟨A, _, hA, ha⟩ := exists_subsuperset_card_eq (empty_subset (row g D x))
          (by simp : (∅ : Finset V).card ≤ t) hgt.le
        exact hxt (mem_biUnion.mpr ⟨A, mem_powersetCard.mpr
          ⟨hA.trans (filter_subset _ _), ha⟩, mem_filter.mpr
          ⟨hx, fun a h => (mem_filter.mp (hA h)).2⟩⟩)
      obtain ⟨A, hA, ha, hc⟩ := exists_subsuperset_card_eq
        (show row g D x ⊆ D from filter_subset _ _) hr (by omega)
      rw [pool, if_pos rfl]
      exact mem_biUnion.mpr ⟨A, mem_powersetCard.mpr ⟨ha, hc⟩, mem_powerset.mpr hA⟩

def Separate (g : I → V → V → Prop) (F : Finset I) (s : Finset V) :=
  ∀ i ∈ F, ∀ j ∈ F, (∀ x ∈ s, ∀ y ∈ s, g i x y ↔ g j x y) → i = j

lemma naive (g : I → V → V → Prop) (F : Finset I) (s : Finset V)
    (hs : Separate g F s) : F.card ≤ 2^(s.card*s.card) := by
  let f := fun i (x : V) (_ : x ∈ s) => row (g i) s x
  have h : F.card ≤ (s.pi (fun _ => s.powerset)).card := by
    apply card_le_card_of_injOn f
    · exact fun i _ => mem_pi.mpr fun x _ => mem_powerset.mpr (filter_subset _ _)
    · intro i hi j hj hij
      apply hs i hi j hj
      intro x hx y hy
      have e : row (g i) s x = row (g j) s x := congrFun (congrFun hij x) hx
      simpa [row, hy] using (show y ∈ row (g i) s x ↔ y ∈ row (g j) s x by rw [e])
  simpa [card_pi, pow_mul] using h

/- 固定块 D 和例外集 T 后，先固定所有顶点在 D 中的邻点集。
   对称性保证剩下的自由度全部落在删去 D 后的诱导子图中。 -/
lemma thin (g : I → V → V → Prop) (hg : ∀ i, TriFree (g i))
    (F : Finset I) (hf : F.Nonempty) (s D T : Finset V)
    (P : Finset (Finset V)) (hp : P.card ≤ 2^(D.card / 2 + 1))
    (hr : ∀ i ∈ F, ∀ x ∈ s, x ∉ T → row (g i) D x ∈ P)
    (hs : Separate g F s) :
    ∃ H ⊆ F, F.card ≤ H.card * 2^((D.card / 2 + 1)*s.card + D.card*T.card) ∧
      Separate g H (s \ D) := by
  let U := ((s \ T).pi (fun _ => P)) ×ˢ (T.pi (fun _ => D.powerset))
  let f := fun i => ((fun x (_ : x ∈ s \ T) => row (g i) D x),
    (fun x (_ : x ∈ T) => row (g i) D x))
  have hfU : ∀ i ∈ F, f i ∈ U := by
    intro i hi
    refine mem_product.mpr ⟨mem_pi.mpr fun x hx => ?_,
      mem_pi.mpr fun x _ => mem_powerset.mpr (filter_subset _ _)⟩
    exact hr i hi x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  obtain ⟨k, _, H, hsub, _, hcard, hsame⟩ := popular hf f U hfU
  refine ⟨H, hsub, hcard.trans (Nat.mul_le_mul_left _ ?_), ?_⟩
  · simp only [U, card_product, card_pi, card_powerset, prod_const, pow_add,
      pow_mul] -- 展开两个独立的编码空间
    apply Nat.mul_le_mul_right
    exact (Nat.pow_le_pow_left (by simpa [pow_add] using hp) _).trans
      (Nat.pow_le_pow_right (by positivity) (card_le_card sdiff_subset))
  intro i hi j hj he
  have hfg := (hsame i hi).trans (hsame j hj).symm
  have eqrow : ∀ x ∈ s, ∀ y ∈ D, g i x y ↔ g j x y := by
    intro x hx y hy
    have e : row (g i) D x = row (g j) D x := by
      by_cases hxt : x ∈ T
      · exact congrFun (congrFun (congrArg Prod.snd hfg) x) hxt
      · exact congrFun (congrFun (congrArg Prod.fst hfg) x) (mem_sdiff.mpr ⟨hx, hxt⟩)
    simpa [row, hy] using (show y ∈ row (g i) D x ↔ y ∈ row (g j) D x by rw [e])
  apply hs i (hsub hi) j (hsub hj)
  intro x hx y hy
  by_cases hyd : y ∈ D
  · exact eqrow x hx y hyd
  by_cases hxd : x ∈ D
  · exact ⟨fun e => (hg j).1 _ _ ((eqrow y hy x hxd).mp ((hg i).1 _ _ e)),
      fun e => (hg i).1 _ _ ((eqrow y hy x hxd).mpr ((hg j).1 _ _ e))⟩
  exact he x (mem_sdiff.mpr ⟨hx,hxd⟩) y (mem_sdiff.mpr ⟨hy,hyd⟩)

/- 记 n 为当前顶点数，d 为删去的块大小。指定 A、B、T 至多花 3n 位，
   各行共花至多 (⌊d/2⌋+1)n + d|T| 位。由于 2t ≤ d ≤ m 且 |T| ≤ L，
   这笔开销不超过下述二次上界在 n 与 n-d 处的差。为免取整，统一乘 4t。 -/
def cost (t m L : ℕ) := (t+10)*m^2 + 4*t*m*L + 4*t*m

lemma budget (t m L n d u : ℕ) (ht : 1 ≤ t) (hd : 2*t ≤ d) (hm : d ≤ m)
    (hu : u ≤ L) (hn : d ≤ n) :
    ((t+10)*(n-d)^2 + cost t m L * (n-d)) +
      ((d/2+1)*n + d*u + 3*n)*(4*t) ≤ (t+10)*n^2 + cost t m L * n := by
  have hd1 : 1 ≤ d := by omega
  have h₁ : ((d/2+1)*n + 3*n)*(4*t) ≤ 2*(t+10)*d*n := by
    have e : (d/2+1+3)*(4*t) ≤ 2*(t+10)*d := by
      nlinarith [Nat.mul_le_mul_right t (show 2*(d/2) ≤ d by omega)]
    nlinarith only [Nat.mul_le_mul_right n e]
  have h₂ : (t+10)*d^2 + d*u*(4*t) ≤ cost t m L * d := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ hd1)
    unfold cost
    have p := Nat.mul_le_mul_left (t+10) (Nat.pow_le_pow_left hm 2)
    have q := Nat.mul_le_mul_left (4*t) (Nat.mul_le_mul hm hu)
    nlinarith only [p, q, Nat.zero_le (4*t*m)]
  set r := n - d
  have en : n = r+d := by omega
  rw [en] at h₁ ⊢
  nlinarith only [h₁, h₂]

def overhead (t : ℕ) := cost t (2^(4*t)) (2^(2^(4*t))*t)

/- 对任意由 s 上的无三角形图彼此区分的有限族 F，
   log₂ |F| ≤ (1/4 + 10/(4t)) |s|² + O_t(|s|)。 -/
set_option maxHeartbeats 1000000 in
lemma graphBound (t : ℕ) (ht : 1 ≤ t) (g : I → V → V → Prop)
    (hg : ∀ i, TriFree (g i)) (s : Finset V) (F : Finset I)
    (hs : Separate g F s) :
    F.card^(4*t) ≤ 2^((t+10)*s.card^2 + overhead t * s.card) := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
  by_cases h : 2^(4*t) ≤ s.card
  case neg =>
    apply (Nat.pow_le_pow_left (naive g F s hs) _).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (Nat.le_add_left _ _)
    unfold overhead cost
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    nlinarith only [Nat.mul_le_mul_left (4*t*s.card) (le_of_not_ge h)]
  rcases F.eq_empty_or_nonempty with he|hf
  · simp [he, show 4*t ≠ 0 by omega]
  choose A B T good using fun i => block t ht s h (g i) (hg i)
  let f := fun i => (A i, B i, T i)
  let U := s.powerset ×ˢ s.powerset ×ˢ s.powerset
  have hfU : ∀ i ∈ F, f i ∈ U := by
    intro i _
    exact mem_product.mpr ⟨mem_powerset.mpr (good i).1, mem_product.mpr
      ⟨mem_powerset.mpr (good i).2.1, mem_powerset.mpr (good i).2.2.1⟩⟩
  obtain ⟨k, _, J, hj, hJ, hcard, hsame⟩ := popular hf f U hfU
  obtain ⟨ha,hb,_,hd,hm,hu,hp,_⟩ := good k
  let D := A k ∪ B k
  have hds : D ⊆ s := union_subset ha hb
  have hr : ∀ i ∈ J, ∀ x ∈ s, x ∉ T k → row (g i) D x ∈ pool t (A k) (B k) := by
    intro i hi
    obtain ⟨ea,eb,et⟩ : A i = A k ∧ B i = B k ∧ T i = T k := by
      simpa only [f, Prod.mk.injEq] using hsame i hi
    unfold D
    rw [← ea, ← eb, ← et]
    exact (good i).2.2.2.2.2.2.2
  obtain ⟨H, _, hthin, hsep⟩ := thin g hg J hJ s D (T k) _ hp hr
    (fun i hi j hj' => hs i (hj hi) j (hj hj'))
  have hdn : D.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2*t) hd)
  have recb := ih _ (sdiff_ssubset hds hdn) H hsep
  rw [card_sdiff_of_subset hds] at recb
  have uc : U.card = 2^(3*s.card) := by
    simp only [U, card_product, card_powerset, ← pow_add]
    congr 1; omega
  rw [uc] at hcard
  have hbnd := hcard.trans (Nat.mul_le_mul_right _ hthin)
  rw [Nat.mul_assoc, ← pow_add] at hbnd
  apply (Nat.pow_le_pow_left hbnd (4*t)).trans
  rw [mul_pow, ← pow_mul]
  apply (Nat.mul_le_mul_right _ recb).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (budget t _ _ _ _ _ ht hd hm hu (card_le_card hds))

/- 覆盖图和严格前驱数一起唯一确定偏序。 -/
abbrev OrderOn (n : ℕ) := {r : Fin n → Fin n → Prop // IsPoset r}

variable {n : ℕ}

def strict (p : OrderOn n) (x y : Fin n) : Prop := p.val x y ∧ x ≠ y

lemma chain {p : OrderOn n} {x y z : Fin n}
    (h : strict p x y) (k : strict p y z) : strict p x z :=
  ⟨p.property.2.2 x y z h.1 k.1, by
    rintro rfl
    exact h.2 (p.property.2.1 x y h.1 k.1)⟩

noncomputable def level (p : OrderOn n) (x : Fin n) : Fin n :=
  ⟨(univ.filter fun y => strict p y x).card, by
    apply lt_of_lt_of_eq _ (show (univ : Finset (Fin n)).card = n by simp)
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨x, mem_univ _, fun h => (mem_filter.mp h).2.2 rfl⟩⟩

lemma level_lt {p : OrderOn n} {x y : Fin n} (h : strict p x y) :
    level p x < level p y := by
  apply Fin.mk_lt_mk.mpr
  apply card_lt_card
  refine (ssubset_iff_of_subset ?_).mpr
    ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩, fun hx => (mem_filter.mp hx).2.2 rfl⟩
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, chain (mem_filter.mp hz).2 h⟩

def step (p : OrderOn n) (x y : Fin n) : Prop :=
  strict p x y ∧ ∀ z, strict p x z → strict p z y → False

def graph (p : OrderOn n) (x y : Fin n) : Prop := step p x y ∨ step p y x

lemma noTriangle (p : OrderOn n) : TriFree (graph p) := by
  have bad : ∀ x y z, step p x y → step p y z → graph p x z → False := by
    intro x y z h k e
    rcases e with e|e
    · exact e.2 y h.1 k.1
    · exact (chain (chain h.1 k.1) e.1).2 rfl
  refine ⟨fun _ _ h => Or.symm h, ?_⟩
  intro x y z a b c
  rcases a with a|a
  · rcases c with c|c
    · exact bad x y z a c b
    rcases b with b|b
    · exact bad x z y b c (Or.inl a)
    · exact bad z x y b a (Or.inl c)
  · rcases b with b|b
    · exact bad y x z a b c
    rcases c with c|c
    · exact bad y z x c b (Or.inl a)
    · exact bad z y x c a (Or.inl b)

lemma recover (p q : OrderOn n) (hl : level p = level q)
    (hg : ∀ x y, graph p x y ↔ graph q x y) (x y : Fin n) :
    p.val x y → q.val x y := by
  generalize he : (level p y).val = k
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih =>
  intro hxy
  by_cases e : x = y
  · subst y; exact q.property.1 _
  let S := univ.filter fun z => p.val x z ∧ strict p z y
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _, p.property.1 _, hxy, e⟩
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (level p) ⟨x,hx⟩
  obtain ⟨hxz,hzy⟩ := (mem_filter.mp hz).2
  have st : step p z y := by
    refine ⟨hzy, fun w hw hw' => ?_⟩
    exact (level_lt hw).not_ge (hmax w (mem_filter.mpr
      ⟨mem_univ _, p.property.2.2 _ _ _ hxz hw.1, hw'⟩))
  have l : (level p z).val < k := by rw [← he]; exact level_lt hzy
  apply q.property.2.2 x z y (ih _ l z rfl hxz)
  rcases (hg z y).mp (Or.inl st) with a|a
  · exact a.1.1
  · have lt := level_lt hzy
    rw [hl] at lt
    exact False.elim (lt.not_ge (level_lt a.1).le)

lemma countEq (n : ℕ) : posetCount n = (univ : Finset (OrderOn n)).card := by
  rw [card_univ, posetCount, Nat.card_eq_fintype_card]

/- 固定前驱数向量后应用图计数上界。向量本身至多有 n^n 种。 -/
lemma upper (n t : ℕ) (ht : 1 ≤ t) :
    (posetCount n)^(4*t) ≤
      2^((t+10)*n^2 + overhead t * n) * (n^n)^(4*t) := by
  rw [countEq]
  let F := (univ : Finset (OrderOn n))
  rcases F.eq_empty_or_nonempty with he|hf
  · change F.card ^ _ ≤ _
    simp [he, show 4*t ≠ 0 by omega]
  obtain ⟨k, _, H, _, _, hc, hs⟩ := popular hf level univ (fun _ _ => mem_univ _)
  have sep : Separate graph H univ := by
    intro p hp q hq h
    have hl := (hs p hp).trans (hs q hq).symm
    have hg := fun x y => h x (mem_univ _) y (mem_univ _)
    apply Subtype.ext
    funext x y
    exact propext ⟨recover p q hl hg x y,
      recover q p hl.symm (fun a b => (hg a b).symm) x y⟩
  have b := graphBound t ht graph noTriangle _ _ sep
  rw [card_univ, Fintype.card_fin] at b
  rw [show (univ : Finset (Fin n → Fin n)).card = n^n by simp] at hc
  apply (Nat.pow_le_pow_left hc (4*t)).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ b

/- 任意从第一层到第二层的边集都定义一个不同的标号偏序。 -/
lemma lower (n : ℕ) : 2^((n/2)*(n-n/2)) ≤ posetCount n := by
  obtain ⟨A, _, ha, hA⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset (Fin n)))
    (by simp : (∅ : Finset (Fin n)).card ≤ n/2) (by simp; omega)
  let D := A ×ˢ (univ \ A)
  let f : Finset (Fin n × Fin n) → OrderOn n := fun E =>
    ⟨fun x y => x = y ∨ (x ∈ A ∧ y ∉ A ∧ (x,y) ∈ E), by
      refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      · rintro x y (e|⟨_,hy,_⟩) h
        · exact e
        · exact h.elim Eq.symm fun h' => (hy h'.1).elim
      · rintro x y z (rfl|⟨hx,hy,h⟩) h'
        · exact h'
        · rcases h' with rfl|h'
          · exact Or.inr ⟨hx,hy,h⟩
          · exact (hy h'.1).elim⟩
  have mem : ∀ E ∈ D.powerset, ∀ x y, (x,y) ∈ E ↔ x ≠ y ∧ (f E).val x y := by
    intro E hE x y
    constructor
    · intro he
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_powerset.mp hE he)
      have hny := (mem_sdiff.mp hy).2
      exact ⟨fun e => hny (e ▸ hx), Or.inr ⟨hx,hny,he⟩⟩
    · rintro ⟨hne, h⟩
      exact (h.resolve_left hne).2.2
  have b : D.powerset.card ≤ (univ : Finset (OrderOn n)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro E hE G hG e
    ext ⟨x,y⟩
    rw [mem E hE, mem G hG, e]
  rw [card_powerset, show D.card = (n/2)*(n-n/2) by
    unfold D; rw [card_product, card_sdiff_of_subset ha, hA, card_univ,
      Fintype.card_fin]] at b
  rw [countEq]
  exact b

lemma pos (n : ℕ) : 0 < (posetCount n : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by positivity) (lower n) : 0 < posetCount n)

lemma logTwo : Real.logb 2 2 = 1 := by
  exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

lemma logLower (n : ℕ) (hn : 1 ≤ n) :
    1/4 - 1/(n : ℝ) ≤ Real.logb 2 (posetCount n) / (n : ℝ)^2 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (2 : ℝ)^((n/2)*(n-n/2)) ≤ posetCount n := by exact_mod_cast lower n
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_pow, logTwo, mul_one, Nat.cast_mul, Nat.cast_sub (by omega)] at hl
  have h₁ : (n : ℝ) ≤ 2 * ((n/2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : n ≤ 2*(n/2)+1)
  have h₂ : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (by omega : 2*(n/2) ≤ n)
  apply le_trans _ (div_le_div_of_nonneg_right hl (by positivity))
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

lemma logUpper (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) :
    Real.logb 2 (posetCount n) / (n : ℝ)^2 ≤
      (1/4 + (10/4)*(1/(t : ℝ))) + ((overhead t : ℝ)/(4*t))*(1/(n : ℝ)) +
        (Real.log n / n) / Real.log 2 := by
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have cp := pos n
  have h : (posetCount n : ℝ)^(4*t) ≤
      (2 : ℝ)^((t+10)*n^2 + overhead t * n) * ((n : ℝ)^n)^(4*t) := by
    exact_mod_cast upper n t ht
  have hu := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_pow, Real.logb_pow, logTwo, mul_one] at hu
  push_cast at hu
  apply le_trans (b := (((t : ℝ)+10)*n^2 + overhead t * (n : ℝ) +
      4*t*(n*Real.logb 2 n)) / (4*t) / (n : ℝ)^2)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < 4*t)).mpr hu
  · apply le_of_eq
    unfold Real.logb
    field_simp

end PosetEnumeration

open PosetEnumeration

theorem OMA.solution : type_of% @OMA.S_mo_74557_c2.main := by
  have hz : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hl : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ)/4 - 1/n) atTop (𝓝 (1/4)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)/4)).sub hz
    filter_upwards [hlim.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with n h hn
    exact lt_of_lt_of_le h (logLower n hn)
  · intro b hb
    have limt : Tendsto (fun t : ℕ => (1 : ℝ)/4 + (10/4)*(1/(t : ℝ)))
        atTop (𝓝 (1/4)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ)/4)).add (hz.const_mul (10/4))
    obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (limt.eventually (gt_mem_nhds hb))).exists
    let c : ℝ := 1/4 + (10/4)*(1/(t : ℝ))
    have limn : Tendsto (fun n : ℕ => c + ((overhead t : ℝ)/(4*t))*(1/(n : ℝ)) +
        (Real.log n / n) / Real.log 2) atTop (𝓝 c) := by
      simpa using ((tendsto_const_nhds (x := c)).add
        (hz.const_mul ((overhead t : ℝ)/(4*t)))).add (hl.div_const (Real.log 2))
    filter_upwards [limn.eventually (gt_mem_nhds (show c < b from ht')),
      eventually_ge_atTop 1] with n h hn
    exact lt_of_le_of_lt (logUpper n t hn ht) h
