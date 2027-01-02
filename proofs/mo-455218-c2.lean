import OMAStatements.S_mo_455218_c2

/-!
把 k+1 位词看成从前 k 位到后 k 位的有向边。以下在每轮自己的颜色坐标中描述，
下一轮会把 0 和 1 对调。记 0^k 为连续 k 个 0。

* 上一段的末位 0 加上本轮标记，得到 0^(k+1) 1 0^k 1，覆盖所有至多有一个 1 的词。
* 上一轮留下的 1^k 0 1^(k-1) 0 覆盖另一族词，即前 k 位恰有一个 0 且首尾相同的词。
* 删除这两族边后，各顶点入度仍等于出度。剩下的边数恰好是 2^(k+1) 减去标记长度。
  从标记末尾的 k 位出发，按 lastExit 规则走完余下的边，前缀长度正好翻倍。
* 分别统计末位为 0 和 1 的边数，可证所有长度为 2 的正整数次幂的前缀都不平衡。
  这就排除了以任意阶 de Bruijn 块开头的拼接。
-/

open OMA.S_mo_455218_c2
namespace MO455218

variable {k : ℕ} {v w : Word}

lemma total (v : Word) : v.count false + v.count true = v.length := by
  induction v with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

lemma mono (b : Bool) (h : v.count (!b) = 0) : v = run b v.length := by
  have ht := total v
  apply List.eq_replicate_of_mem
  intro a ha
  apply Eq.symm
  apply List.count_eq_length.mp _ a ha
  cases b <;> simp at h <;> omega

lemma single (b : Bool) (h : v.count (!b) = 1) :
    ∃ i j : ℕ, i+j+1 = v.length ∧ v = run b i ++ [!b] ++ run b j := by
  induction v with
  | nil => simp at h
  | cons a v ih =>
    by_cases e : a = b
    · subst a
      have hv : v.count (!b) = 1 := by cases b <;> simpa [List.count_cons] using h
      obtain ⟨i,j,hl,he⟩ := ih hv
      exact ⟨i+1,j,by simp; omega, by simp [run, List.replicate_succ]; simpa [run] using he⟩
    · have ha : a = !b := by cases a <;> cases b <;> simp_all
      subst a
      have hv : v.count (!b) = 0 := by simpa [List.count_cons] using h
      exact ⟨0,v.length,by simp,by simpa [run] using congrArg (List.cons (!b)) (mono b hv)⟩

@[simp] lemma memWords : v ∈ words k ↔ v.length = k := by
  induction k generalizing v with
  | zero => simp [words]
  | succ k ih =>
    cases v with
    | nil => simp [words]
    | cons a v => cases a <;> simp [words, ih]

lemma cardWords (k : ℕ) : (words k).card = 2^k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [words, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
      Finset.card_image_of_injective _ (by simp [Function.Injective]),
      Finset.card_image_of_injective _ (by simp [Function.Injective]), ih, pow_succ]
    omega

lemma cardSingle (b : Bool) (k : ℕ) :
    ((words k).filter fun v => v.count (!b) = 1).card = k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    let s := (words k).filter fun v => v.count (!b) = 1
    have eq : ((words (k+1)).filter fun v => v.count (!b) = 1) =
        insert ((!b) :: run b k) (s.image (b :: ·)) := by
      ext v
      cases v with
      | nil => simp
      | cons a v =>
        by_cases e : a = b
        · subst a
          cases b <;> simp [s]
        · have ha : a = !b := by cases a <;> cases b <;> simp_all
          subst a
          have iff : (v.length = k ∧ v.count (!b) = 0) ↔ v = run b k := by
            constructor
            · rintro ⟨rfl,h⟩
              exact mono b h
            · rintro rfl
              cases b <;> simp [run,List.count_replicate]
          cases b <;> simpa [List.count_cons] using iff
    rw [eq, Finset.card_insert_of_notMem (by cases b <;> simp),
      Finset.card_image_of_injective _ (by simp [Function.Injective])]
    exact congrArg (· + 1) ih

@[simp] lemma snocDrop (v : Word) (b : Bool) : (v ++ [b]).dropLast = v := by
  simp

lemma snocOK (h : 0 < v.length) (b : Bool) :
    eligible (v ++ [b]) = true ↔ 2 ≤ v.count true + (if b then 1 else 0) ∧
    (v.count false = 1 → v.head? ≠ some b) := by
  cases v with
  | nil => simp at h
  | cons a v =>
    change eligible ((a::v) ++ [b]) = true ↔ _
    unfold eligible
    rw [snocDrop]
    cases a <;> cases b <;> simp <;> grind

lemma snoc_inj (b : Bool) : Function.Injective (fun v : Word => v ++ [b]) := by
  intro a c h
  exact List.append_cancel_right h

lemma memEdges (v : Word) (k : ℕ) :
    v ∈ edges k ↔ v.length = k+1 ∧ eligible v = true := by
  induction v using List.reverseRecOn with
  | nil => simp [edges]
  | append_singleton v a _ =>
    cases a <;> simp [edges, out]

set_option maxHeartbeats 800000 in
lemma outSizes (hk : 5 ≤ k) :
    (out k false).card + (k+2) = 2^k ∧ (out k true).card + k = 2^k := by
  obtain _|k := k
  · omega
  let z := run false (k+1)
  let q := false :: run true k
  let s := (words (k+1)).filter fun v => v.count true = 1
  let t := (words k).filter fun v => v.count false = 1
  have hz (x : Word) (hx : x.length = k+1) : x = z ↔ x.count true = 0 := by
    constructor
    · rintro rfl
      simp [z,run,List.count_replicate]
    · intro h
      simpa [hx,z] using mono false (v := x) h
  have hq (x : Word) (hx : x.length = k+1) :
      x = q ↔ x.count false = 1 ∧ x.head? = some false := by
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp at hx
      have he : x = run true k ↔ x.count false = 0 := by
        constructor
        · rintro rfl
          simp [run,List.count_replicate]
        · intro h
          simpa [hx] using mono true (v := x) h
      cases a <;> simp [q,he]
  have f : ((words (k+1)).filter fun v => ¬ eligible (v ++ [false]) = true) =
      insert z (insert q s) := by
    ext x
    by_cases hx : x.length = k+1
    · simp only [Finset.mem_filter, memWords, hx, true_and, Finset.mem_insert, s,
        snocOK (v := x) (by omega), hz x hx, hq x hx]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; grind
    · have ne : x ≠ z := by rintro rfl; simp [z,run] at hx
      have ne' : x ≠ q := by rintro rfl; simp [q,run] at hx
      simp [s,hx,ne,ne']
  have g : ((words (k+1)).filter fun v => ¬ eligible (v ++ [true]) = true) =
      insert z (t.image (true :: ·)) := by
    ext x
    by_cases hx : x.length = k+1
    · simp only [Finset.mem_filter, memWords, hx, true_and, Finset.mem_insert,
        snocOK (v := x) (by omega), hz x hx]
      cases x with
      | nil => simp at hx
      | cons a x =>
        simp at hx
        cases a <;> simp [t,hx, ← List.count_eq_zero]
    · have ne : x ≠ z := by rintro rfl; simp [z,run] at hx
      simp [hx,ne,t]
      rintro y hy _ rfl
      simp [hy] at hx
  have hs : s.card = k+1 := cardSingle false _
  have ht : t.card = k := cardSingle true _
  have h1 := (words (k+1)).card_filter_add_card_filter_not (fun v => eligible (v ++ [false]) = true)
  have h2 := (words (k+1)).card_filter_add_card_filter_not (fun v => eligible (v ++ [true]) = true)
  have zq : z ≠ q := by
    intro he
    have := congrArg (List.count true) he
    simp [z,q,run,List.count_replicate] at this
    omega
  rw [f, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, zq, false_or]; simp [s,z,run,List.count_replicate]),
    Finset.card_insert_of_notMem (by simp [s,q,run]; omega),
    hs, cardWords] at h1
  rw [g, Finset.card_insert_of_notMem (by simp [z,run,List.replicate_succ]),
    Finset.card_image_of_injective _ (by simp [Function.Injective]), ht, cardWords] at h2
  exact ⟨by unfold out; simpa [Nat.add_assoc] using h1,h2⟩

def ones (r : Finset Word) := (r.filter fun w => w.getLast? = some true).card

lemma edgeSizes (hk : 5 ≤ k) :
    (edges k).card + (2*k+2) = 2^(k+1) ∧ ones (edges k) + k = 2^k := by
  obtain ⟨hf,ht⟩ := outSizes hk
  constructor
  · rw [edges, Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]),
      Finset.card_image_of_injective _ (snoc_inj false),
      Finset.card_image_of_injective _ (snoc_inj true), pow_succ]
    omega
  · simpa [ones,edges,Finset.filter_union,Finset.filter_image,
      Finset.card_image_of_injective _ (snoc_inj true)] using ht

lemma consOK (h : 0 < v.length) (b : Bool) :
    eligible (b :: v) = true ↔ 2 ≤ v.count true + (if b then 1 else 0) ∧
    (v.count false = 1 → v.getLast? ≠ some b) := by
  induction v using List.reverseRecOn with
  | nil => simp at h
  | append_singleton v a _ =>
    change eligible ((b::v) ++ [a]) = true ↔ _
    rw [snocOK (by simp)]
    cases a <;> cases b <;> simp

def hit (r : Finset Word) (w : Word) : ℕ := if w ∈ r then 1 else 0

def incoming (r : Finset Word) (v : Word) := hit r (false::v) + hit r (true::v)
def outgoing (r : Finset Word) (v : Word) := hit r (v ++ [false]) + hit r (v ++ [true])

lemma balanced (hk : 5 ≤ k) (hv : v.length = k) :
    incoming (edges k) v = outgoing (edges k) v := by
  have hp : 0 < v.length := by omega
  simp only [incoming,outgoing,hit,memEdges,List.length_cons,List.length_append,
    hv, true_and, snocOK hp, consOK hp]
  have ht := total v
  by_cases h : v.count false = 1
  have hm : v.count false = 1 → true ∈ v := by intro he; exact List.count_pos_iff.mp (by omega)
  · have hx : v.head? ≠ none := by simp; intro e; simp [e] at hp
    have hy : v.getLast? ≠ none := by simp; intro e; simp [e] at hp
    have h2 : 2 ≤ v.count true := by omega
    rcases h₁ : v.head? with _|(_|_) <;> rcases h₂ : v.getLast? with _|(_|_) <;>
      simp_all
  · simp [h,add_comm]

lemma lastValid (hk : 5 ≤ k) (hv : v.length = k) (hp : 1 ≤ v.count true) :
    v ++ [lastExit v] ∈ edges k := by
  have ht := total v
  rw [memEdges, snocOK (by omega)]
  refine ⟨by simp [hv], ?_⟩
  by_cases h : v.count false = 1
  · have hb : 3 ≤ v.count true := by omega
    rcases e : v.head? with _|(_|_) <;>
      simp [lastExit,e,h,show v.count true ≠ 1 by omega,show v.count true ≠ 2 by omega] <;>
      grind
  · by_cases hw : v.count true = 1
    · simp [lastExit, hw, h]
    · exact ⟨by omega, by simp [h]⟩

/- 沿保留边必然抵达根。先移位至只剩一个 1，再产生相邻的两个 1，
将它们移到最前端。用对保留边封闭且避开根的顶点集必为空来表述。 -/
set_option maxHeartbeats 800000 in
lemma drain (hk : 5 ≤ k) (S : Word → Prop) (hr : ¬ S (root k))
    (len : ∀ v, S v → v.length = k)
    (pos : ∀ v, S v → 1 ≤ v.count true)
    (step : ∀ v, S v → ∀ b, lastExit v = b → S (v.tail ++ [b])) :
    ∀ v, ¬ S v := by
  have head (j : ℕ) (hs : S (true :: run false j)) : False := by
    have hl := len _ hs
    simp [run] at hl
    have h := step _ hs true (by simp [lastExit,run,List.count_replicate])
    apply hr
    simpa [root, ← hl] using h
  have pair (x : Word) (j : ℕ)
      (hw : (x ++ [true,true] ++ run false j).count true ≤ 3)
      (hs : S (x ++ [true,true] ++ run false j)) : False := by
    induction x generalizing j with
    | nil =>
      have hl := len _ hs
      simp [run] at hl
      have h := step _ hs false (by
        cases j with
        | zero => omega
        | succ j => simp [lastExit,run,List.replicate_succ',List.reverse_append,
            List.count_replicate])
      apply head (j+1)
      simpa [run,List.replicate_succ'] using h
    | cons a x ih =>
      have hl := len _ hs
      have ht := total ((a :: x) ++ [true,true] ++ run false j)
      have hz : ((a :: x) ++ [true,true] ++ run false j).count false ≠ 1 := by omega
      have hc : 2 ≤ ((a :: x) ++ [true,true] ++ run false j).count true := by
        cases a <;> simp [run,List.count_replicate]
      have he : (((a :: x) ++ [true,true] ++ run false j).reverse.take 2) ≠ [true,false] := by
        cases j <;> simp [run,List.replicate_succ',List.reverse_append]
      have h := step _ hs false (by
        simp only [lastExit,decide_eq_false_iff_not]; grind)
      apply ih (j+1)
      · simp [run,List.count_replicate,List.count_cons] at hw ⊢
        split at hw <;> omega
      · simpa [run,List.replicate_succ'] using h
  have one (v : Word) (hw : v.count true = 1) (hs : S v) : False := by
    have h := step _ hs true (by simp [lastExit,hw])
    cases v with
    | nil => simp at hw
    | cons a v =>
      cases a with
      | true =>
        have hv : v.count (!false) = 0 := by simpa using hw
        rw [mono false hv] at hs
        exact head _ hs
      | false =>
        simp at hw h
        induction v using List.reverseRecOn with
        | nil => simp at hw
        | append_singleton x a _ =>
          cases a with
          | true =>
            apply pair x 0
            · simp [run] at hw ⊢; omega
            · simpa [run] using h
          | false =>
            simp at hw
            have hz := step _ h true (by simp [lastExit,hw])
            cases x with
            | nil => simp at hw
            | cons c x =>
              apply pair (x ++ [false]) 0
              · cases c <;> simp [run] at hw ⊢ <;> omega
              · simpa [run] using hz
  have zeros (x : Word) (j : ℕ) (hs : S (x ++ run false (j+1))) : False := by
    induction x generalizing j with
    | nil =>
      have h := pos _ hs
      simp [run,List.count_replicate] at h
    | cons a x ih =>
      by_cases hw : ((a::x) ++ run false (j+1)).count true = 1
      · exact one _ hw hs
      have he : lastExit ((a::x) ++ run false (j+1)) = false := by
        simp only [lastExit,hw,decide_eq_false_iff_not]
        cases a <;> simp [run,List.replicate_succ',List.count_replicate]
      have h := step _ hs false he
      apply ih (j+1)
      simpa [run,List.replicate_succ'] using h
  have heavy (x : Word) (hs : S x) (hw : 3 ≤ x.count true)
      (he : x.count false ≠ 1) : False := by
    apply zeros x.tail 0
    exact step _ hs false (by
      simp only [lastExit,decide_eq_false_iff_not]; grind)
  intro x hs
  have hp := pos _ hs
  have hl := len _ hs
  have ht := total x
  by_cases hw : x.count true = 1
  · exact one _ hw hs
  by_cases he : x.head? = some false ∧ x.count false = 1
  · have h := step _ hs true (by simp [lastExit,he])
    cases x with
    | nil => simp at hp
    | cons a x =>
      cases a <;> simp at he
      apply heavy _ h <;> simp at ht hl ⊢ <;> omega
  by_cases hx : x.count true = 2 ∧ x.reverse.take 2 = [true,false]
  · have h := step _ hs true (by simp [lastExit,hx])
    induction x using List.reverseRecOn with
    | nil => simp at hx
    | append_singleton y a _ =>
      cases a with
      | false => simp at hx
      | true =>
        cases y with
        | nil => simp at hx
        | cons c y =>
          apply pair y 0
          · cases c <;> simp [run] at hx ⊢ <;> omega
          · simpa [run] using h
  exact zeros x.tail 0 (step _ hs false (by simp only [lastExit,decide_eq_false_iff_not]; grind))

variable {r : Finset Word}

def mark (v u : Word) : ℕ := if v = u then 1 else 0

lemma decreaseOut (b : Bool) (h : v ++ [b] ∈ r) (u : Word) :
    outgoing (r.erase (v ++ [b])) u + mark u v = outgoing r u := by
  by_cases e : u = v
  · subst u
    cases b <;> simp [mark,outgoing,hit,h,add_comm]
  · cases b <;> simp [mark,outgoing,hit,e]

lemma decreaseIn (a : Bool) (h : a :: v ∈ r) (u : Word) :
    incoming (r.erase (a :: v)) u + mark u v = incoming r u := by
  by_cases e : u = v
  · subst u
    cases a <;> simp [mark,incoming,hit,h,add_comm]
  · cases a <;> simp [mark,incoming,hit,e]

def Live (r : Finset Word) (u : Word) := ∃ b : Bool, u ++ [b] ∈ r

lemma live_iff (u : Word) : Live r u ↔ 0 < outgoing r u := by
  simp only [Live,Bool.exists_bool,outgoing,hit]
  split_ifs <;> simp_all

/-- 剩余边集的度差由当前位置和根决定。有出边可用的顶点仍保留最后一条出边。 -/
structure Inv (k : ℕ) (r : Finset Word) (v : Word) : Prop where
  sub : r ⊆ edges k
  len : v.length = k
  bal : ∀ u : Word, u.length = k →
    incoming r u + mark u v = outgoing r u + mark u (root k)
  keep : ∀ u, Live r u → u ++ [lastExit u] ∈ r

lemma liveFacts (sub : r ⊆ edges k) (h : Live r v) :
    v.length = k ∧ 1 ≤ v.count true := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨hl,he⟩ := (memEdges _ _).mp (sub hb)
  simp at hl
  have h2 : 2 ≤ (v ++ [b]).count true := by
    unfold eligible at he
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
  rw [List.count_append] at h2
  have h1 := total [b]
  simp only [List.length_singleton] at h1
  omega

lemma initialInv (hk : 5 ≤ k) : Inv k (edges k) (root k) := by
  refine ⟨Finset.Subset.refl _, by simp [root,run]; omega, ?_, ?_⟩
  · intro u hu
    rw [balanced hk hu]
  · intro u hu
    obtain ⟨hl,hp⟩ := liveFacts (Finset.Subset.refl _) hu
    exact lastValid hk hl hp

lemma Inv.next (hk : 5 ≤ k) (h : Inv k r v) (b : Bool)
    (hb : v ++ [b] ∈ r) (hp : b = lastExit v → v ++ [!b] ∉ r) :
    Inv k (r.erase (v ++ [b])) (v.tail ++ [b]) := by
  have hl := h.len
  refine ⟨(Finset.erase_subset _ _).trans h.sub, by simp; omega, ?_, ?_⟩
  · intro u hu
    have hin : incoming (r.erase (v ++ [b])) u + mark u (v.tail ++ [b]) = incoming r u := by
      cases v with
      | nil => simp at hl; omega
      | cons a v => exact decreaseIn (v := v ++ [b]) a hb u
    have hout := decreaseOut b hb u
    have he := h.bal u hu
    omega
  · rintro u ⟨c,hc⟩
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hc
    refine Finset.mem_erase.mpr ⟨?_, h.keep u ⟨c,hm⟩⟩
    intro e
    have eu : u = v := by simpa using congrArg List.dropLast e
    subst u
    have eb : b = lastExit v := by simpa [eq_comm] using e
    have ec : c = !b := by
      cases b <;> cases c <;> simp_all
    exact hp eb (ec ▸ hm)

/-- 走不动时必在根。此时还有出边的顶点集对保留边封闭，故没有剩余边。 -/
lemma Inv.stop (hk : 5 ≤ k) (h : Inv k r v) (dead : ¬ Live r v) : v = root k ∧ r = ∅ := by
  have he : v = root k := by
    have hb := h.bal v h.len
    rw [live_iff] at dead
    by_contra hn
    simp [mark,hn] at hb
    omega
  subst v
  have no : ∀ u, ¬ Live r u := by
    apply drain hk (Live r) dead (fun _ l => (liveFacts h.sub l).1)
      (fun _ l => (liveFacts h.sub l).2)
    intro u hu b hb
    have hm := h.keep u hu
    rw [hb] at hm
    have hl := (liveFacts h.sub hu).1
    have hi : 0 < incoming r (u.tail ++ [b]) := by
      cases u with
      | nil => simp at hl; omega
      | cons a u => cases a <;> simp [incoming,hit] at hm ⊢ <;> simp [hm]
    have hx := h.bal (u.tail ++ [b]) (by simp; omega)
    rw [live_iff]
    omega
  refine ⟨rfl, Finset.eq_empty_of_forall_notMem ?_⟩
  intro w hw
  induction w using List.reverseRecOn with
  | nil => simpa [memEdges] using h.sub hw
  | append_singleton u b _ => exact no u ⟨b,hw⟩

lemma ones_erase (b : Bool) (hb : v ++ [b] ∈ r) :
    ones (r.erase (v ++ [b])) + (if b then 1 else 0) = ones r := by
  unfold ones
  rw [Finset.filter_erase]
  cases b with
  | false => rw [Finset.erase_eq_of_notMem (by simp)]; rfl
  | true =>
    have h : v ++ [true] ∈ r.filter (fun w => w.getLast? = some true) := by simp [hb]
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨_,h⟩
    simp; omega

def WalkSpec (k : ℕ) (r : Finset Word) (v u : Word) : Prop :=
  u.length = r.card ∧ u.count true = ones r ∧ root k <:+ v ++ u ∧
    ∀ w ∈ r, w <:+: v ++ u

lemma doneWalk (hk : 5 ≤ k) (h : Inv k r v) (hd : ¬ Live r v) : WalkSpec k r v [] := by
  obtain ⟨rfl,rfl⟩ := h.stop hk hd
  simp [WalkSpec,ones]

set_option maxHeartbeats 800000 in
lemma walkSpec (hk : 5 ≤ k) (f : ℕ) (h : Inv k r v) (hf : r.card ≤ f) :
    WalkSpec k r v (walk f r v) := by
  induction f generalizing r v with
  | zero =>
    have he : r = ∅ := Finset.card_eq_zero.mp (by omega)
    exact doneWalk hk h (by simp [Live,he])
  | succ f ih =>
    let b := if v ++ [!(lastExit v)] ∈ r then !(lastExit v) else lastExit v
    rw [walk]
    change WalkSpec k r v (if v ++ [b] ∈ r then
      b :: walk f (r.erase (v ++ [b])) (v.tail ++ [b]) else [])
    split
    next hb =>
      have hp : b = lastExit v → v ++ [!b] ∉ r := by
        unfold b
        split <;> simp_all
      have hn := h.next hk b hb hp
      have hc := Finset.card_erase_of_mem hb
      have hpos := Finset.card_pos.mpr ⟨_,hb⟩
      obtain ⟨hl,ho,hs,ha⟩ := ih hn (by omega)
      let u := walk f (r.erase (v ++ [b])) (v.tail ++ [b])
      have hsuf : v.tail ++ [b] ++ u <:+ v ++ b :: u := by
        cases v with
        | nil => simp
        | cons a v => exact ⟨[a],by simp⟩
      refine ⟨by rw [List.length_cons]; omega, ?_, hs.trans hsuf, ?_⟩
      · rw [List.count_cons, ho]
        simpa only [beq_iff_eq] using ones_erase b hb
      · intro w hw
        by_cases e : w = v ++ [b]
        · subst w
          simpa using (List.prefix_append (v ++ [b]) u).isInfix
        · exact (ha _ (Finset.mem_erase.mpr ⟨e,hw⟩)).trans hsuf.isInfix
    next hb =>
      apply doneWalk hk h
      intro hv
      have hm := h.keep _ hv
      unfold b at hb
      split at hb <;> contradiction

def signal (k : ℕ) := false :: marker k
def prior (k : ℕ) := (signal (k-1)).map Bool.not

lemma window (b : Bool) (i j s t : ℕ) (hi : i ≤ s) (hj : j ≤ t) :
    run b i ++ [!b] ++ run b j <:+: run b s ++ [!b] ++ run b t := by
  refine ⟨run b (s-i), run b (t-j), ?_⟩
  have h₁ : run b s = run b (s-i) ++ run b i := by
    unfold run
    rw [← List.replicate_add, Nat.sub_add_cancel hi]
  have h₂ : run b t = run b j ++ run b (t-j) := by
    unfold run
    rw [← List.replicate_add, Nat.add_sub_of_le hj]
  rw [h₁,h₂]
  simp

lemma signalEq (k : ℕ) :
    signal k = run false (k+1) ++ [true] ++ run false k ++ [true] := by
  simp [signal,marker,run,List.replicate_succ]

lemma priorEq (hk : 5 ≤ k) :
    prior k = run true k ++ [false] ++ run true (k-1) ++ [false] := by
  simp [prior, signalEq,run,show k-1+1 = k by omega]

lemma smallWeight (hl : w.length = k+1) (hc : w.count true < 2) :
    w <:+: signal k := by
  rw [signalEq]
  by_cases hz : w.count true = 0
  · have hw := mono false (v := w) hz
    rw [hl] at hw
    rw [hw]
    exact (List.prefix_append _ _).isInfix.trans
      ((List.prefix_append _ _).isInfix.trans (List.prefix_append _ _).isInfix)
  · obtain ⟨i,j,he,hw⟩ := single false (v := w) (by simp; omega)
    rw [hw]
    exact (window false i j (k+1) k (by omega) (by omega)).trans
      (List.prefix_append _ _).isInfix

lemma omitted (hk : 5 ≤ k) (hl : w.length = k+1) (hc : 2 ≤ w.count true)
    (hn : w ∉ edges k) : w <:+: prior k := by
  rw [priorEq hk]
  induction w using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton v a _ =>
    have hv : v.length = k := by simpa using hl
    have h : v.count false = 1 ∧ (v ++ [a]).head? = some a := by
      by_contra hh
      apply hn
      rw [memEdges]
      refine ⟨hl, ?_⟩
      unfold eligible
      rw [snocDrop,decide_eq_true hc]
      have he : (v ++ [a]).getLast? = some a := by simp
      rw [he]
      grind
    obtain ⟨i,j,he,hw⟩ := single true (v := v) h.1
    rw [hw] at h ⊢
    cases i with
    | zero =>
      have ha : a = false := by simpa [run,eq_comm] using h.2
      have hj : j = k-1 := by omega
      subst j a
      simpa [run] using (List.suffix_append (run true k) (false :: (run true (k-1) ++ [false]))).isInfix
    | succ i =>
      have ha : a = true := by simpa [run,List.replicate_succ,eq_comm] using h.2
      subst a
      have hi := window true (i+1) (j+1) k (k-1) (by omega) (by omega)
      have hj : run true (j+1) = run true j ++ [true] := List.replicate_succ'
      rw [hj] at hi
      simpa using hi.trans (List.prefix_append _ [false]).isInfix

lemma rootEnd (hk : 5 ≤ k) : root k <:+ marker k := by
  refine ⟨run false k ++ [true,false], ?_⟩
  have h : run false k = false :: run false (k-1) := by
    conv => lhs; rw [show k = k-1+1 by omega,run,List.replicate_succ]
    rfl
  unfold marker root
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [← List.cons_append, ← h]

def tour (k : ℕ) := walk (2^(k+1)) (edges k) (root k)

lemma tourSpec (hk : 5 ≤ k) : WalkSpec k (edges k) (root k) (tour k) :=
  walkSpec hk _ (initialInv hk) (by have := (edgeSizes hk).1; omega)

lemma blockFacts (hk : 5 ≤ k) :
    (block k).length = 2^(k+1) ∧ (block k).count true + k = 2^k + 2 ∧
    [false,true] <:+ block k ∧ ∀ w ∈ edges k, w <:+: block k := by
  obtain ⟨hl,ho,hs,ha⟩ := tourSpec hk
  obtain ⟨hc,ht⟩ := edgeSizes hk
  obtain ⟨x,hx⟩ := rootEnd hk
  have hsub : root k ++ tour k <:+ block k :=
    ⟨x, by change _ = marker k ++ tour k; rw [← hx,List.append_assoc]⟩
  refine ⟨?_,?_,?_,fun w hw => (ha w hw).trans hsub.isInfix⟩
  · change (marker k ++ tour k).length = _
    simp [hl,marker,run]
    omega
  · change (marker k ++ tour k).count true + k = _
    simp [ho,marker,run,List.count_replicate]
    omega
  · apply List.IsSuffix.trans _ (hs.trans hsub)
    refine ⟨run false (k-2),?_⟩
    have he : run false (k-1) = run false (k-2) ++ [false] := by
      conv => lhs; rw [show k-1 = k-2+1 by omega,run,List.replicate_succ']
      rfl
    simp [root,he]

def seed : Word :=
  [
    false, false, false, true, true, true, false, false,
    false, true, false, true, false, false, false, false,
    false, false, false, true, false, false, true, false,
    true, true, false, true, true, true, true, false,
    true, false, true, false, true, true, true, false,
    false, true, true, false, false, true, false, true,
    true, false, true, false, false, true, true, true,
    true, true, false, true, true, true, true, false]

def covers (n : ℕ) (u : Word) := ∀ w : Word, w.length = n → w <:+: u

lemma expandWords (k : ℕ) (p : Word → Prop) : (∀ w ∈ words (k+1), p w) ↔
    (∀ w ∈ words k, p (false :: w)) ∧ (∀ w ∈ words k, p (true :: w)) := by
  simp only [words,Finset.forall_mem_union,Finset.forall_mem_image]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
lemma seedCovers (n : ℕ) (hn : n ≤ 5) : covers n (seed.take (2^(n+1))) := by
  have h : ∀ w ∈ words n, w <:+: seed.take (2^(n+1)) := by
    interval_cases n <;>
      simp only [expandWords, show words 0 = {[]} from rfl, Finset.mem_singleton, forall_eq] <;>
      decide
  exact fun w hw => h w (memWords.mpr hw)

lemma seedPrior : prior 5 <:+: seed := by decide
lemma seedLen : seed.length = 64 := by decide
lemma seedTrue : seed.count true = 33 := by decide
lemma seedEnd : [false] <:+ seed := by decide

/-- 只收集从 v 内的 b 开始的窗口，去掉首位。u 提供越过 v 末端所需的比特。 -/
def starts (n : ℕ) (b : Bool) (u : Word) : Word → Finset Word
  | [] => ∅
  | a::v => if a = b then insert ((v ++ u).take n) (starts n b u v)
    else starts n b u v

lemma startsCard (n : ℕ) (b : Bool) (u v : Word) :
    (starts n b u v).card ≤ v.count b := by
  induction v with
  | nil => simp [starts]
  | cons a v ih =>
    by_cases e : a = b
    · subst a
      rw [starts, if_pos rfl, List.count_cons_self]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih _)
    · simpa [starts,e,List.count_cons] using ih

lemma startsMem (n : ℕ) (b : Bool) (u v w : Word) (i : ℕ) (hi : i < v.length)
    (he : ((v ++ u).drop i).take (n+1) = b::w) : w ∈ starts n b u v := by
  induction v generalizing i with
  | nil => simp at hi
  | cons a v ih =>
    cases i with
    | zero =>
      simp at he
      simp [starts,he]
    | succ i =>
      have hm := ih i (by simpa using hi) (by simpa using he)
      rw [starts]
      split <;> simp [hm]

lemma dbBalance (n : ℕ) (u : Word) (h : deBruijn (n+1) u) :
    2*u.count true = 2^(n+1) := by
  have lower (b : Bool) : 2^n ≤ u.count b := by
    rw [← cardWords]
    apply le_trans _ (startsCard n b u u)
    apply Finset.card_le_card
    intro w hw
    obtain ⟨i,hi,he⟩ := h.2 (b::w) (by simp [memWords.mp hw])
    exact startsMem n b u u w i hi he
  have hl := h.1
  have ht := total u
  have hf := lower false
  have h1 := lower true
  rw [pow_succ] at hl ⊢
  omega

lemma paint (t : ℕ) : colour t = id ∨ colour t = Bool.not := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rcases ih with h|h
    · right; funext b; simp [colour,h]
    · left; funext b; simp [colour,h]

lemma paintInj (t : ℕ) : Function.Injective (colour t) := by
  rcases paint t with h|h <;> simp [h,Function.Injective]

lemma paintTotal (t : ℕ) (v : Word) :
    v.count (colour (t+1) true) + v.count (colour t true) = v.length := by
  rcases paint t with h|h <;> simp [colour,h,add_comm]

lemma signalIn (t : ℕ) (he : [colour t false] <:+ build seed t) :
    (signal (t+5)).map (colour t) <:+: build seed (t+1) := by
  obtain ⟨u,hu⟩ := he
  refine ⟨u,(tour (t+5)).map (colour t),?_⟩
  rw [build,← hu]
  change _ = _ ++ (marker _ ++ tour _).map _
  simp [signal]

/-- 下一轮中记作 1 的比特，在当前前缀中的个数比一半多 1 至 k-3。 -/
structure Good (t : ℕ) : Prop where
  len : (build seed t).length = 2^(t+6)
  prior_in : (prior (t+5)).map (colour t) <:+: build seed t
  ending : [colour t false] <:+ build seed t
  lower : 2^(t+5) < (build seed t).count (colour t true)
  upper : (build seed t).count (colour t true) + 3 ≤ 2^(t+5) + (t+5)

set_option maxHeartbeats 800000 in
lemma good (t : ℕ) : Good t := by
  induction t with
  | zero =>
    refine ⟨seedLen, ?_,seedEnd,?_,?_⟩
    · simpa [colour,build] using seedPrior
    · change 2^5 < seed.count true
      rw [seedTrue]; decide
    · change seed.count true + 3 ≤ 2^5 + 5
      rw [seedTrue]; decide
  | succ t ih =>
    obtain ⟨hl,ho,hs,_⟩ := blockFacts (k := t+5) (by omega)
    have hn : (build seed (t+1)).length = 2^(t+1+6) := by
      rw [build,List.length_append,List.length_map,ih.len,hl]
      change 2^(t+6) + 2^(t+6) = 2^(t+6+1)
      rw [pow_succ 2 (t+6)]; omega
    have hc := paintTotal t (build seed (t+1))
    rw [hn] at hc
    have hprev : (build seed (t+1)).count (colour t true) =
        (build seed t).count (colour t true) + (block (t+5)).count true := by
      rw [build,List.count_append,List.count_map_of_injective _ _ (paintInj t)]
    have hlo := ih.lower
    have hup := ih.upper
    change _ + _ = 2^(t+5+1+1) at hc
    rw [pow_succ,pow_succ] at hc
    refine ⟨hn,?_,?_,?_,?_⟩
    · have he : (prior (t+1+5)).map (colour (t+1)) = (signal (t+5)).map (colour t) := by
        change ((signal (t+5)).map Bool.not).map (colour (t+1)) = _
        rw [List.map_map]
        congr 1
        funext b
        simp [colour]
      rw [he]
      exact signalIn t ih.ending
    · obtain ⟨x,hx⟩ := hs
      refine ⟨build seed t ++ (x ++ [false]).map (colour t),?_⟩
      simp [build,← hx,colour]
    · change 2^(t+5+1) < _
      rw [pow_succ]
      omega
    · change _ ≤ 2^(t+5+1) + _
      rw [pow_succ]
      omega

lemma buildCovers (t : ℕ) : covers (t+6) (build seed (t+1)) := by
  intro u hu
  let w := u.map (colour t)
  have hw : w.length = t+5+1 := by simpa [w] using hu
  have he : w.map (colour t) = u := by
    rcases paint t with h|h <;> simp [w,h,Function.comp_def]
  rw [← he]
  have hk : 5 ≤ t+5 := by omega
  by_cases hm : w ∈ edges (t+5)
  · have hin := (blockFacts hk).2.2.2 w hm
    rw [build]
    exact (hin.map (colour t)).trans (List.suffix_append _ _).isInfix
  by_cases hc : w.count true < 2
  · exact ((smallWeight hw hc).map (colour t)).trans (signalIn t (good t).ending)
  · have hin := (omitted hk hw (by omega) hm).map (colour t)
    rw [build]
    exact (hin.trans (good t).prior_in).trans (List.prefix_append _ _).isInfix

lemma nested {s t : ℕ} (h : s ≤ t) : build seed s <+: build seed t := by
  induction h with
  | refl => simp
  | step _ ih =>
    rw [build]
    exact ih.trans (List.prefix_append _ _)

lemma budget (m : ℕ) : m < 2^(rounds m+6) ∧ 2^(rounds m+6) ≤ 2*m+64 := by
  unfold rounds
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  constructor
  · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases he : Nat.log 2 m + 1 ≤ 6
  · rw [Nat.sub_eq_zero_of_le he]
    norm_num
  · have hp : m ≠ 0 := by rintro rfl; simp at he
    have hl := Nat.pow_log_le_self 2 hp
    rw [Nat.sub_add_cancel (by omega),pow_succ]
    omega

def stream (i : ℕ) : Bool :=
  (build seed (rounds i))[i]'(by rw [(good _).len]; exact (budget i).1)

lemma prefixAt (t : ℕ) : initial stream (2^(t+6)) = build seed t := by
  apply List.ext_getElem
  · simp [initial,(good t).len]
  intro i hi hj
  simp only [initial,List.getElem_map,List.getElem_range,stream]
  rcases le_total (rounds i) t with h|h
  · exact (nested h).getElem (by rw [(good _).len]; exact (budget i).1)
  · exact ((nested h).getElem hj).symm

lemma smaller (a b : ℕ) (hab : a ≤ b) :
    initial stream a = (initial stream b).take a := by
  apply List.ext_getElem
  · simp [initial, min_eq_left hab]
  intro i hi hj
  simp [initial]

lemma coverage (n : ℕ) : covers n (initial stream (2^(n+1))) := by
  by_cases hn : n ≤ 5
  · rw [smaller _ (2^(0+6)) (Nat.pow_le_pow_right (by decide) (by omega)),prefixAt]
    exact seedCovers _ hn
  · obtain ⟨t,rfl⟩ : ∃ t, n = t+6 := ⟨n-6, by omega⟩
    change covers _ (initial stream (2^(t+1+6)))
    rw [prefixAt]
    exact buildCovers _

lemma unbalanced (n : ℕ) (hn : 0 < n) :
    2 * (initial stream (2^n)).count true ≠ 2^n := by
  by_cases h : n ≤ 5
  · rw [smaller _ (2^(0+6)) (Nat.pow_le_pow_right (by decide) (by omega)),prefixAt]
    interval_cases n <;> decide
  obtain ⟨t,rfl⟩ : ∃ t, n = t+6 := ⟨n-6, by omega⟩
  rw [prefixAt]
  have hu := (good t).lower
  have hl := (good t).len
  have ht := total (build seed t)
  rw [pow_succ] at hl ⊢
  cases e : colour t true <;> rw [e] at hu <;> omega

end MO455218

open MO455218 in
theorem OMA.solution : type_of% @OMA.S_mo_455218_c2.main := by
  refine ⟨stream,coverage,⟨seed,seedLen,prefixAt,?_⟩,?_⟩
  · intro m
    obtain ⟨hl,hu⟩ := budget m
    exact ⟨hl.le,hu,by rw [smaller _ _ hl.le,prefixAt]⟩
  · rintro (_|n) hn hd
    · omega
    exact unbalanced _ hn (dbBalance _ _ hd)
