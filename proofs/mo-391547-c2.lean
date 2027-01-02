import OMAStatements.S_mo_391547_c2

namespace RunBijection
open OMA.S_mo_391547_c2

/- 从字的末次插入恢复插入坐标。 -/
private def encode : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | n+1, w => encode n (w.erase (n+1)) ++ [(w.takeWhile (· != n+1)).getLast?.getD 0]

private theorem valid_snoc (x p : ℕ) (c : List ℕ) :
    Valid x (c ++ [p]) ↔ Valid x c ∧ p < x + c.length := by
  induction c generalizing x with
  | nil => simp [Valid]
  | cons a c ih =>
    simp only [List.cons_append, Valid, ih, List.length_cons]
    rw [show x + 1 + c.length = x + (c.length + 1) by omega, and_assoc]

private theorem decode_snoc (x p : ℕ) (c w : List ℕ) :
    decode x w (c ++ [p]) = put p (x + c.length) (decode x w c) := by
  induction c generalizing x w with
  | nil => simp [decode]
  | cons a c ih =>
    simp only [List.cons_append, decode, ih, List.length_cons]
    rw [show x + 1 + c.length = x + (c.length + 1) by omega]

private theorem word_mem {n p : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    p ∈ w ↔ 0 < p ∧ p < n+1 := by
  rw [hw.mem_iff, List.mem_range']
  simp only [one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨p-1, by omega, by omega⟩

private theorem word_next (n : ℕ) :
    (List.range' 1 (n+1)).Perm ((n+1) :: List.range' 1 n) := by
  rw [List.range'_concat, one_mul, Nat.add_comm 1 n]
  exact List.perm_append_comm

private theorem avoid {p : ℕ} {a : List ℕ} (h : p ∉ a) :
    ∀ i ∈ a, (i != p) = true := by
  intro i hi
  have hi' : i ≠ p := by rintro rfl; exact h hi
  simp [hi']

private theorem put_at {n : ℕ} {a b : List ℕ}
    (h : (a ++ b).Perm (List.range' 1 n)) :
    a.getLast?.getD 0 < n+1 ∧ put (a.getLast?.getD 0) (n+1) (a ++ b) = a ++ (n+1) :: b := by
  cases a using List.reverseRecOn with
  | nil => simp [put]
  | append_singleton a p =>
    have hp := (word_mem (p := p) h).mp (by simp)
    have hn : (a ++ [p] ++ b).Nodup := h.symm.nodup (List.nodup_range')
    have ha : p ∉ a := by
      intro he
      exact (List.nodup_append.mp (List.nodup_append.mp hn).1).2.2 p he p (by simp) rfl
    simp [put, hp.1.ne', hp.2, List.takeWhile_append_of_pos (avoid ha),
      List.dropWhile_append_of_pos (avoid ha)]

private theorem put_spec {n p : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n))
    (hp : p < n+1) :
    ∃ a b : List ℕ, w = a ++ b ∧ a.getLast?.getD 0 = p ∧
      put p (n+1) w = a ++ (n+1) :: b := by
  by_cases hz : p = 0
  · subst p
    exact ⟨[], w, rfl, rfl, by simp [put]⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem ((word_mem hw).mpr ⟨by omega, hp⟩)
  have hw' : (a ++ [p] ++ b).Perm (List.range' 1 n) := by simpa using hw
  refine ⟨a ++ [p], b, by simp, by simp, ?_⟩
  simpa using (put_at hw').2

private theorem read_back {c : List ℕ} (hc : Valid 1 c) :
    (decode 1 [] c).Perm (List.range' 1 c.length) ∧ encode c.length (decode 1 [] c) = c := by
  induction c using List.reverseRecOn with
  | nil => simp [decode, encode]
  | append_singleton c p ih =>
    obtain ⟨hv, hp⟩ := (valid_snoc _ _ _).mp hc
    obtain ⟨hw,he⟩ := ih hv
    obtain ⟨a,b,hab,hl,hp'⟩ := put_spec hw (p := p) (by omega)
    have hw' : (a ++ b).Perm (List.range' 1 c.length) := hab ▸ hw
    have ha : c.length+1 ∉ a := by
      intro hm
      have := (word_mem (p := c.length+1) hw').mp (by simp [hm])
      omega
    rw [decode_snoc, Nat.add_comm 1 c.length, hp', List.length_append, List.length_singleton]
    constructor
    · exact List.perm_middle.trans ((hw'.cons _).trans (word_next _).symm)
    · rw [encode, List.erase_append_right _ ha, List.erase_cons_head,
        List.takeWhile_append_of_pos (avoid ha)]
      simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, hl]
      rw [← hab, he]

private theorem write_back {n : ℕ} {w : List ℕ} (hw : w.Perm (List.range' 1 n)) :
    ((encode n w).length = n ∧ Valid 1 (encode n w)) ∧ decode 1 [] (encode n w) = w := by
  induction n generalizing w with
  | zero =>
    have : w = [] := by simpa using hw
    subst w
    simp [encode, Valid, decode]
  | succ n ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem ((word_mem (p := n+1) hw).mpr (by omega))
    have hw' : (a ++ b).Perm (List.range' 1 n) :=
      (List.perm_middle.symm.trans (hw.trans (word_next n))).cons_inv
    have ha : n+1 ∉ a := by
      intro hm
      have := (word_mem (p := n+1) hw').mp (by simp [hm])
      omega
    obtain ⟨⟨hl, hv⟩, hd⟩ := ih hw'
    obtain ⟨hp,hput⟩ := put_at hw'
    rw [encode, List.erase_append_right _ ha, List.erase_cons_head,
      List.takeWhile_append_of_pos (avoid ha)]
    simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.append_nil, List.length_append, List.length_singleton, valid_snoc, decode_snoc,
      hl, hv, hd, Nat.add_comm 1 n, hput, hp, and_self]

private def coordinates (n : ℕ) : Code n ≃ Words n where
  toFun c := ⟨decode 1 [] c.val, by simpa only [c.property.1] using (read_back c.property.2).1⟩
  invFun w := ⟨encode n w.val, (write_back w.property).1⟩
  left_inv c := by
    apply Subtype.ext
    simpa only [c.property.1] using (read_back c.property.2).2
  right_inv w := Subtype.ext (write_back w.property).2

private theorem finite_codes (n : ℕ) : Finite (Code n) := by
  have hw : Set.Finite {w : List ℕ | w.Perm (List.range' 1 n)} := by
    simpa only [List.mem_permutations] using (List.range' 1 n).permutations.finite_toSet
  let _ : Finite (Words n) := hw.to_subtype
  exact Finite.of_injective _ (coordinates n).injective

/- σ 把左边的插入点标号送到右边的标号。只换动已经出现的正数。 -/
private structure Good (x l : ℕ) (σ : Equiv.Perm ℕ) : Prop where
  lt : l < x
  start : l = 0 → x = 1
  zero : σ 0 = 0
  fixed : ∀ i, x ≤ i → σ i = i

private theorem initial : Good 1 0 (Equiv.refl ℕ) :=
  ⟨by decide, fun _ => rfl, rfl, fun _ _ => rfl⟩

variable {x l p : ℕ} {ps : List ℕ} {σ : Equiv.Perm ℕ}

private theorem below (g : Good x l σ) {i : ℕ} (hi : i < x) : σ i < x := by
  by_contra! hn
  have := σ.injective (g.fixed _ hn)
  omega

private theorem next_good (g : Good x l σ) (hp : p < x) (ps : List ℕ) :
    Good (x+1) (if p = l then x else l) (relabel x l σ p ps) := by
  have hl := g.lt
  have hs := g.start
  refine ⟨by split <;> omega, by split <;> intro h <;> omega, ?_, ?_⟩
  · unfold relabel
    split
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega : 0 ≠ l)
        (by omega : 0 ≠ x), g.zero]
    · exact g.zero
  · intro i hi
    unfold relabel
    split
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ l)
        (by omega : i ≠ x), g.fixed i (by omega)]
    · exact g.fixed i (by omega)

private theorem mapped (g : Good x l σ) (hc : Valid x ps) :
    (transport x l σ ps).length = ps.length ∧ Valid x (transport x l σ ps) := by
  induction ps generalizing x l σ with
  | nil => simp [transport, Valid]
  | cons p ps ih =>
    rw [Valid] at hc
    obtain ⟨he,hv⟩ := ih (next_good g hc.1 ps) hc.2
    simp only [transport, List.length_cons, Valid, he, hv, below g hc.1, and_self]

/-- 在下一次用到某个非末端位置之前，该位置的标号不会再改变。 -/
private theorem occurs (g : Good x l σ) (hc : Valid x ps) {i : ℕ}
    (hi : i < x) (hil : i ≠ l) :
    σ i ∈ transport x l σ ps ↔ i ∈ ps := by
  induction ps generalizing x l σ with
  | nil => simp [transport]
  | cons p ps ih =>
    rw [Valid] at hc
    have he : relabel x l σ p ps i = σ i := by
      unfold relabel
      split
      · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hil hi.ne]
      · rfl
    have ht := ih (next_good g hc.1 ps) hc.2 (by omega) (by split <;> omega)
    rw [he] at ht
    simp only [transport, List.mem_cons, Equiv.apply_eq_iff_eq, ht]

/-- 即使本次在末端插入，旧末端此后也不再特殊，所以可以检测 p 是否再用。 -/
private theorem again (g : Good x l σ) (hp : p < x) (hc : Valid (x+1) ps) :
    σ p ∈ transport (x+1) (if p = l then x else l) (relabel x l σ p ps) ps ↔ p ∈ ps := by
  have he : relabel x l σ p ps p = σ p := by
    unfold relabel
    split
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by tauto : p ≠ l) hp.ne]
    · rfl
  have ht := occurs (next_good g hp ps) hc (i := p) (by omega) (by split <;> omega)
  rwa [he] at ht

private theorem one_to_one (g : Good x l σ) (hc : Valid x ps) {ds : List ℕ}
    (hd : Valid x ds) (he : transport x l σ ps = transport x l σ ds) : ps = ds := by
  induction ps generalizing x l σ ds with
  | nil => cases ds <;> simp_all only [transport, reduceCtorEq]
  | cons p ps ih =>
    cases ds with
    | nil => simp [transport] at he
    | cons q qs =>
      rw [Valid] at hc hd
      simp only [transport, List.cons.injEq, Equiv.apply_eq_iff_eq] at he
      obtain ⟨rfl,he⟩ := he
      have hm := again g hc.1 hc.2
      rw [he, again g hd.1 hd.2] at hm
      have hr : relabel x l σ p ps = relabel x l σ p qs := by
        simp only [relabel, hm]
      rw [← hr] at he
      exact congrArg (List.cons p) (ih (next_good g hc.1 ps) hc.2 hd.2 he)

private def forward (n : ℕ) (c : Code n) : Code n :=
  ⟨transport 1 0 (Equiv.refl ℕ) c.val, ((mapped initial c.property.2).1.trans c.property.1),
    (mapped initial c.property.2).2⟩

private theorem bijective (n : ℕ) : Function.Bijective (forward n) := by
  let _ := finite_codes n
  have hi : Function.Injective (forward n) := by
    intro c d he
    exact Subtype.ext (one_to_one initial c.property.2 d.property.2 (congrArg Subtype.val he))
  exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- 由小到大列出普通峰值。last 是当前字的末项，空字时为 0。 -/
private def peaks : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | x, last, p :: ps =>
    let rest := peaks (x+1) (if p = last then x else last) ps
    if p ≠ 0 ∧ p ∉ ps ∧ x ∉ ps ∧ p ≠ last then x :: rest else rest

/-- 由小到大列出 runsort 后的峰值。h 记录每个已处理的值所属游程的
首项，m 是已处理的所有游程首项的最大值，初值为 0。 -/
private def sortedPeaks : ℕ → (ℕ → ℕ) → ℕ → List ℕ → List ℕ
  | _, _, _, [] => []
  | x, h, m, p :: ps =>
    let head := p = 0 ∨ p ∈ ps
    let h' := fun i => if i = x then (if head then x else h p) else h i
    let rest := sortedPeaks (x+1) h' (if head then x else m) ps
    if p ≠ 0 ∧ p ∉ ps ∧ x ∉ ps ∧ h p < m then x :: rest else rest

/- 右边首项最大的游程有一个特殊位置 s。只需对以后还会使用的
位置跟踪这个性质，因为已经被延长的游程可能留下不再使用的旧位置。 -/
private structure Track (x s m : ℕ) (h : ℕ → ℕ) (qs : List ℕ) : Prop where
  small : m < x
  bound : ∀ i, i < x → h i ≤ m
  latest : ∀ i, i < x → i ∈ qs → (h i = m ↔ i = s)

private theorem track_step {s m q : ℕ} {h : ℕ → ℕ} {qs : List ℕ}
    (t : Track x s m h (q :: qs)) (hq : q < x) (hs : s < x) :
    Track (x+1) (if (q = 0 ∨ q ∈ qs) ∨ q = s then x else s)
      (if q = 0 ∨ q ∈ qs then x else m)
      (fun i => if i = x then (if q = 0 ∨ q ∈ qs then x else h q) else h i) qs := by
  have hm := t.small
  have hqm := t.bound q hq
  have ht := t.latest q hq (by simp)
  by_cases hb : q = 0 ∨ q ∈ qs
  · simp only [hb, true_or, ↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      split
      · exact le_rfl
      · have := t.bound i (by omega)
        omega
    · intro i hi _
      split
      · simp_all
      · have := t.bound i (by omega)
        omega
  · simp only [hb, false_or, ↓reduceIte]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      split
      · exact hqm
      · exact t.bound i (by omega)
    · intro i hi hiq
      by_cases hix : i = x
      · subst i
        split_ifs <;> omega
      · have hit := t.latest i (by omega) (by simp [hiq])
        have hne : i ≠ q := by rintro rfl; exact hb (Or.inr hiq)
        split_ifs <;> omega

private theorem distinguished (g : Good x l σ) (hp : p < x) (hc : Valid (x+1) ps) :
    relabel x l σ p ps (if p = l then x else l) =
      if (σ p = 0 ∨ σ p ∈ transport (x+1) (if p = l then x else l)
        (relabel x l σ p ps) ps) ∨ σ p = σ l then x else σ l := by
  have hz : σ p = 0 ↔ p = 0 := by rw [← g.zero, Equiv.apply_eq_iff_eq, g.zero]
  simp only [again g hp hc, hz, Equiv.apply_eq_iff_eq]
  by_cases hpl : p = l
  · simp [relabel, hpl, g.fixed x le_rfl]
  · by_cases hb : p = 0 ∨ p ∈ ps
    · simp [relabel, hpl, hb, g.fixed x le_rfl]
    · simp [relabel, hpl, hb]

private theorem preserves (g : Good x l σ) (hc : Valid x ps) {m : ℕ} {h : ℕ → ℕ}
    (t : Track x (σ l) m h (transport x l σ ps)) :
    peaks x l ps = sortedPeaks x h m (transport x l σ ps) := by
  induction ps generalizing x l σ m h with
  | nil => rfl
  | cons p ps ih =>
    rw [Valid] at hc
    rw [transport] at t ⊢
    let qs := transport (x+1) (if p = l then x else l) (relabel x l σ p ps) ps
    have hp := below g hc.1
    have tn := track_step t hp (below g g.lt)
    rw [← distinguished g hc.1 hc.2] at tn
    have tailEq := ih (next_good g hc.1 ps) hc.2 tn
    have hm : σ p ∈ qs ↔ p ∈ ps := again g hc.1 hc.2
    have hz : σ p = 0 ↔ p = 0 := by rw [← g.zero, Equiv.apply_eq_iff_eq, g.zero]
    have hs : h (σ p) < m ↔ p ≠ l := by
      have hle := t.bound _ hp
      have he := t.latest _ hp (by simp)
      rw [Equiv.apply_eq_iff_eq] at he
      omega
    have peakEq :
        (p ≠ 0 ∧ p ∉ ps ∧ x ∉ ps ∧ p ≠ l) ↔
        (σ p ≠ 0 ∧ σ p ∉ qs ∧ x ∉ qs ∧ h (σ p) < m) := by
      by_cases hb : p = 0 ∨ p ∈ ps
      · simp only [ne_eq, hz, hm, hs]
        tauto
      by_cases hl : p = l
      · simp only [hs]; tauto
      have hg := next_good g hc.1 ps
      have hx : relabel x l σ p ps x = x := by simp [relabel, hb, g.fixed x le_rfl]
      have hu := occurs hg hc.2 (i := x) (by omega) (by simp [hl, g.lt.ne'])
      rw [hx] at hu
      change x ∈ qs ↔ x ∈ ps at hu
      simp only [ne_eq, hz, hm, hs, hu]
    rw [peaks, sortedPeaks]
    simp only [tailEq, peakEq]
    rfl


/-- 按首项排序拼接后，只有非单元素游程的末项 x 可能成为峰值。
它成为峰值当且仅当其首项 h 与 x 之间还有一个游程首项。 -/
private def runsortPV (w : List ℕ) : Set ℕ :=
  {x | x ∈ w ∧ (∃ a, Asc w a x) ∧ (¬ ∃ b, Asc w x b) ∧
    ∃ h k, InRun w h x ∧ RunStart w k ∧ h < k ∧ k < x}

/- 将插入坐标中的判据与普通字中相邻的上升边联系起来。 -/
private theorem end_mem (a : List ℕ) (u : ℕ) : a.getLast?.getD u ∈ u :: a := by
  cases h : a.getLast? with
  | none => simp
  | some k =>
    obtain ⟨v, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simp

private theorem edges {u i j : ℕ} {a b : List ℕ}
    (hn : (u :: (a ++ b)).Nodup) (hb : ∀ y ∈ b, y < x) (hij : i < j) :
    (i,j) ∈ (u :: (a ++ x :: b)).zip (a ++ x :: b) ↔
      ((i,j) ∈ (u :: (a ++ b)).zip (a ++ b) ∧ i ≠ a.getLast?.getD u) ∨
      (i = a.getLast?.getD u ∧ j = x) := by
  induction a generalizing u with
  | nil =>
    cases b with
    | nil => simp
    | cons y b =>
      have hy := hb y (by simp)
      have hu : (i,j) ∈ (y :: b).zip b → i ≠ u := by
        intro h he
        exact hn.notMem (he ▸ (List.of_mem_zip h).1)
      have hh : ¬ (i = x ∧ j = y) := by omega
      simp only [List.nil_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq,
        List.getLast?_nil, Option.getD_none, hh, false_or]
      grind
  | cons v a ih =>
    have huv : u ≠ a.getLast?.getD v := by
      intro he
      have hm := end_mem a v
      rw [← he] at hm
      exact hn.notMem (by simpa using (show u ∈ v :: a ++ b from List.mem_append_left b hm))
    have ht := ih (u := v) (List.nodup_cons.mp hn).2
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq,
      List.getLast?_cons, Option.getD_some, ht]
    grind

private structure Stage (x : ℕ) (w : List ℕ) : Prop where
  pos : 0 < x
  perm : w.Perm (List.range' 1 (x-1))

variable {w : List ℕ}

private theorem Stage.mem (hw : Stage x w) {i : ℕ} : i ∈ w ↔ 0 < i ∧ i < x := by
  rw [word_mem hw.perm]
  have := hw.pos
  omega

private theorem Stage.nodup (hw : Stage x w) : (0 :: w).Nodup := by
  rw [List.nodup_cons]
  exact ⟨by simp [hw.mem], hw.perm.symm.nodup (List.nodup_range')⟩

private theorem step (hw : Stage x w) (hp : p < x) :
    Stage (x+1) (put p x w) ∧
    (put p x w).getLast?.getD 0 = (if p = w.getLast?.getD 0 then x else w.getLast?.getD 0) ∧
    ∀ i j, Asc (put p x w) i j ↔ (Asc w i j ∧ i ≠ p) ∨ (i = p ∧ p ≠ 0 ∧ j = x) := by
  have hx := hw.pos
  obtain ⟨a,b,hab,hl,he⟩ := put_spec hw.perm (p := p) (by omega)
  rw [show x-1+1 = x by omega] at he
  rw [he]
  subst w
  have hn := hw.nodup
  have hb : ∀ y ∈ b, y < x := fun y hy => (hw.mem.mp (List.mem_append_right _ hy)).2
  refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
  · have hr := word_next (x-1)
    rw [show x-1+1 = x by omega] at hr
    exact List.perm_middle.trans ((hw.perm.cons _).trans hr.symm)
  · cases b with
    | nil => simp [hl]
    | cons y b =>
      have hne : p ≠ b.getLast?.getD y := by
        have hm := end_mem a 0
        rw [hl] at hm
        have hh : (0 :: a ++ y :: b).Nodup := hn
        exact (List.nodup_append.mp hh).2.2 p hm _ (end_mem b y)
      simp [List.getLast?_append, List.getLast?_cons, hne]
  · intro i j
    unfold Asc
    by_cases hij : i < j
    · rw [edges hn hb hij, hl]
      grind
    · grind

private theorem suffix_info (hw : Stage x w) (hc : Valid x ps) {i : ℕ} (hi : i < x) :
    (∀ j, j < x → (Asc (decode x w ps) i j ↔ Asc w i j ∧ i ∉ ps)) ∧
    (i ≠ 0 → ((∃ j, Asc (decode x w ps) i j) ↔ (∃ j, Asc w i j) ∨ i ∈ ps)) ∧
    ((decode x w ps).getLast?.getD 0 = i ↔ w.getLast?.getD 0 = i ∧ i ∉ ps) := by
  induction ps generalizing x w with
  | nil => simp [decode]
  | cons p ps ih =>
    rw [Valid] at hc
    obtain ⟨hn,hl,he⟩ := step hw hc.1
    obtain ⟨ha,ho,ht⟩ := ih hn hc.2 (by omega)
    rw [decode]
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      rw [ha j (by omega), he, List.mem_cons]
      grind
    · intro hne
      rw [ho hne, List.mem_cons]
      simp only [he]
      by_cases hip : i = p
      · subst p
        simp [hne]
      · simp [hip]
    · rw [ht, hl, List.mem_cons]
      split <;> grind


private theorem finish (hw : Stage x w) (hc : Valid x ps) :
    Stage (x + ps.length) (decode x w ps) := by
  induction ps generalizing x w with
  | nil => simpa [decode]
  | cons p ps ih =>
    rw [Valid] at hc
    rw [decode, List.length_cons, show x + (ps.length + 1) = x + 1 + ps.length by omega]
    exact ih (step hw hc.1).1 hc.2

private structure NewValue (v : List ℕ) (x p l : ℕ) (ps : List ℕ) : Prop where
  mem : x ∈ v
  left : ∀ i, Asc v i x ↔ i = p ∧ p ≠ 0 ∧ p ∉ ps
  right : (∃ j, Asc v x j) ↔ x ∈ ps
  last : v.getLast?.getD 0 = x ↔ p = l ∧ x ∉ ps

private theorem new_value (hw : Stage x w) (hp : p < x) (hc : Valid (x+1) ps) :
    NewValue (decode (x+1) (put p x w) ps) x p (w.getLast?.getD 0) ps := by
  obtain ⟨hn,hl,he⟩ := step hw hp
  have hx := hw.pos
  have hnx : x ∉ w := by simp [hw.mem]
  obtain ⟨_,ho,ht⟩ := suffix_info hn hc (i := x) (by omega)
  refine ⟨(finish hn hc).mem.mpr ⟨hx,by omega⟩, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < x
    · have ha : ¬ Asc w i x := fun h => hnx (List.of_mem_zip h.2.2).2
      rw [(suffix_info hn hc (i := i) (by omega)).1 x (by omega), he]
      grind
    · have ha : ¬ Asc (decode (x+1) (put p x w) ps) i x := fun h => hi h.2.1
      grind
  · have ha : ¬ ∃ j, Asc (put p x w) x j := by
      rintro ⟨j,h⟩
      have hj := (List.of_mem_zip h.2.2).2
      have := hn.mem.mp hj
      have := h.2.1
      omega
    simp only [ho hx.ne', ha, false_or]
  · rw [ht, hl]
    have hne : w.getLast?.getD 0 ≠ x := by
      have hm := end_mem w 0
      intro h
      rw [h] at hm
      simp [hnx, hx.ne'] at hm
    split <;> grind

/- 当前处理过的值在最终字中所属的游程，以及所有已见首项的最大值。 -/
private structure Summary (v : List ℕ) (x : ℕ) (h : ℕ → ℕ) (m : ℕ) : Prop where
  run : ∀ i, 0 < i → i < x → ∀ k, InRun v k i ↔ k = h i
  bound : ∀ k, RunStart v k → k < x → k ≤ m
  attained : m = 0 ∨ RunStart v m
  small : m < x

variable {v : List ℕ} {h : ℕ → ℕ} {m : ℕ}

private theorem locate (s : Summary v x h m) (hp : p < x) (a : NewValue v x p l ps) :
    ∀ k, InRun v k x ↔ k = (if p = 0 ∨ p ∈ ps then x else h p) := by
  intro k
  by_cases hb : p = 0 ∨ p ∈ ps
  · rw [if_pos hb]
    have hs : RunStart v x := by
      refine ⟨a.mem, ?_⟩
      rintro ⟨i, hi⟩
      have := (a.left i).mp hi
      tauto
    constructor
    · rintro ⟨_, ht⟩
      rcases ht.cases_tail with he | ⟨i, _, hi⟩
      · exact he.symm
      · exact (hs.2 ⟨i, hi⟩).elim
    · rintro rfl
      exact ⟨hs, .refl⟩
  · rw [if_neg hb]
    obtain ⟨hp0,hp'⟩ := not_or.mp hb
    have hpx := (a.left p).mpr ⟨rfl,hp0,hp'⟩
    rw [← s.run p (by omega) hp k]
    constructor
    · rintro ⟨hk,ht⟩
      rcases ht.cases_tail with he | ⟨i, hi, hi'⟩
      · subst k
        exact (hk.2 ⟨p, hpx⟩).elim
      · rw [((a.left i).mp hi').1] at hi
        exact ⟨hk,hi⟩
    · rintro ⟨hk,ht⟩
      exact ⟨hk, ht.tail hpx⟩

private theorem summary_step (s : Summary v x h m) (hp : p < x) (a : NewValue v x p l ps) :
    Summary v (x+1)
      (fun i => if i = x then (if p = 0 ∨ p ∈ ps then x else h p) else h i)
      (if p = 0 ∨ p ∈ ps then x else m) := by
  have hm := s.small
  have hh : RunStart v x ↔ p = 0 ∨ p ∈ ps := by
    simp only [RunStart, a.mem, a.left, exists_eq_left, true_and]
    tauto
  constructor
  · intro i hi hix k
    split
    · subst i
      exact locate s hp a k
    · exact s.run i hi (by omega) k
  · intro k hk hlt
    split
    · omega
    · have : k ≠ x := by rintro rfl; exact absurd (hh.mp hk) (by assumption)
      exact s.bound k hk (by omega)
  · split
    · exact Or.inr (hh.mpr (by assumption))
    · exact s.attained
  · split <;> omega

private theorem local_peaks (s : Summary v x h m) (hp : p < x) (a : NewValue v x p l ps) :
    (x ∈ PV v ↔ p ≠ 0 ∧ p ∉ ps ∧ x ∉ ps ∧ p ≠ l) ∧
    (x ∈ runsortPV v ↔ p ≠ 0 ∧ p ∉ ps ∧ x ∉ ps ∧ h p < m) := by
  have he : (∃ i, Asc v i x) ↔ p ≠ 0 ∧ p ∉ ps := by simp only [a.left, exists_eq_left]
  constructor
  · change x ∈ v ∧ _ ∧ _ ∧ _ ↔ _
    simp only [a.mem, he, a.right, ne_eq, a.last]
    tauto
  · simp only [runsortPV, Set.mem_ofPred_eq, a.mem, he, a.right, true_and]
    constructor
    · rintro ⟨⟨hp0,hp'⟩,hx,k,j,hk,hj,hkj,hjx⟩
      have hke := (locate s hp a k).mp hk
      rw [if_neg (not_or.mpr ⟨hp0,hp'⟩)] at hke
      exact ⟨hp0,hp',hx, hke ▸ hkj.trans_le (s.bound j hj hjx)⟩
    · rintro ⟨hp0,hp',hx,hm⟩
      have ht : RunStart v m := s.attained.resolve_left (by omega)
      exact ⟨⟨hp0,hp'⟩,hx,h p,m,(locate s hp a _).mpr
        (if_neg (not_or.mpr ⟨hp0,hp'⟩)).symm,ht,hm,s.small⟩

private theorem scan (hw : Stage x w) (hc : Valid x ps)
    (s : Summary (decode x w ps) x h m) (i : ℕ) :
    (i ∈ peaks x (w.getLast?.getD 0) ps ↔ x ≤ i ∧ i ∈ PV (decode x w ps)) ∧
    (i ∈ sortedPeaks x h m ps ↔ x ≤ i ∧ i ∈ runsortPV (decode x w ps)) := by
  induction ps generalizing x w h m with
  | nil =>
    have hi : i ∈ w → i < x := fun h => (hw.mem.mp h).2
    simp only [peaks, sortedPeaks, decode, List.not_mem_nil, PV, runsortPV, Set.mem_ofPred_eq]
    grind
  | cons p ps ih =>
    rw [Valid] at hc
    rw [decode] at s ⊢
    have hn := new_value hw hc.1 hc.2
    obtain ⟨ha,hb⟩ := local_peaks s hc.1 hn
    obtain ⟨hs,hl,_⟩ := step hw hc.1
    obtain ⟨hu,hv⟩ := ih hs hc.2 (summary_step s hc.1 hn)
    rw [hl] at hu
    constructor
    · rw [peaks]
      split <;> simp only [List.mem_cons, hu] <;> grind
    · rw [sortedPeaks]
      split <;> simp only [List.mem_cons, hv] <;> grind

private theorem statistics {n : ℕ} (c : Code n) (i : ℕ) :
    (i ∈ peaks 1 0 c.val ↔ i ∈ PV ((coordinates n) c).val) ∧
    (i ∈ sortedPeaks 1 (fun _ => 0) 0 c.val ↔ i ∈ runsortPV ((coordinates n) c).val) := by
  have hw : Stage 1 [] := ⟨by decide, by simp⟩
  have hs : Summary (decode 1 [] c.val) 1 (fun _ => 0) 0 :=
    ⟨fun j hj hj' => by omega, fun j _ hj => by omega, Or.inl rfl, by decide⟩
  have hi : i ∈ decode 1 [] c.val → 1 ≤ i := fun hh =>
    ((finish hw c.property.2).mem.mp hh).1
  obtain ⟨ha,hb⟩ := scan hw c.property.2 hs i
  exact ⟨ha.trans (and_iff_right_of_imp fun h => hi h.1),
    hb.trans (and_iff_right_of_imp fun h => hi h.1)⟩

private noncomputable def correspondence (n : ℕ) : Equiv.Perm (Words n) :=
  (coordinates n).symm.trans
    ((Equiv.ofBijective (forward n) (bijective n)).trans (coordinates n))

private theorem apply_code {n : ℕ} (c : Code n) :
    correspondence n (coordinates n c) = coordinates n (forward n c) := by
  simp [correspondence]



/- 在处理完所有坐标后，每个值都对应唯一的游程首项。 -/
private structure Info (w : List ℕ) : Prop where
  nd : (0 :: w).Nodup
  spec : ∀ i ∈ w, ∀ k, InRun w k i ↔ k = runHead w i

private theorem final_summary (hw : Stage x w) (hc : Valid x ps)
    (s : Summary (decode x w ps) x h m) : Info (decode x w ps) := by
  induction ps generalizing x w h m with
  | nil =>
    rw [decode] at s ⊢
    refine ⟨hw.nodup, ?_⟩
    intro i hi k
    have hr := s.run i (hw.mem.mp hi).1 (hw.mem.mp hi).2
    have he : {j | InRun w j i} = {h i} := Set.ext hr
    rw [runHead, he, csInf_singleton, hr]
  | cons p ps ih =>
    rw [Valid] at hc
    rw [decode] at s ⊢
    exact ih (step hw hc.1).1 hc.2 (summary_step s hc.1 (new_value hw hc.1 hc.2))

private theorem all_info {n : ℕ} (w : Words n) : Info w.val := by
  obtain ⟨c, rfl⟩ := (coordinates n).surjective w
  have hs : Summary (decode 1 [] c.val) 1 (fun _ => 0) 0 :=
    ⟨fun j hj hj' => by omega, fun j _ hj => by omega, Or.inl rfl, by decide⟩
  exact final_summary ⟨by decide, by simp⟩ c.property.2 hs

private theorem Info.loc (s : Info w) {i : ℕ} (hi : i ∈ w) :
    InRun w (runHead w i) i := (s.spec i hi _).mpr rfl

private theorem up {a c : ℕ} (h : Relation.ReflTransGen (Asc w) a c) : a ≤ c := by
  induction h with
  | refl => exact le_rfl
  | tail _ f ih => exact ih.trans f.2.1.le

private theorem Info.head_le (s : Info w) {i : ℕ} (hi : i ∈ w) : runHead w i ≤ i :=
  up (s.loc hi).2

private theorem Info.fixed (s : Info w) {i : ℕ} (hi : RunStart w i) : runHead w i = i :=
  ((s.spec i hi.1 i).mp ⟨hi, .refl⟩).symm

private theorem Info.incoming (s : Info w) {i : ℕ} (hi : i ∈ w) :
    (∃ a, Asc w a i) ↔ runHead w i < i := by
  have hl := s.head_le hi
  constructor
  · intro ha
    have hn : runHead w i ≠ i := by
      intro he
      have hh := (s.loc hi).1
      rw [he] at hh
      exact hh.2 ha
    omega
  · intro hlt
    by_contra hn
    exact hlt.ne (s.fixed ⟨hi,hn⟩)

private theorem unique_next {u i j k : ℕ} {a : List ℕ} (hn : (u :: a).Nodup)
    (hj : (i,j) ∈ (u :: a).zip a) (hk : (i,k) ∈ (u :: a).zip a) : j = k := by
  induction a generalizing u with
  | nil => simp at hj
  | cons v a ih =>
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hj hk
    rcases hj with ⟨rfl,rfl⟩ | hj <;> rcases hk with ⟨he,rfl⟩ | hk
    · rfl
    · exact (hn.notMem (List.of_mem_zip hk).1).elim
    · exact (hn.notMem (he ▸ (List.of_mem_zip hj).1)).elim
    · exact ih (List.nodup_cons.mp hn).2 hj hk

private theorem on_path (s : Info w) {k i j : ℕ}
    (hi : Relation.ReflTransGen (Asc w) k i) (hj : Relation.ReflTransGen (Asc w) k j)
    (hlt : i < j) : ∃ b, Asc w i b := by
  rcases hi.cases_head with he | ⟨b,hb,ht⟩
  · subst k
    rcases hj.cases_head with he | ⟨c,hc,_⟩
    · omega
    · exact ⟨c,hc⟩
  · have hkb := hb.2.1
    have hbi := up ht
    rcases hj.cases_head with he | ⟨c,hc,ht'⟩
    · omega
    · have he := unique_next s.nd hb.2.2 hc.2.2
      subst c
      exact on_path s ht ht' hlt
termination_by i-k
decreasing_by omega

private theorem Info.outgoing (s : Info w) {i : ℕ} (hi : i ∈ w) :
    (∃ a, Asc w i a) ↔ ∃ j ∈ w, runHead w i = runHead w j ∧ i < j := by
  constructor
  · rintro ⟨j,hj⟩
    have hm := (List.of_mem_zip hj.2.2).2
    obtain ⟨hs,ht⟩ := s.loc hi
    exact ⟨j,hm,(s.spec j hm _).mp ⟨hs,ht.tail hj⟩,hj.2.1⟩
  · rintro ⟨j,hj,he,hl⟩
    have ht := (s.loc hi).2
    rw [he] at ht
    exact on_path s ht (s.loc hj).2 hl

private theorem neighbor (u x y : ℕ) (a b : List ℕ) :
    (x,y) ∈ (u :: (a ++ x :: y :: b)).zip (a ++ x :: y :: b) := by
  induction a generalizing u with
  | nil => simp
  | cons v a ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons]
    exact Or.inr (ih v)

private theorem right_iff {a b : List ℕ} {y : ℕ} (hn : (0 :: v).Nodup)
    (he : v = a ++ x :: y :: b) :
    ((¬ ∃ j, Asc v x j) ∧ v.getLast?.getD 0 ≠ x) ↔ y < x := by
  subst v
  have hx : x ∈ a ++ x :: y :: b := by simp
  have h0 : x ≠ 0 := by rintro rfl; exact hn.notMem hx
  have hne : x ∉ y :: b :=
    (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1.notMem
  have hxy : x ≠ y := by rintro rfl; exact hne (by simp)
  have hp := neighbor 0 x y a b
  constructor
  · intro h
    by_contra! hle
    exact h.1 ⟨y,h0,by omega,hp⟩
  · intro hlt
    constructor
    · rintro ⟨j,hj⟩
      have := unique_next hn hp hj.2.2
      have := hj.2.1
      omega
    · simp [List.getLast?_append, List.getLast?_cons]
      intro h
      exact hne (h ▸ end_mem b y)

private def before (w : List ℕ) (i j : ℕ) : Prop :=
  runHead w i < runHead w j ∨ (runHead w i = runHead w j ∧ i < j)

private theorem sorted_data (s : Info w) :
    (0 :: runsort w).Nodup ∧ (runsort w).Perm w ∧ (runsort w).Pairwise (before w) := by
  have hp : (runsort w).Perm w := List.mergeSort_perm _ _
  have hn := (hp.symm.cons 0).nodup s.nd
  refine ⟨hn,hp,?_⟩
  have hs : (runsort w).Pairwise (fun i j => runHead w i < runHead w j ∨
      (runHead w i = runHead w j ∧ i ≤ j)) := by
    unfold runsort
    have ht := List.pairwise_mergeSort
      (le := fun i j : ℕ => decide (runHead w i < runHead w j ∨
        (runHead w i = runHead w j ∧ i ≤ j)))
      (by simp; intros; omega) (by simp; intros; omega) w
    simpa using ht
  have hne := List.nodup_iff_pairwise_ne.mp (List.nodup_cons.mp hn).2
  exact (hs.and hne).imp (by intro i j h; unfold before; omega)


private theorem from_left (s : Info w) (hp : v.Perm w) (hn : (0 :: v).Nodup)
    (hs : v.Pairwise (before w)) {a b : List ℕ} (he : v = a ++ x :: b)
    (hx : runHead w x < x) : ∃ i, Asc v i x := by
  subst v
  have hm : x ∈ w := hp.mem_iff.mp (by simp)
  have hh := (s.loc hm).1
  have hf := s.fixed hh
  have ha : runHead w x ∈ a := by
    have hu := hp.mem_iff.mpr hh.1
    simp only [List.mem_append, List.mem_cons] at hu
    rcases hu with ha | he | hb
    · exact ha
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 _ hb
      unfold before at this
      omega
  cases a using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton a i =>
    have hi : i ≠ 0 := by rintro rfl; exact hn.notMem (by simp)
    have hix := (List.pairwise_append.mp hs).2.2 i (by simp) x (by simp)
    have hhi : runHead w x ≤ runHead w i := by
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · have hlt := (List.pairwise_append.mp (List.pairwise_append.mp hs).1).2.2
          _ ha i (by simp)
        unfold before at hlt
        omega
      · rw [← ha, hf]
    unfold before at hix
    refine ⟨i,hi,by omega,?_⟩
    simpa using neighbor 0 i x a b

private theorem gap {a b : List ℕ} {y : ℕ}
    (hp : (a ++ x :: y :: b).Perm w) (hs : (a ++ x :: y :: b).Pairwise (before w)) :
    before w x y ∧ ∀ z ∈ w, before w z x ∨ z = x ∨ z = y ∨ before w y z := by
  obtain ⟨_,ht,ha⟩ := List.pairwise_append.mp hs
  obtain ⟨hx,hy⟩ := List.pairwise_cons.mp ht
  refine ⟨hx _ (by simp), ?_⟩
  intro z hz
  have hu := hp.mem_iff.mpr hz
  simp only [List.mem_append, List.mem_cons] at hu
  rcases hu with hz | hz | hz | hz
  · exact Or.inl (ha _ hz _ (by simp))
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr (Or.inl hz))
  · exact Or.inr (Or.inr (Or.inr ((List.pairwise_cons.mp hy).1 z hz)))

private theorem descent_test (s : Info w) {y : ℕ} (hx : x ∈ w) (hy : y ∈ w)
    (hxy : before w x y)
    (hg : ∀ z ∈ w, before w z x ∨ z = x ∨ z = y ∨ before w y z) :
    y < x ↔ x ∈ runsortPV w := by
  unfold before at hxy hg
  have hly := s.head_le hy
  have hsy := (s.loc hy).1
  have hfy := s.fixed hsy
  constructor
  · intro hyx
    have hl : runHead w x < runHead w y := by omega
    refine ⟨hx, (s.incoming hx).mpr (by omega), ?_, runHead w x, runHead w y,
      s.loc hx, hsy, hl, by omega⟩
    rw [s.outgoing hx]
    rintro ⟨z,hz,he,hlt⟩
    have := hg z hz
    rcases this with h | rfl | rfl | h <;> omega
  · rintro ⟨_,_,hout,i,k,hi,hk,hik,hkx⟩
    have he := (s.spec _ hx _).mp hi
    have hf := s.fixed hk
    have hl : runHead w x < runHead w y := by
      by_contra! hle
      exact hout ((s.outgoing hx).mpr ⟨y,hy,by omega,by omega⟩)
    have heq : runHead w y = y := by
      rcases hg _ hsy.1 with h | h | h | h
      · omega
      · rw [h] at hfy
        omega
      · exact h
      · omega
    rcases hg k hk.1 with h | h | h | h
    · omega
    · subst k
      omega
    · omega
    · omega

private theorem sorted_correct (s : Info w) : PV (runsort w) = runsortPV w := by
  obtain ⟨hn,hp,hs⟩ := sorted_data s
  ext x
  by_cases hx : x ∈ w
  · obtain ⟨a,b,he⟩ := List.append_of_mem (hp.mem_iff.mpr hx)
    cases b with
    | nil =>
      constructor
      · intro h
        exact (h.2.2.2 (by simp [he])).elim
      · rintro ⟨_,_,_,i,k,hi,hk,hik,hkx⟩
        have heq := (s.spec _ hx _).mp hi
        have hf := s.fixed hk
        have hm := hp.mem_iff.mpr hk.1
        rw [he] at hm hs
        have ha : k ∈ a := by simpa [hkx.ne] using hm
        have hle := (List.pairwise_append.mp hs).2.2 _ ha x (by simp)
        unfold before at hle
        omega
    | cons y b =>
      have hy : y ∈ w := hp.mem_iff.mp (by simp [he])
      have g := gap (w := w) (x := x) (y := y) (a := a) (b := b)
        (he ▸ hp) (he ▸ hs)
      have hd := descent_test s hx hy g.1 g.2
      constructor
      · intro h
        exact hd.mp ((right_iff hn he).mp h.2.2)
      · intro h
        exact ⟨hp.mem_iff.mpr hx, from_left s hp hn hs he ((s.incoming hx).mp h.2.1),
          (right_iff hn he).mpr (hd.mpr h)⟩
  · exact iff_of_false (fun h => hx (hp.mem_iff.mp h.1)) (fun h => hx h.1)

end RunBijection

open RunBijection OMA.S_mo_391547_c2

theorem OMA.solution : type_of% @OMA.S_mo_391547_c2.main := by
  intro n
  refine ⟨coordinates n, fun _ => rfl, correspondence n, ?_, ?_⟩
  · intro c
    rw [apply_code, Equiv.symm_apply_apply]
    rfl
  · intro w
    obtain ⟨c,rfl⟩ := (coordinates n).surjective w
    rw [apply_code, sorted_correct (all_info (coordinates n (forward n c)))]
    have ht : Track 1 ((Equiv.refl ℕ) 0) 0 (fun _ => 0)
        (transport 1 0 (Equiv.refl ℕ) c.val) :=
      ⟨by decide, fun _ _ => le_rfl, fun i hi _ => by simp; omega⟩
    have he : peaks 1 0 c.val = sortedPeaks 1 (fun _ => 0) 0 (forward n c).val :=
      preserves initial c.property.2 ht
    ext i
    rw [← (statistics c i).1, ← (statistics (forward n c) i).2, he]

