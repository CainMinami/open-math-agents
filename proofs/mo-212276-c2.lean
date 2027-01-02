import OMAStatements.S_mo_212276_c2
open Finset OMA.S_mo_212276_c2
namespace EvenBound
variable {n m k : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n

/- 若每个非空子图都有桥，就可以逐条删除桥，再利用割翻转顶点标记。
这样每种边标记都来自某种顶点标记，故边数至多为顶点数。 -/
lemma small {E : Finset (Edge n)} (h : ∀ D ⊆ E, ¬ Core D) :
    E.card ≤ n + n := by
  classical
  have aux : ∀ D ⊆ E, ∀ p : Edge n → Bool, ∃ f g : Fin n → Bool,
      ∀ e ∈ D, (f e.1 ^^ g e.2) = p e := by
    intro D
    induction D using Finset.strongInductionOn with
    | _ D ih =>
      intro sub p
      by_cases hd : D.Nonempty
      · have hn := h D sub
        unfold Core at hn
        simp only [hd, true_and] at hn
        push Not at hn
        obtain ⟨a,b,e,he,hab,hu⟩ := hn
        obtain ⟨f,g,hfg⟩ := ih _ (erase_ssubset he) ((erase_subset _ _).trans sub) p
        by_cases ht : (f e.1 ^^ g e.2) = p e
        · exact ⟨f,g,fun d hd' => if hde : d = e then hde.symm ▸ ht
            else hfg d (mem_erase.mpr ⟨hde,hd'⟩)⟩
        refine ⟨fun i => f i ^^ a i, fun j => g j ^^ b j, ?_⟩
        intro d hd'
        by_cases hde : d = e
        · subst d
          dsimp only; revert ht hab
          cases f e.1 <;> cases g e.2 <;> cases a e.1 <;> cases b e.2 <;> simp
        · dsimp only; rw [hu d hd' hde, ← hfg d (mem_erase.mpr ⟨hde,hd'⟩)]
          cases f d.1 <;> cases g d.2 <;> cases b d.2 <;> rfl
      · exact ⟨fun _ => false, fun _ => false, fun e he => (hd ⟨e,he⟩).elim⟩
  let F : ((Fin n → Bool) × (Fin n → Bool)) → (↥E → Bool) :=
    fun p e => p.1 e.val.1 ^^ p.2 e.val.2
  have hs : Function.Surjective F := by
    intro p
    obtain ⟨f,g,hfg⟩ := aux E Subset.rfl (fun e => if he : e ∈ E then p ⟨e,he⟩ else false)
    exact ⟨(f,g), funext fun e => by simpa [e.property] using hfg e.val e.property⟩
  have hh := Fintype.card_le_of_surjective F hs
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fin, ← pow_add] at hh
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp hh

lemma rect {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) :
    OMA.S_mo_212276_c2.Cycle ({(a,x),(a,y),(b,x),(b,y)} : Finset (Edge n)) := by
  constructor
  · refine ⟨by simp, ?_⟩
    intro f g
    simp only [forall_mem_insert, exists_mem_insert, mem_singleton, forall_eq, exists_eq_left]
    grind
  · intro D h hd
    have hr : ∀ e ∈ D, ∃ d ∈ D, d ≠ e ∧ d.1 = e.1 := by
      intro e he
      simpa using hd.2 (fun i => decide (i = e.1)) (fun _ => false) e he (by simp)
    have hc : ∀ e ∈ D, ∃ d ∈ D, d ≠ e ∧ d.2 = e.2 := by
      intro e he
      simpa using hd.2 (fun _ => false) (fun i => decide (i = e.2)) e he (by simp)
    have sub := h.1
    have hs : ∀ d ∈ D, (d.1 = a ∨ d.1 = b) ∧ (d.2 = x ∨ d.2 = y) := by
      intro d hd'
      have := sub hd'
      simp at this
      grind
    apply h.2
    obtain ⟨e,he⟩ := hd.1
    obtain ⟨d,hD,hd1,hd2⟩ := hr e he
    obtain ⟨i,hi,hi1,hi2⟩ := hc e he
    obtain ⟨j,hj,hj1,hj2⟩ := hc d hD
    simp only [insert_subset_iff, singleton_subset_iff]
    grind [Prod.ext_iff]

def Valid (c : Edge n → Fin m) :=
  ∀ E : Finset (Edge n), OMA.S_mo_212276_c2.Cycle E → E.card < 2 * (E.image c).card

lemma rectangle {c : Edge n → Fin m} (h : Valid c) {a b x y : Fin n}
    (hab : a ≠ b) (hxy : x ≠ y) (h₁ : c (a,x) = c (a,y) ∧ c (b,x) = c (b,y) ∨
      c (a,x) = c (b,x) ∧ c (a,y) = c (b,y)) : False := by
  have ht := h _ (rect hab hxy)
  simp [hab,hxy] at ht
  rcases h₁ with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb] at ht
    have hh := card_insert_le (c (a,y)) {c (b,y)}
    simp at ht hh
    omega
  · rw [ha,hb] at ht
    have hh := card_insert_le (c (b,x)) {c (b,y)}
    have he : ({c (b,x), c (b,y), c (b,x), c (b,y)} : Finset _) =
        {c (b,x), c (b,y)} := by ext; simp
    rw [he] at ht
    rw [card_singleton] at hh
    omega

def fiber (c : Edge n → Fin m) (f : Edge n → Fin n) (e : Edge n) :=
  univ.filter fun d => f d = f e ∧ c d = c e

def bad (c : Edge n → Fin m) (f : Edge n → Fin n) :=
  univ.filter fun e => 4 < (fiber c f e).card

/- 固定一侧为中心。同色的两条边由另一侧的有序端点对唯一确定，
否则会出现至多两色的四圈。每条待删边至少产生四个这样的有序对。 -/
lemma bad_bound {c : Edge n → Fin m} (h : Valid c) (f g : Edge n → Fin n)
    (hp : (f = Prod.fst ∧ g = Prod.snd) ∨ (f = Prod.snd ∧ g = Prod.fst)) :
    4 * (bad c f).card ≤ n*n := by
  let S := (bad c f).sigma fun e => (fiber c f e).erase e
  have hl : 4 * (bad c f).card ≤ S.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, card_sigma]
    apply sum_le_sum
    intro e he
    have hh := (mem_filter.mp he).2
    rw [card_erase_of_mem (by simp [fiber])]
    omega
  have hu : S.card ≤ (univ : Finset (Edge n)).card := by
    apply card_le_card_of_injOn (fun p => (g p.1, g p.2)) (by intro x _; simp)
    rintro ⟨⟨a,x⟩,⟨b,y⟩⟩ h₁ ⟨⟨i,u⟩,⟨j,v⟩⟩ h₂ he
    simp only [mem_coe, S, mem_sigma, mem_erase, fiber, mem_filter,
      mem_univ, true_and] at h₁ h₂
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [Prod.mk.injEq] at he
      have := @rectangle n m c h a i x y
      grind
    · simp only [Prod.mk.injEq] at he
      have := @rectangle n m c h a b x u
      grind
  simpa [Edge] using hl.trans hu

def kept (c : Edge n → Fin m) :=
  (univ : Finset (Edge n)) \ (bad c Prod.fst ∪ bad c Prod.snd)

lemma dense {c : Edge n → Fin m} (h : Valid c) : n*n ≤ 2 * (kept c).card := by
  have ha := bad_bound h Prod.fst Prod.snd (Or.inl ⟨rfl,rfl⟩)
  have hb := bad_bound h Prod.snd Prod.fst (Or.inr ⟨rfl,rfl⟩)
  have ht := card_sdiff_add_card_eq_card (subset_univ (bad c Prod.fst ∪ bad c Prod.snd))
  rw [card_univ, Fintype.card_prod, Fintype.card_fin] at ht
  have := card_union_le (bad c Prod.fst) (bad c Prod.snd)
  unfold kept
  omega

def chosen (c : Edge n → Fin m) (A : Finset (Fin m)) :=
  (kept c).filter fun e => c e ∈ A

lemma deg (c : Edge n → Fin m) (A : Finset (Fin m)) (f : Edge n → Fin n)
    (hf : f = Prod.fst ∨ f = Prod.snd) (x : Fin n) :
    ((chosen c A).filter fun e => f e = x).card ≤ 4 * A.card := by
  apply card_le_mul_card_image_of_maps_to (f := c) (by
    intro a ha; exact (mem_filter.mp (mem_filter.mp ha).1).2)
  intro b _
  by_contra! hb
  obtain ⟨e,he⟩ := card_pos.mp (lt_trans (by decide : 0 < 4) hb)
  obtain ⟨he₁,he₂⟩ := mem_filter.mp he
  obtain ⟨he₃,he₄⟩ := mem_filter.mp he₁
  have hh := (mem_sdiff.mp (mem_filter.mp he₃).1).2
  have hbad : e ∈ bad c f := by
    refine mem_filter.mpr ⟨mem_univ _, hb.trans_le (card_le_card ?_)⟩
    intro d hd
    simp only [fiber,mem_filter,mem_univ,true_and,he₂,he₄] at *
    exact ⟨hd.1.2,hd.2⟩
  rcases hf with rfl | rfl
  · exact hh (mem_union_left _ hbad)
  · exact hh (mem_union_right _ hbad)

/- 在估计邻域时允许两侧同下标的顶点合并。这只会扩大可达范围。 -/
def expand (G : Finset (Edge n)) (x : Fin n) :=
  insert x (((G.filter fun e => e.1 = x).image Prod.snd) ∪
    ((G.filter fun e => e.2 = x).image Prod.fst))

def ball (G : Finset (Edge n)) (x : Fin n) : ℕ → Finset (Fin n)
  | 0 => {x}
  | t+1 => (ball G x t).biUnion (expand G)

lemma step {G : Finset (Edge n)} {x z : Fin n} {t : ℕ}
    (h : z ∈ ball G x t) : z ∈ ball G x (t+1) :=
  mem_biUnion.mpr ⟨z,h,mem_insert_self ..⟩

lemma center (G : Finset (Edge n)) (x : Fin n) (t : ℕ) : x ∈ ball G x t := by
  induction t with
  | zero => simp [ball]
  | succ t ih => exact step ih

lemma volume (c : Edge n → Fin m) (A : Finset (Fin m)) (hk : A.card ≤ k)
    (x : Fin n) (t : ℕ) : (ball (chosen c A) x t).card ≤ (8*k+1)^t := by
  induction t with
  | zero => simp [ball]
  | succ t ih =>
    rw [ball, pow_succ]
    refine card_biUnion_le.trans ?_
    apply le_trans _ (Nat.mul_le_mul_right (8*k+1) ih)
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z _
    unfold expand
    refine (card_insert_le ..).trans (Nat.succ_le_succ ((card_union_le ..).trans ?_))
    have h₁ := (card_image_le (f := Prod.snd)).trans (deg c A Prod.fst (Or.inl rfl) z)
    have h₂ := (card_image_le (f := Prod.fst)).trans (deg c A Prod.snd (Or.inr rfl) z)
    omega

/- 若目标还在球外，则由无桥性，除指定边外还有一条边穿过球的边界。
扩大一层至少多覆盖一条边。 -/
lemma near {D G : Finset (Edge n)} (h : Core D) {e : Edge n} (he : e ∈ D)
    (hg : ∀ d ∈ D, d ≠ e → d ∈ G) (t : ℕ) (ht : D.card ≤ t) :
    e.2 ∈ ball G e.1 t := by
  let B := ball G e.1
  let F := fun i => D.filter fun d => d.1 ∈ B i ∧ d.2 ∈ B i
  have aux : ∀ i, e.2 ∉ B i → i ≤ (F i).card := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hy
      have hn : e.2 ∉ B i := fun h' => hy (step h')
      obtain ⟨d,hd,hne,hcross⟩ := h.2 (fun x => decide (x ∈ B i))
        (fun x => decide (x ∈ B i)) e he (by simp [hn, show e.1 ∈ B i from center ..])
      have hG := hg d hd hne
      apply Nat.succ_le_of_lt
      apply lt_of_le_of_lt (ih hn)
      apply card_lt_card
      constructor
      · intro a ha
        obtain ⟨ha,h₁,h₂⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha,step h₁,step h₂⟩
      · intro sub
        have hd' : d ∈ F (i+1) := by
          refine mem_filter.mpr ⟨hd,?_⟩
          by_cases hx : d.1 ∈ B i
          · exact ⟨step hx, mem_biUnion.mpr ⟨d.1,hx,mem_insert_of_mem
              (mem_union_left _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨hG,rfl⟩,rfl⟩))⟩⟩
          · have hz : d.2 ∈ B i := by simpa [hx] using hcross
            exact ⟨mem_biUnion.mpr ⟨d.2,hz,mem_insert_of_mem
              (mem_union_right _ (mem_image.mpr ⟨d,mem_filter.mpr ⟨hG,rfl⟩,rfl⟩))⟩,step hz⟩
        obtain ⟨_,h₁,h₂⟩ := mem_filter.mp (sub hd')
        simp [h₁,h₂] at hcross
  by_contra hh
  have hs : F t ⊂ D := ⟨filter_subset .., fun sub => hh (mem_filter.mp (sub he)).2.2⟩
  exact (card_lt_card hs).not_ge (ht.trans (aux t hh))

abbrev Sample (k m : ℕ) := Fin k → Fin m

def rest (s : Sample k m) (i : Fin k) := (univ.erase i).image s

def closeEdges (c : Edge n → Fin m) (A : Finset (Fin m)) (k : ℕ) :=
  (kept c).filter fun e => e.2 ∈ ball (chosen c A) e.1 (2*k)

/- 固定抽样位置 i，若仅靠其他位置的颜色就能在 2k 步内抵达另一端，则删去此边。 -/
def lost (c : Edge n → Fin m) (s : Sample k m) (i : Fin k) :=
  (closeEdges c (rest s i) k).filter fun e => c e = s i

def group (c : Edge n → Fin m) (a : Fin m) := (kept c).filter fun e => c e = a

def part (c : Edge n → Fin m) (s : Sample k m) (i : Fin k) :=
  group c (s i) \ lost c s i

lemma part_mem {c : Edge n → Fin m} {s : Sample k m} {i : Fin k} {e : Edge n}
    (h : e ∈ part c s i) : e ∈ kept c ∧ c e = s i ∧
      e.2 ∉ ball (chosen c (rest s i)) e.1 (2*k) := by
  simp only [part,group,lost,closeEdges,mem_sdiff,mem_filter] at h
  tauto

lemma part_disj (c : Edge n → Fin m) (s : Sample k m) :
    Set.PairwiseDisjoint ↑(univ : Finset (Fin k)) (part c s) := by
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro e he hj
  obtain ⟨he',_,hn⟩ := part_mem he
  have hm : e ∈ chosen c (rest s i) := mem_filter.mpr
    ⟨he',mem_image.mpr ⟨j,mem_erase.mpr ⟨Ne.symm hij,mem_univ _⟩,(part_mem hj).2.1.symm⟩⟩
  have hk : 0 < 2*k := by have := i.isLt; omega
  rw [← Nat.sub_add_cancel hk] at hn
  exact hn (mem_biUnion.mpr ⟨e.1,center ..,mem_insert_of_mem
    (mem_union_left _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨hm,rfl⟩,rfl⟩))⟩)

lemma unique_edge {c : Edge n → Fin m} {D : Finset (Edge n)}
    (h : D.card < 2 * (D.image c).card) :
    ∃ e ∈ D, ∀ d ∈ D, d ≠ e → c d ≠ c e := by
  by_contra! hn
  apply h.not_ge
  calc
    _ = ∑ _ ∈ D.image c, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ b ∈ D.image c, (D.filter fun d => c d = b).card := by
      apply sum_le_sum
      intro b hb
      obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      obtain ⟨d,hd,hne,hc⟩ := hn e he
      exact one_lt_card.mpr ⟨d,mem_filter.mpr ⟨hd,hc⟩,e,mem_filter.mpr ⟨he,rfl⟩,hne⟩
    _ = D.card := (card_eq_sum_card_fiberwise (f := c) (s := D) (t := D.image c) (fun e he => mem_image_of_mem c he)).symm

lemma minimal {E : Finset (Edge n)} (h : Core E) :
    ∃ D ⊆ E, OMA.S_mo_212276_c2.Cycle D := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases hm : ∀ D ⊂ E, ¬ Core D
    · exact ⟨E,Subset.rfl,h,hm⟩
    push Not at hm
    obtain ⟨D,hd,hD⟩ := hm
    obtain ⟨S,hs,hS⟩ := ih D hd hD
    exact ⟨S,hs.trans hd.1,hS⟩

/- 若剩余边含圈，则该圈长度小于 2k，且至少有一种颜色只出现一次。
这条唯一的边必已被删去，矛盾。 -/
lemma few {c : Edge n → Fin m} (h : Valid c) (s : Sample k m) :
    ∑ i, (part c s i).card ≤ n+n := by
  rw [← card_biUnion (part_disj c s)]
  apply small
  intro E sub hE
  obtain ⟨D,hD,cy⟩ := minimal hE
  have hd := hD.trans sub
  have ht := h D cy
  have hi : D.image c ⊆ univ.image s := by
    intro b hb
    obtain ⟨d,hd',rfl⟩ := mem_image.mp hb
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (hd hd')
    exact mem_image.mpr ⟨j,hj,(part_mem hj').2.1.symm⟩
  have hk : (D.image c).card ≤ k := by
    simpa using (card_le_card hi).trans card_image_le
  obtain ⟨e,he,hu⟩ := unique_edge ht
  obtain ⟨i,_,hi'⟩ := mem_biUnion.mp (hd he)
  obtain ⟨_,hce,hn⟩ := part_mem hi'
  apply hn
  refine near cy.1 he ?_ _ (by omega)
  intro d hd' hne
  obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (hd hd')
  obtain ⟨h₁,h₂,_⟩ := part_mem hj'
  have hji : j ≠ i := by
    rintro rfl
    exact hu d hd' hne (h₂.trans hce.symm)
  exact mem_filter.mpr ⟨h₁,mem_image.mpr ⟨j,mem_erase.mpr ⟨hji,hj⟩,h₂.symm⟩⟩

def bound (k : ℕ) := (8*k+1)^(2*k)

lemma close_bound (c : Edge n → Fin m) (s : Sample k m) (i : Fin k) :
    (closeEdges c (rest s i) k).card ≤ bound k * n := by
  have hk : (rest s i).card ≤ k := by
    simpa [rest] using (card_image_le (f := s) (s := univ.erase i)).trans
      (card_le_card (erase_subset _ _))
  suffices (closeEdges c (rest s i) k).card ≤ bound k * (univ : Finset (Fin n)).card by
    simpa using this
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ _ => mem_univ _)
  intro x _
  refine le_trans ?_ (volume c _ hk x (2*k))
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he',hx⟩ := mem_filter.mp he
    rw [← hx]
    exact (mem_filter.mp he').2
  · intro e he d hd hed
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hd).2.symm) hed

/- 将样本的第 i 项与额外的一种颜色交换。这个对合给出精确的平均计数。 -/
lemma resample (F : Sample k m → ℕ) (i : Fin k) :
    (∑ s : Sample k m, ∑ a : Fin m, F (Function.update s i a)) =
      ∑ s : Sample k m, m * F s := by
  let switch : Sample k m × Fin m → Sample k m × Fin m :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive switch := by
    intro p
    simp [switch]
  calc
    _ = ∑ p : Sample k m × Fin m, F (switch p).1 := by rw [Fintype.sum_prod_type]
    _ = ∑ p : Sample k m × Fin m, F p.1 :=
      sum_nbij' switch switch (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun p _ => inv p) (fun p _ => inv p) (fun _ _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp

lemma rest_update (s : Sample k m) (i : Fin k) (a : Fin m) :
    rest (Function.update s i a) i = rest s i := by
  apply image_congr
  intro j hj
  exact Function.update_of_ne (mem_erase.mp hj).1 _ _

/- 固定其余位置，对第 i 项遍历所有颜色。被删掉的边只来自固定的邻域，
因此总损失至多为 n 乘以单个球的大小上界。 -/
lemma average (c : Edge n → Fin m) (i : Fin k) :
    (∑ _ : Sample k m, (kept c).card) ≤
      ∑ s : Sample k m, (m * (part c s i).card + bound k * n) := by
  rw [sum_add_distrib, ← resample (fun s => (part c s i).card) i, ← sum_add_distrib]
  apply sum_le_sum
  intro s _
  apply le_trans _ (Nat.add_le_add_left (close_bound c s i) _)
  have split (E : Finset (Edge n)) :
      E.card = ∑ a, (E.filter fun d => c d = a).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [split (kept c), split (closeEdges c (rest s i) k), ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  simp only [part,group,lost,rest_update,Function.update_self]
  apply le_of_eq
  symm
  apply card_sdiff_add_card_eq_card
  intro d hd
  obtain ⟨hd',hc⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨(mem_filter.mp hd').1,hc⟩

lemma inequality {c : Edge n → Fin m} (h : Valid c) (hm : 0 < m) (k : ℕ) :
    k * (kept c).card ≤ m * (n+n) + k * (bound k * n) := by
  have ha := sum_le_sum (s := univ) (fun i _ => average c (k := k) i)
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (Sample k m)))
    (f := fun i s => m * (part c s i).card + bound k * n)] at ha
  have hb : (∑ _ : Sample k m, k * (kept c).card) ≤
      ∑ _ : Sample k m, (m * (n+n) + k * (bound k * n)) := by
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ha
    rw [sum_const,card_univ,smul_eq_mul]
    apply ha.trans
    apply sum_le_sum
    intro s _
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (few h s)) _
  simp only [sum_const,card_univ,smul_eq_mul] at hb
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact le_of_mul_le_mul_left hb Fintype.card_pos

lemma impossible {b N K T q : ℕ} (hk : K = 8*b+1) (hn : N = 2*K*T+1)
    (hd : N*N ≤ 2*q) (ht : K*q ≤ b*(N+N)*(N+N) + K*(T*N)) : False := by
  have he : K*(N*N) = 2*(b*(N+N)*(N+N) + K*(T*N)) + N := by
    rw [hn,hk]
    ring
  have := Nat.mul_le_mul_left K hd
  rw [he, show K*(2*q) = 2*(K*q) by ring] at this
  omega

end EvenBound

open EvenBound

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212276_c2.main) := by
  rintro ⟨b,hb,H⟩
  let k := 8*b+1
  let n := 2*k*bound k+1
  obtain ⟨c,_,hc⟩ := H (n+n)
  let L : Fin n ↪ Fin (n+n) := Fin.castAddEmb n
  let R : Fin n ↪ Fin (n+n) := Fin.natAddEmb n
  have hLR : ∀ x y, L x ≠ R y := by
    intro x y he
    have hv := congrArg Fin.val he
    change x.val = n + y.val at hv
    omega
  let col : Edge n → Fin (b*(n+n)) := fun e => c (L e.1) (R e.2)
  have hv : Valid col := hc n L R hLR
  have hm : 0 < b*(n+n) := Nat.mul_pos (by omega) (by unfold n; omega)
  exact impossible (b := b) (K := k) (T := bound k) rfl rfl (dense hv) (inequality hv hm k)
