import OMAStatements.S_mo_496151_c2

open OMA.S_mo_496151_c2

namespace HF496151

/- Ackermann 编码。自然数 x 的二进制展开中所有为 1 的位的下标就是 x 的成员。 -/
abbrev elts := Finset.equivBitIndices
def pack (s : Finset ℕ) := elts.symm s

@[simp] lemma unpack (s : Finset ℕ) : elts (pack s) = s := elts.apply_symm_apply s

lemma smaller {y x : ℕ} (h : y ∈ elts x) : y < x := by
  change y ∈ x.bitIndices.toFinset at h
  exact y.lt_two_pow_self.trans_le (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))

def rk (x : ℕ) : ℕ :=
  (elts x).attach.sup fun y => rk y.val + 1
termination_by x
decreasing_by exact smaller y.property

lemma rank_le (x k : ℕ) : rk x ≤ k ↔ ∀ y ∈ elts x, rk y < k := by
  conv => lhs; lhs; rw [rk]
  rw [Finset.sup_le_iff]
  exact ⟨fun h y hy => h ⟨y,hy⟩ (Finset.mem_attach _ _), fun h y _ => h _ y.property⟩

lemma rank_lt {y x : ℕ} (h : y ∈ elts x) : rk y < rk x :=
  (rank_le x _).mp le_rfl y h

def tag : ℕ → ℕ
  | 0 => pack ∅
  | i+1 => pack {tag i}

@[simp] lemma rank_tag (i : ℕ) : rk (tag i) = i := by
  induction i with
  | zero => exact Nat.eq_zero_of_le_zero ((rank_le _ _).mpr (by rw [tag, unpack]; simp))
  | succ i ih =>
    apply le_antisymm
    · rw [rank_le, tag, unpack]
      simp [ih]
    · have h : tag i ∈ elts (tag (i+1)) := by rw [tag, unpack]; simp
      exact (Nat.succ_le_succ ih.ge).trans (Nat.succ_le_of_lt (rank_lt h))

abbrev W : World where
  D := ℕ
  mem y x := y ∈ elts x
  tau x := tag (rk x)
  lt x y := rk x < rk y
  level i := tag i.val

lemma layer (i : Fin 5) (x : ℕ) : W.atLevel i x ↔ rk x = i.val := by
  change tag (rk x) = tag i.val ↔ _
  exact ⟨fun h => by simpa using congrArg rk h, congrArg tag⟩

lemma rank_order (i j : ℕ) : W.le (tag i) (tag j) ↔ i ≤ j := by
  change (rk (tag i) < rk (tag j) ∨ tag i = tag j) ↔ _
  rw [rank_tag, rank_tag]
  exact ⟨fun h => h.elim Nat.le_of_lt (fun e => by simpa using (congrArg rk e).le),
    fun h => (lt_or_eq_of_le h).imp_right (congrArg tag)⟩

/- 每个有界秩的初段都是有限的，故其任意外部子集均能在模型内部表示。 -/
def stage : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 => (stage k).powerset.image pack

lemma in_stage (x k : ℕ) (h : rk x < k) : x ∈ stage k := by
  induction k generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rw [stage, Finset.mem_image]
    refine ⟨elts x, Finset.mem_powerset.mpr ?_, elts.symm_apply_apply x⟩
    exact fun y hy => ih y ((rank_le x k).mp (Nat.le_of_lt_succ h) y hy)

lemma collect (P : ℕ → Prop) (k : ℕ) (h : ∀ x, P x → rk x < k) :
    ∃ z, W.represents z P := by
  classical
  refine ⟨pack ((stage k).filter P), fun x => ?_⟩
  change x ∈ elts (pack _) ↔ P x
  rw [unpack, Finset.mem_filter]
  exact ⟨And.right, fun hx => ⟨in_stage x k (h x hx), hx⟩⟩

lemma zero_only (x : ℕ) (h : W.atLevel 0 x) : x = tag 0 := by
  have hx : rk x = 0 := (layer 0 x).mp h
  apply elts.injective
  rw [tag, unpack]
  exact Finset.eq_empty_of_forall_notMem fun y hy => (Nat.not_lt_zero _) (hx ▸ rank_lt hy)

lemma one_only (x : ℕ) (h : W.atLevel 1 x) : x = tag 1 := by
  have hx : rk x = 1 := (layer 1 x).mp h
  have hz : ∀ y ∈ elts x, y = tag 0 := by
    intro y hy
    apply zero_only
    apply (layer 0 y).mpr
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show rk y < 1 from hx ▸ rank_lt hy))
  have hn : (elts x).Nonempty := by
    by_contra hn
    have hle := (rank_le x 0).mpr fun y hy => (hn ⟨y,hy⟩).elim
    omega
  obtain ⟨z, hz'⟩ := hn
  apply elts.injective
  rw [show tag 1 = pack {tag 0} from rfl, unpack]
  ext y
  rw [Finset.mem_singleton]
  exact ⟨hz y, fun e => (e.trans (hz z hz').symm).symm ▸ hz'⟩

lemma bij : ∃ f, W.bij10 f := by
  let p := pack {tag 1, tag 0}
  let f := pack {p}
  have hp : W.pair p (tag 1) (tag 0) := by
    intro z
    change z ∈ elts (pack _) ↔ _
    rw [unpack, Finset.mem_insert, Finset.mem_singleton]
  have hf : ∀ q, W.mem q f ↔ q = p := by
    intro q
    change q ∈ elts (pack _) ↔ _
    rw [unpack, Finset.mem_singleton]
  have h1 : W.atLevel 1 (tag 1) := (layer 1 _).mpr (rank_tag 1)
  have h0 : W.atLevel 0 (tag 0) := (layer 0 _).mpr (rank_tag 0)
  have he : W.edge f (tag 1) (tag 0) := ⟨h1,h0,p,(hf p).mpr rfl,hp⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro q hq
    rw [(hf q).mp hq]
    exact ⟨_,_,h1,h0,hp⟩
  · intro x hx
    rw [one_only x hx]
    exact ⟨_,he,fun y hy => zero_only y hy.2.1⟩
  · intro y hy
    rw [zero_only y hy]
    exact ⟨_,he,fun x hx => one_only x hx.1⟩

lemma images : W.imaging := by
  intro f _ x _
  refine ⟨?_, ?_, ?_⟩
  · apply collect _ 1
    rintro b ⟨a, _, hab⟩
    exact Nat.lt_succ_of_le ((layer 0 b).mp hab.2.1).le
  · apply collect _ 2
    rintro a ⟨b, _, hab⟩
    exact Nat.lt_succ_of_le ((layer 1 a).mp hab.1).le
  · apply collect _ 2
    rintro w ⟨y, _, hw⟩
    apply Nat.lt_succ_of_le
    apply (rank_le w 1).mpr
    intro b hb
    obtain ⟨a, _, hab⟩ := (hw b).mp hb
    exact Nat.lt_succ_of_le ((layer 0 b).mp hab.2.1).le

lemma minimum : W.minimumScheme := by
  classical
  intro k p v P h
  have ex : ∃ n : ℕ, ∃ x, P x ∧ rk x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hr⟩ := Nat.find_spec ex
  refine ⟨x,hx,fun y hy => (rank_order _ _).mpr ?_⟩
  rw [hr]
  exact Nat.find_min' ex ⟨y,hy,rfl⟩

lemma next_tag (n : ℕ) : W.nextType (tag n) (tag (n+1)) := by
  constructor
  · change rk (tag n) < rk (tag (n+1))
    rw [rank_tag, rank_tag]
    exact Nat.lt_succ_self _
  · intro z hz
    change rk (tag n) < rk (tag (rk z)) at hz
    rw [rank_tag, rank_tag] at hz
    exact (rank_order _ _).mpr hz

lemma tower : W.hierarchy := by
  refine ⟨tag, fun _ => rfl, fun n => congrArg tag (rank_tag n), next_tag,
    fun x => ⟨rk x,rfl⟩, ?_⟩
  intro n
  apply collect _ (n+1)
  intro y hy
  have e : tag (rk y) = tag n := hy
  have h : rk y = n := by simpa using congrArg rk e
  exact Nat.lt_succ_of_le h.le

lemma model : W.Satisfies where
  ext x y _ h := elts.injective (Finset.ext h)
  idem x := congrArg tag (rank_tag (rk x))
  irrefl x := Nat.lt_irrefl _
  trans _ _ _ := Nat.lt_trans
  minimum := minimum
  rank x := by
    refine ⟨congrArg tag (rank_tag (rk x)), ?_, ?_⟩
    · intro y hy
      change rk (tag (rk y)) < rk (tag (rk x))
      rw [rank_tag, rank_tag]
      exact rank_lt hy
    · intro z hz
      apply (rank_order _ _).mpr
      apply (rank_le _ _).mpr
      intro y hy
      have h : rk (tag (rk y)) < rk (tag (rk z)) := hz y hy
      rwa [rank_tag, rank_tag] at h
  named i := congrArg tag (rank_tag i.val)
  bottom x := (rank_order 0 (rk x)).mpr (Nat.zero_le _)
  steps i := next_tag i.val
  pred := by
    intro k p v a B P _ _ h
    apply collect P (rk a)
    intro y hy
    have lt : rk (tag (rk y)) < rk a := h.2.1 y hy
    rwa [rank_tag] at lt
  unions := by
    intro x _
    apply collect _ (rk x)
    rintro a ⟨b, hb, ha⟩
    exact (rank_lt ha).trans (rank_lt hb)
  bijection := bij
  images := images

end HF496151

namespace Levels496151

variable {M : World} (h : M.Satisfies)
include h

lemma asymm_type {a b : M.D} (ha : M.tau a = a) (hb : M.tau b = b)
    (hab : M.lt a b) : ¬ M.le b a := by
  rintro (hba | rfl)
  · apply h.irrefl a
    apply h.trans a b a
    · rwa [ha, hb]
    · rwa [ha, hb]
  · exact h.irrefl _ (by rwa [ha])

lemma antisymm_type {a b : M.D} (ha : M.tau a = a) (hb : M.tau b = b)
    (hab : M.le a b) (hba : M.le b a) : a = b :=
  hab.elim (fun e => (asymm_type h ha hb e hba).elim) id

lemma step : M.nextType (M.level 0) (M.level 1) := h.steps 0

lemma below_one {y : M.D} (hy : M.lt (M.tau y) (M.level 1)) : M.atLevel 0 y := by
  rcases h.bottom y with hlt | he
  · exact (asymm_type h (h.idem y) (h.named 1) hy ((step h).2 y hlt)).elim
  · exact he.symm

lemma level_one (x : M.D) : M.atLevel 1 x ↔
    (∃ y, M.mem y x) ∧ (∀ y, M.mem y x → M.atLevel 0 y) := by
  obtain ⟨_,hu,hl⟩ := h.rank x
  constructor
  · intro hx
    unfold World.atLevel at hx
    rw [hx] at hu hl
    refine ⟨?_,fun y hy => below_one h (hu y hy)⟩
    by_contra hn
    have le := hl (M.level 0) (fun y hy => (hn ⟨y,hy⟩).elim)
    rw [h.named] at le
    exact asymm_type h (h.named 0) (h.named 1) (step h).1 le
  · rintro ⟨⟨y,hy⟩,hz⟩
    apply antisymm_type h (h.idem x) (h.named 1)
    · have le := hl (M.level 1) (fun z hzx => by
        rw [h.named, show M.tau z = M.level 0 from hz z hzx]
        exact (step h).1)
      rwa [h.named] at le
    · apply (step h).2
      rw [← show M.tau y = M.level 0 from hz y hy]
      exact hu y hy

/- 用概括模式的具体实例 y = a ∨ y = b。允许 a = b。 -/
lemma pair_exists {a b : M.D} (ha : M.atLevel 0 a) (hb : M.atLevel 0 b) :
    ∃ p, M.atLevel 1 p ∧ M.pair p a b := by
  let v : Fin 2 → M.D := ![a,b]
  let p : Form 3 := .disj (.eq (.var 0) (.var 1)) (.eq (.var 0) (.var 2))
  have aux : ∀ y, (y = a ∨ y = b) → M.lt (M.tau y) (M.level 1) := by
    rintro y (rfl | rfl)
    · rw [show M.tau y = M.level 0 from ha]
      exact (step h).1
    · rw [show M.tau y = M.level 0 from hb]
      exact (step h).1
  have hp : p.plain := ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  have hv : ∀ i, M.lt (M.tau (v i)) (M.level 1) := by
    intro i
    fin_cases i
    · exact aux a (.inl rfl)
    · exact aux b (.inr rfl)
  have lim : M.strictLimit (fun y => y = a ∨ y = b) (M.level 1) := by
    refine ⟨h.named 1,aux,fun z hz => (step h).2 z ?_⟩
    rw [← show M.tau a = M.level 0 from ha]
    exact hz a (.inl rfl)
  obtain ⟨q,hq⟩ := h.pred 2 p v (M.level 1) hp hv lim
  have pair : M.pair q a b := hq
  refine ⟨q, (level_one h q).mpr ⟨⟨a,(pair a).mpr (.inl rfl)⟩,?_⟩, pair⟩
  intro y hy
  exact below_one h (aux y ((pair y).mp hy))

/- 对非单元底层，单元素集经 f 给出非满的自单射，二元素集的像被遗漏。 -/
lemma infinite_base {a b : M.D} (ha : M.atLevel 0 a) (hb : M.atLevel 0 b)
    (hne : a ≠ b) : Set.Infinite {x | M.atLevel 0 x} := by
  obtain ⟨f,hf⟩ := h.bijection
  let A := {x : M.D // M.atLevel 0 x}
  have single : ∀ x : A, ∃ p, M.atLevel 1 p ∧ M.pair p x.val x.val :=
    fun x => pair_exists h x.property x.property
  choose s hs ps using single
  have out : ∀ x : A, ∃ y : A, M.edge f (s x) y.val := by
    intro x
    obtain ⟨y,hy,_⟩ := hf.2.1 _ (hs x)
    exact ⟨⟨y,hy.2.1⟩,hy⟩
  choose g hg using out
  have inj : Function.Injective g := by
    intro x y he
    have e := hg x
    rw [he] at e
    have eq := (hf.2.2 _ (g y).property).unique e (hg y)
    have hx := (ps x x.val).mpr (.inl rfl)
    rw [eq] at hx
    exact Subtype.ext (or_self_iff.mp ((ps y x.val).mp hx))
  intro fin
  let : Finite A := fin.to_subtype
  obtain ⟨p,hp,pair⟩ := pair_exists h ha hb
  obtain ⟨z,hz,_⟩ := hf.2.1 p hp
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj (⟨z,hz.2.1⟩ : A)
  have e := hg x
  rw [hx] at e
  have eq := (hf.2.2 z hz.2.1).unique hz e
  rw [eq] at pair
  have ax := or_self_iff.mp ((ps x a).mp ((pair a).mpr (.inl rfl)))
  have bx := or_self_iff.mp ((ps x b).mp ((pair b).mpr (.inr rfl)))
  exact hne (ax.trans bx.symm)

lemma diagonal_gap {a b : M.D} (ha : M.atLevel 0 a) (hb : M.atLevel 0 b)
    (hne : a ≠ b) (f : M.D) (hf : M.bij10 f) :
    (∃ y, M.diagonal f y) ∧ ¬ ∃ x, M.represents x (M.diagonal f) := by
  have nonempty : ∃ y, M.diagonal f y := by
    by_contra hn
    have inside : ∀ x y, M.edge f x y → M.mem y x := by
      intro x y he
      by_contra hmiss
      exact hn ⟨y,x,he,hmiss⟩
    obtain ⟨p,hp,pair⟩ := pair_exists h ha hb
    obtain ⟨y,hy,_⟩ := hf.2.1 p hp
    obtain ⟨s,hs,sing⟩ := pair_exists h hy.2.1 hy.2.1
    obtain ⟨z,hz,_⟩ := hf.2.1 s hs
    have zy : z = y := or_self_iff.mp ((sing z).mp (inside s z hz))
    subst z
    have eq := (hf.2.2 y hy.2.1).unique hy hz
    rw [eq] at pair
    have ay := or_self_iff.mp ((sing a).mp ((pair a).mpr (.inl rfl)))
    have by' := or_self_iff.mp ((sing b).mp ((pair b).mpr (.inr rfl)))
    exact hne (ay.trans by'.symm)
  refine ⟨nonempty, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := nonempty
  have one : M.atLevel 1 x := by
    refine (level_one h x).mpr ⟨⟨y,(hx y).mpr hy⟩,?_⟩
    intro t ht
    obtain ⟨w,hw,_⟩ := (hx t).mp ht
    exact hw.2.1
  obtain ⟨z,hz,_⟩ := hf.2.1 x one
  have miss : ¬ M.mem z x := by
    intro hit
    obtain ⟨w,hw,hm⟩ := (hx z).mp hit
    exact hm ((hf.2.2 z hz.2.1).unique hz hw ▸ hit)
  exact miss ((hx z).mpr ⟨x,hz,miss⟩)

end Levels496151

theorem OMA.solution : type_of% @OMA.S_mo_496151_c2.main := by
  refine ⟨⟨HF496151.W, inferInstanceAs (Infinite ℕ), HF496151.model, HF496151.tower⟩, ?_⟩
  intro M h
  refine ⟨Levels496151.level_one h, ?_⟩
  rintro ⟨a,b,ha,hb,hne⟩
  exact ⟨Levels496151.infinite_base h ha hb hne, Levels496151.diagonal_gap h ha hb hne⟩
