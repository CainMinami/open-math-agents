import OMAStatements.S_mo_57763_c2

namespace OMA.S_mo_57763_c2

variable {F : Set Baire}

private theorem reflE (p : Cond F) : Ext p p :=
  ⟨le_rfl, fun _ _ => rfl, le_rfl, fun _ hi hj => False.elim (not_lt_of_ge hi hj)⟩

private theorem transE {p q r : Cond F} (a : Ext r q) (b : Ext q p) : Ext r p := by
  refine ⟨b.1.trans a.1, fun i hi =>
    (a.2.1 i (hi.trans_le b.1)).trans (b.2.1 i hi), b.2.2.1.trans a.2.2.1, ?_⟩
  intro i hi hj
  by_cases h : i < q.stem.length
  · rw [a.2.1 i h]
    exact b.2.2.2 i hi h
  · exact lt_of_le_of_lt (b.2.2.1 i) (a.2.2.2 i (le_of_not_gt h) hj)

private theorem raiseBound {s : Stem} {f g : F} (h : f.val ≤ g.val) :
    Ext (F := F) ⟨s, g⟩ ⟨s, f⟩ :=
  ⟨le_rfl, fun _ _ => rfl, h, fun _ hi hj => False.elim (not_lt_of_ge hi hj)⟩

private theorem fill (p : Cond F) (L : ℕ) (h : p.stem.length ≤ L) :
    ∃ q : Cond F, Ext q p ∧ q.stem.length = L ∧
      ∀ i, p.stem.length ≤ i → i < L → digit q.stem i = p.bound.val i + 1 := by
  let a := fun i : Fin L =>
    if i.val < p.stem.length then digit p.stem i.val else p.bound.val i.val + 1
  let s := List.ofFn a
  have len : s.length = L := List.length_ofFn
  have val (i : ℕ) (hi : i < L) : digit s i = a ⟨i, hi⟩ := by
    simp [digit, s, hi]
  refine ⟨⟨s, p.bound⟩, ⟨h.trans len.ge, ?_, le_rfl, ?_⟩, len, ?_⟩
  · intro i hi
    exact (val i (hi.trans_le h)).trans (if_pos hi)
  · intro i hi hj
    change i < s.length at hj
    rw [len] at hj
    change p.bound.val i < digit s i
    rw [val i hj]
    simp [a, not_lt.mpr hi]
  · intro i hi hj
    exact (val i hj).trans (if_neg (not_lt.mpr hi))


private theorem finiteBound (f : Baire) (m : ℕ) :
    ∃ b : ℕ, ∀ i, i < m → f i ≤ b := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (f m), ?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact (hb i h).trans (le_max_left _ _)
    · exact le_max_right _ _

/- 有限段上把所有不超过 b 的可实现值同时吸收到一个下界。 -/
private theorem absorb (hd : DirectedFamily F) (a : F) (m b : ℕ) :
    ∃ u : F, a.val ≤ u.val ∧
      ∀ (f : F) (i : ℕ), i < m → f.val i ≤ b → f.val i ≤ u.val i := by
  have one (i k : ℕ) : ∃ v : F, ∀ f : F, f.val i ≤ k → f.val i ≤ v.val i := by
    induction k with
    | zero => exact ⟨a, fun f hf => hf.trans (Nat.zero_le _)⟩
    | succ k ih =>
      by_cases e : ∃ v : F, v.val i = k + 1
      · obtain ⟨v, hv⟩ := e
        exact ⟨v, fun f hf => hf.trans hv.ge⟩
      obtain ⟨v, hv⟩ := ih
      refine ⟨v, fun f hf => hv f ?_⟩
      exact Nat.le_of_lt_succ (lt_of_le_of_ne hf fun he => e ⟨f, he⟩)
  induction m with
  | zero => exact ⟨a, le_rfl, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    obtain ⟨v, hv⟩ := one m b
    obtain ⟨w, huw, hvw⟩ := hd u v
    refine ⟨w, hu.trans huw, ?_⟩
    intro f i hi hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact (hu' f i h hf).trans (huw i)
    · exact (hv f hf).trans (hvw _)


private theorem leastValue (d : RealName F) (s : Stem) (f : F) (n : ℕ) :
    ∃ k : ℕ, (∃ q, Ext q (⟨s, f⟩ : Cond F) ∧ d.decides n k q) ∧
      ∀ l q, Ext q (⟨s, f⟩ : Cond F) → d.decides n l q → k ≤ l := by
  classical
  have ex : ∃ k q, Ext q (⟨s, f⟩ : Cond F) ∧ d.decides n k q := by
    obtain ⟨q, k, he, hv⟩ := d.total n ⟨s, f⟩
    exact ⟨k, q, he, hv⟩
  exact ⟨Nat.find ex, Nat.find_spec ex,
    fun l q he hv => Nat.find_min' ex (m := l) ⟨q, he, hv⟩⟩

/- 若每个固定词干所得的像都不共尾，对可数多个反例作一次对角化。 -/
private theorem imageOfName (a : F) (hd : DirectedFamily F)
    (h : AddsDominating F) : HasDominatingImage F := by
  classical
  obtain ⟨d, dom⟩ := h
  choose μ hμ hmin using leastValue d
  have localBound (s : Stem) (f : F) (n : ℕ) :
      ∃ m : ℕ, ∀ g : F, (∀ i, i < m → g.val i ≤ f.val i) → μ s g n ≤ μ s f n := by
    obtain ⟨q, he, hv⟩ := hμ s f n
    refine ⟨q.stem.length, ?_⟩
    intro g hg
    obtain ⟨u, hq, hgu⟩ := hd q.bound g
    have hu : Ext (⟨q.stem, u⟩ : Cond F) q := raiseBound hq
    apply hmin s g n _ _ _ (d.persists n _ q _ hu hv)
    exact ⟨he.1, he.2.1, hgu, fun i hi hj =>
      lt_of_le_of_lt (hg i hj) (he.2.2.2 i hi hj)⟩
  suffices hit : ∃ s : Stem, ∀ g : Baire, ∃ (f : F) (N : ℕ),
      ∀ n, N ≤ n → g n ≤ μ s f n by
    obtain ⟨s, hs⟩ := hit
    exact ⟨μ s, localBound s, hs⟩
  by_contra! hn
  choose g hg using hn
  obtain ⟨e, surj⟩ := exists_surjective_nat Stem
  let b : Baire := fun n => (Finset.range (n + 1)).sup (fun i => g (e i) n)
  obtain ⟨q, N, _, hq⟩ := dom b ⟨[], a⟩
  obtain ⟨i, hi⟩ := surj q.stem
  obtain ⟨n, hn', hbad⟩ := hg q.stem q.bound (max N i)
  obtain ⟨r, hr, hv⟩ := hμ q.stem q.bound n
  have hle : g (e i) n ≤ b n :=
    Finset.le_sup (f := fun j => g (e j) n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_right N i).trans hn')))
  rw [hi] at hle
  exact (not_lt_of_ge (hle.trans (hq n _ r ((le_max_left N i).trans hn') hr hv))) hbad


/- 在第 n 步，忽略前 n 个位置中不超过 n 的输入值。检验只看词干的前 k 位。
这样既能容纳任意已固定的有限词干，也能由有限信息决定最早成功的 k。 -/
private def TestAt (Φ : F → Baire) (n k : ℕ) (p : Cond F) : Prop :=
  k ≤ p.stem.length ∧ ∀ f : F,
    (∀ i, i < k → f.val i < digit p.stem i ∨ (i < n ∧ f.val i ≤ n)) → Φ f n ≤ k

private theorem stableTest {Φ : F → Baire} {n k : ℕ} {p q : Cond F}
    (he : Ext q p) (hk : k ≤ p.stem.length) :
    TestAt Φ n k q ↔ TestAt Φ n k p := by
  constructor
  · intro h
    refine ⟨hk, fun f hf => h.2 f ?_⟩
    intro i hi
    rw [he.2.1 i (hi.trans_le hk)]
    exact hf i hi
  · intro h
    refine ⟨hk.trans he.1, fun f hf => h.2 f ?_⟩
    intro i hi
    rw [← he.2.1 i (hi.trans_le hk)]
    exact hf i hi

private theorem testDense (hd : DirectedFamily F) (Φ : F → Baire)
    (hl : ∀ (f : F) (n : ℕ), ∃ m : ℕ, ∀ g : F,
      (∀ i, i < m → g.val i ≤ f.val i) → Φ g n ≤ Φ f n)
    (n : ℕ) (p : Cond F) : ∃ q k, Ext q p ∧ TestAt Φ n k q := by
  obtain ⟨b, hb⟩ := finiteBound (digit p.stem) p.stem.length
  obtain ⟨u, hu, hu'⟩ := absorb hd p.bound p.stem.length b
  obtain ⟨v, hv, hv'⟩ := absorb hd u n n
  obtain ⟨m, hm⟩ := hl v n
  let k := max m (Φ v n)
  let r : Cond F := ⟨p.stem, v⟩
  have er : Ext r p := raiseBound (hu.trans hv)
  obtain ⟨q, eqr, len, new⟩ := fill r (max p.stem.length k) (le_max_left _ _)
  refine ⟨q, k, transE eqr er, (le_max_right _ _).trans len.ge, ?_⟩
  intro f hf
  apply le_trans (hm f ?_) (le_max_right _ _)
  intro i hi
  have hik : i < k := hi.trans_le (le_max_left _ _)
  rcases hf i hik with h | ⟨hin, hfn⟩
  · by_cases hp : i < p.stem.length
    · rw [(transE eqr er).2.1 i hp] at h
      exact (hu' f i hp (h.le.trans (hb i hp))).trans (hv i)
    · rw [new i (le_of_not_gt hp) (hik.trans_le (le_max_right _ _))] at h
      exact Nat.le_of_lt_succ h
  · exact hv' f i hin hfn

private theorem nameOfImage (hd : DirectedFamily F)
    (h : HasDominatingImage F) : AddsDominating F := by
  classical
  obtain ⟨Φ, hl, dom⟩ := h
  let d : RealName F := {
    decides := fun n k p => TestAt Φ n k p ∧ ∀ l, TestAt Φ n l p → k ≤ l
    persists := by
      intro n k p q he h
      refine ⟨(stableTest he h.1.1).mpr h.1, ?_⟩
      intro l ht
      by_cases hle : k ≤ l
      · exact hle
      · exact h.2 l ((stableTest he ((le_of_not_ge hle).trans h.1.1)).mp ht)
    unique := fun _ _ _ _ hk hl' => le_antisymm (hk.2 _ hl'.1) (hl'.2 _ hk.1)
    total := by
      intro n p
      obtain ⟨q, k, he, ht⟩ := testDense hd Φ hl n p
      have ex : ∃ l, TestAt Φ n l q := ⟨k, ht⟩
      exact ⟨q, Nat.find ex, he, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩ }
  refine ⟨d, ?_⟩
  intro g p
  obtain ⟨f, N, hf⟩ := dom g
  obtain ⟨u, hp, hu⟩ := hd p.bound f
  obtain ⟨b, hb⟩ := finiteBound f.val p.stem.length
  refine ⟨⟨p.stem, u⟩, max N (max b p.stem.length), raiseBound hp, ?_⟩
  intro n k r hn he hdec
  have ht : TestAt Φ n k r := hdec.1
  refine (hf n (by omega)).trans (ht.2 f ?_)
  intro i hi
  by_cases hlt : i < p.stem.length
  · exact Or.inr ⟨by omega, (hb i hlt).trans (by omega)⟩
  · exact Or.inl (lt_of_le_of_lt (hu i) (he.2.2.2 i (le_of_not_gt hlt) (hi.trans_le ht.1)))


/- 若 p 的每个加强都与 q 相容，则 p 的下界最终支配 q 的下界。
在第 i 位填入 p 允许的最小值来检验。 -/
private theorem tailBound (p q : Cond F)
    (h : ∀ r, Ext r p → ∃ t, Ext t r ∧ Ext t q) :
    ∃ m : ℕ, ∀ i, m ≤ i → q.bound.val i ≤ p.bound.val i := by
  refine ⟨max p.stem.length q.stem.length, ?_⟩
  intro i hi
  obtain ⟨hp, hq⟩ := max_le_iff.mp hi
  obtain ⟨r, hr, len, val⟩ := fill p (i + 1) (hp.trans (Nat.le_succ _))
  obtain ⟨t, htr, htq⟩ := h r hr
  have hri : i < r.stem.length := len.symm ▸ Nat.lt_succ_self i
  have hlt := htq.2.2.2 i hq (hri.trans_le htr.1)
  rw [htr.2.1 i hri, val i hp (Nat.lt_succ_self i)] at hlt
  exact Nat.le_of_lt_succ hlt

private theorem cofinalOfGeneric (hd : DirectedFamily F)
    (h : CohenAddsGeneric F) : CountablyCofinal F := by
  classical
  obtain ⟨G, mono, _, common, meets⟩ := h
  have reduction (c : Stem) : ∃ p : Cond F, ∀ q, Ext q p →
      ∃ d, CohenExt d c ∧ G d q := by
    let D : Set (Cond F) := {q | ¬ ∃ d, CohenExt d c ∧ G d q}
    by_contra! hb
    have dense : ∀ p, ∃ q ∈ D, Ext q p := by
      intro p
      obtain ⟨q, he, hq⟩ := hb p
      exact ⟨q, fun ⟨d, hd', hg⟩ => hq d hd' hg, he⟩
    obtain ⟨d, q, he, hg, hq⟩ := meets D dense c
    exact hq ⟨d, he, hg⟩
  choose red hred using reduction
  have eventual (f : F) : ∃ (c : Stem) (m : ℕ),
      ∀ i, m ≤ i → f.val i ≤ (red c).bound.val i := by
    let D : Set (Cond F) := {p | f.val ≤ p.bound.val}
    have dense : ∀ p, ∃ q ∈ D, Ext q p := by
      intro p
      obtain ⟨u, hu, hf⟩ := hd p.bound f
      exact ⟨⟨p.stem, u⟩, hf, raiseBound hu⟩
    obtain ⟨c, q, _, hg, hq⟩ := meets D dense []
    have compat : ∀ r, Ext r (red c) → ∃ t, Ext t r ∧ Ext t q := by
      intro r hr
      obtain ⟨d, he, hd'⟩ := hred c r hr
      obtain ⟨_, t, _, _, ht, ht'⟩ := common d r q hd' (mono c d q he hg)
      exact ⟨t, ht, ht'⟩
    obtain ⟨m, hm⟩ := tailBound (red c) q compat
    change f.val ≤ q.bound.val at hq
    exact ⟨c, m, fun i hi => (hq i).trans (hm i hi)⟩
  choose u hu hu' using fun (c : Stem) (m b : ℕ) => absorb hd (red c).bound m b
  obtain ⟨e, surj⟩ := exists_surjective_nat (Stem × ℕ × ℕ)
  refine ⟨fun j => u (e j).1 (e j).2.1 (e j).2.2, ?_⟩
  intro f
  obtain ⟨c, m, hm⟩ := eventual f
  obtain ⟨b, hb⟩ := finiteBound f.val m
  obtain ⟨j, hj⟩ := surj (c, m, b)
  refine ⟨j, ?_⟩
  simp only [hj]
  intro i
  by_cases hi : i < m
  · exact hu' c m b f i hi (hb i hi)
  · exact (hm i (le_of_not_gt hi)).trans (hu c m b i)

/- 给定可数稠密序列，每个新的 Cohen 数字指定一次加强请求。
当指定条件确为加强时采用它，否则保持原条件。 -/
private noncomputable def walk (p : Cond F) (a : ℕ → Cond F) : Stem → Cond F
  | [] => p
  | i :: c => by
    classical
    exact if Ext (a i) (walk p a c) then a i else walk p a c

private theorem walkExt (p : Cond F) (a : ℕ → Cond F) {d c : Stem}
    (he : CohenExt d c) : Ext (walk p a d) (walk p a c) := by
  classical
  obtain ⟨t, rfl⟩ := he
  induction t with
  | nil => exact reflE _
  | cons i t ih =>
    rw [List.cons_append, walk]
    split
    · exact transE (by assumption) ih
    · exact ih

private theorem genericOfCofinal (h : CountablyCofinal F) : CohenAddsGeneric F := by
  classical
  obtain ⟨u, hu⟩ := h
  obtain ⟨e, surj⟩ := exists_surjective_nat (Stem × ℕ)
  let a : ℕ → Cond F := fun i => ⟨(e i).1, u (e i).2⟩
  have dense (p : Cond F) : ∃ i, Ext (a i) p := by
    obtain ⟨j, hj⟩ := hu p.bound
    obtain ⟨i, hi⟩ := surj (p.stem, j)
    refine ⟨i, ?_⟩
    simp only [a, hi]
    exact raiseBound hj
  let w := walk (a 0) a
  refine ⟨fun c p => Ext (w c) p, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ he hp => transE (walkExt _ _ he) hp
  · exact fun _ _ _ hp he => transE hp he
  · intro c p q hp hq
    exact ⟨c, w c, ⟨[], rfl⟩, reflE _, hp, hq⟩
  · intro D hD c
    obtain ⟨q, hq, he⟩ := hD (w c)
    obtain ⟨i, hi⟩ := dense q
    have hit : w (i :: c) = a i := by
      change walk (a 0) a (i :: c) = a i
      rw [walk, if_pos (transE hi he)]
    refine ⟨i :: c, q, ⟨[i], rfl⟩, ?_, hq⟩
    change Ext (w (i :: c)) q
    rw [hit]
    exact hi

end OMA.S_mo_57763_c2

open OMA.S_mo_57763_c2

theorem OMA.solution : type_of% @OMA.S_mo_57763_c2.main := by
  intro F hF hd _ _
  obtain ⟨f, hf⟩ := hF
  exact ⟨⟨imageOfName ⟨f, hf⟩ hd, nameOfImage hd⟩,
    ⟨cofinalOfGeneric hd, genericOfCofinal⟩⟩

