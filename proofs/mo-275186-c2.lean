import OMAStatements.S_mo_275186_c2

open OMA.S_mo_275186_c2 Edge

variable {w h : ℕ}

abbrev Rows (w : ℕ) := ℕ → Mask w × Mask w

def prev (a : Mask w) (f : Rows w) : ℕ → Mask w
  | 0 => a
  | n+1 => (f n).2

def good (h : ℕ) (a : Mask w) (f : Rows w) : Prop :=
  ∀ n, rowOK (prev a f n) (f n).1 (f n).2 ∧
    (∀ i ∈ (f n).1, n < h) ∧ (∀ i ∈ prev a f n, n < h)

abbrev Config (h : ℕ) (a : Mask w) := {f : Rows w // good h a f}

def tail (f : Rows w) : Rows w := fun n => f (n+1)

theorem step (a : Mask w) (f : Rows w) :
    good (h+1) a f ↔ rowOK a (f 0).1 (f 0).2 ∧ good h (f 0).2 (tail f) := by
  have eq (n : ℕ) : prev (f 0).2 (tail f) n = (f n).2 := by cases n <;> rfl
  constructor
  · intro hf
    refine ⟨(hf 0).1, fun n => ?_⟩
    rw [eq]
    exact ⟨(hf (n+1)).1, fun i hi => Nat.lt_of_succ_lt_succ ((hf (n+1)).2.1 i hi),
      fun i hi => Nat.lt_of_succ_lt_succ ((hf (n+1)).2.2 i hi)⟩
  · rintro ⟨hr, ht⟩ (_ | n)
    · exact ⟨hr, fun _ _ => Nat.zero_lt_succ _, fun _ _ => Nat.zero_lt_succ _⟩
    · have hn := ht n
      rw [eq] at hn
      exact ⟨hn.1, fun i hi => Nat.succ_lt_succ (hn.2.1 i hi),
        fun i hi => Nat.succ_lt_succ (hn.2.2 i hi)⟩

def consRow (x : Mask w × Mask w) (f : Rows w) : Rows w
  | 0 => x
  | n+1 => f n

def splitRows (a : Mask w) :
    Config (h+1) a ≃ Σ b : Mask w, ({s : Mask w // rowOK a s b} × Config h b) where
  toFun f := ⟨(f.val 0).2, ⟨(f.val 0).1, ((step a _).mp f.property).1⟩,
    ⟨tail f.val, ((step a _).mp f.property).2⟩⟩
  invFun
    | ⟨b,⟨s,hs⟩,⟨rest,hr⟩⟩ => ⟨consRow (s,b) rest, (step a _).mpr ⟨hs, hr⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext n
    cases n <;> rfl
  right_inv := by
    rintro ⟨b,⟨s,hs⟩,⟨rest,hr⟩⟩
    rfl

theorem emptyRows (a : Mask w) (f : Config 0 a) :
    a = ∅ ∧ f.val = fun _ => (∅, ∅) := by
  constructor
  · exact Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ ((f.property 0).2.2 i hi)
  · funext n
    exact Prod.ext
      (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ ((f.property n).2.1 i hi))
      (Finset.eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ ((f.property (n+1)).2.2 i hi))

instance (a : Mask w) : Finite (Config h a) := by
  induction h generalizing a with
  | zero =>
    have : Subsingleton (Config 0 a) := ⟨fun f g =>
      Subtype.ext ((emptyRows a f).2.trans (emptyRows a g).2.symm)⟩
    infer_instance
  | succ h ih => exact Finite.of_equiv _ (splitRows a).symm

theorem count (h : ℕ) (a : Mask w) :
    Nat.card (Config h a) = (transfer w ^ h) a ∅ := by
  classical
  induction h generalizing a with
  | zero =>
    by_cases ha : a = ∅
    · subst a
      have : Unique (Config 0 (∅ : Mask w)) := by
        refine ⟨⟨⟨fun _ => (∅, ∅), ?_⟩⟩, fun f => Subtype.ext (emptyRows _ f).2⟩
        intro n
        cases n <;> simp [prev, rowOK]
      simp
    · have : IsEmpty (Config 0 a) := ⟨fun f => ha (emptyRows _ f).1⟩
      simp [ha]
  | succ h ih =>
    rw [Nat.card_congr (splitRows a), Nat.card_sigma, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Nat.card_prod, ih]
    rfl

/- 逐项计算采用 mo-275186 的表和矩阵幂证明。 -/
def index (s : Mask 4) : ℕ := ∑ i ∈ s, 2 ^ i.val

instance (a s b : Mask 4) : Decidable (rowOK a s b) := by
  unfold rowOK
  infer_instance

def entry (a b : Mask 4) := (Finset.univ.filter fun s => rowOK a s b).card

theorem entry_eq (a b : Mask 4) : transfer 4 a b = entry a b := by
  unfold transfer entry
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_ofFinset _ (fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

def table (xs : List ℕ) (a : Mask 4) : ℕ := xs.getD (index a) 0

def v0 := table [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def v1 := table [5, 3, 2, 2, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1]

def v2 := table [71, 32, 27, 17, 27, 11, 13, 8, 32, 15, 11, 7, 17, 7, 8, 5]

def v3 := table [823, 407, 315, 218, 315, 141, 150, 103, 407, 209, 141, 98, 218, 98, 103, 71]

def v4 := table [10012, 4840, 3848, 2586, 3848, 1686, 1846, 1230, 4840, 2426, 1686, 1138, 2586, 1138, 1230, 823]

def v5 := table [120465, 58608, 46228, 31298, 46228, 20386, 22118, 14852, 58608, 29566, 20386, 13860, 31298, 13860, 14852, 10012]

def v6 := table [1453535, 705949, 558092, 377064, 558092, 245687, 267247, 179073, 705949, 355504, 245687, 166693, 377064, 166693, 179073, 120465]

theorem advance (h : ℕ) (v u : Mask 4 → ℕ)
    (hv : ∀ a, (transfer 4 ^ h) a ∅ = v a)
    (hu : ∀ a, ∑ b, entry a b * v b = u a) (a : Mask 4) :
    (transfer 4 ^ (h+1)) a ∅ = u a := by
  rw [pow_succ', Matrix.mul_apply]
  simpa only [entry_eq,hv] using hu a

set_option maxRecDepth 8192 in
theorem value : (transfer 4 ^ 6) ∅ ∅ = 1453535 := by
  have h0 (a : Mask 4) : (transfer 4 ^ 0) a ∅ = v0 a := by
    rw [pow_zero, Matrix.one_apply]
    exact (by decide : ∀ i : Mask 4, (if i = ∅ then 1 else 0) = v0 i) a
  have h1 := advance 0 v0 v1 h0 (by decide)
  have h2 := advance 1 v1 v2 h1 (by decide)
  have h3 := advance 2 v2 v3 h2 (by decide)
  have h4 := advance 3 v3 v4 h3 (by decide)
  have h5 := advance 4 v4 v5 h4 (by decide)
  have h6 := advance 5 v5 v6 h5 (by decide)
  exact (h6 ∅).trans (by decide)

def chosen (f : Rows w) : Edge w → Prop
  | .H n i => i ∈ (f n).1
  | .V n i => i ∈ (f n).2

theorem bounded {f : Rows w} (hf : good h ∅ f) :
    ∀ e, chosen f e → valid h e := by
  rintro (⟨n,i⟩ | ⟨n,i⟩) hi
  · obtain ⟨j, hj, _⟩ := ((hf n).1.2 i hi).2.2
    exact ⟨(hf n).2.1 i hi, hj ▸ j.isLt⟩
  · exact (hf (n+1)).2.2 i hi

theorem safeRows {f : Rows w} (hf : good h ∅ f) :
    ∀ e d, chosen f e → chosen f d → ¬ conflict e d := by
  rintro (⟨n,i⟩ | ⟨n,i⟩) (⟨m,j⟩ | ⟨m,j⟩) hi hj hc
  · obtain ⟨rfl, he⟩ := hc
    obtain ⟨k, hk, _, _, hn⟩ := ((hf n).1.2 i hi).2.2
    exact hn ((Fin.ext (he.trans hk.symm) : j = k) ▸ hj)
  · obtain ⟨rfl, he⟩ := hc
    obtain ⟨_, hn, k, hk, _, hb, _⟩ := (hf n).1.2 i hi
    rcases he with rfl | he
    · exact hn hj
    · exact hb ((Fin.ext (he.trans hk.symm) : j = k) ▸ hj)
  · obtain ⟨rfl, he⟩ := hc
    obtain ⟨hn, _, k, hk, ha, _, _⟩ := (hf (n+1)).1.2 j hj
    rcases he with rfl | he
    · exact hn hi
    · exact ha ((Fin.ext (he.trans hk.symm) : i = k) ▸ hi)
  · obtain ⟨rfl, rfl⟩ := hc
    exact Finset.disjoint_left.mp (hf (n+1)).1.1 hi hj

theorem rowsOfSafe (f : Rows w) (bound : ∀ e, chosen f e → valid h e)
    (safe : ∀ e d, chosen f e → chosen f d → ¬ conflict e d) :
    good h ∅ f := by
  intro n
  have up (i : Fin w) (hi : i ∈ prev ∅ f n) :
      ∃ m, n = m+1 ∧ chosen f (.V m i) := by
    cases n with
    | zero => simp [prev] at hi
    | succ m => exact ⟨m, rfl, hi⟩
  refine ⟨⟨Finset.disjoint_left.mpr ?_, ?_⟩, fun i hi => (bound (.H n i) hi).1, ?_⟩
  · intro i ha hb
    obtain ⟨m, hm, hv⟩ := up i ha
    exact safe (.V m i) (.V n i) hv hb ⟨hm, rfl⟩
  · intro i hi
    have noUp (j : Fin w) (he : i = j ∨ j.val = i.val + 1) : j ∉ prev ∅ f n := by
      intro ha
      obtain ⟨m, hm, hv⟩ := up j ha
      exact safe (.V m j) (.H n i) hv hi ⟨hm, he⟩
    have noDown (j : Fin w) (he : i = j ∨ j.val = i.val + 1) : j ∉ (f n).2 :=
      fun hb => safe (.H n i) (.V n j) hi hb ⟨rfl, he⟩
    let j : Fin w := ⟨i.val+1, (bound (.H n i) hi).2⟩
    exact ⟨noUp i (.inl rfl), noDown i (.inl rfl), j, rfl,
      noUp j (.inr rfl), noDown j (.inr rfl),
      fun hj => safe (.H n i) (.H n j) hi hj ⟨rfl, rfl⟩⟩
  · intro i ha
    obtain ⟨m, hm, hv⟩ := up i ha
    rw [hm]
    exact bound (.V m i) hv

abbrev Indep (w h : ℕ) :=
  {s : Set (Vertex w h) // (gridLine w h).IsIndepSet s}

def asSet (f : Config h (∅ : Mask w)) : Indep w h := by
  refine ⟨{x | chosen f.val x.val}, ?_⟩
  intro x hx y hy _ hadj
  exact hadj.elim (safeRows f.property _ _ hx hy) (safeRows f.property _ _ hy hx)

noncomputable def encode (s : Indep w h) : Rows w := by
  classical
  exact fun n =>
    (Finset.univ.filter fun i => ∃ hv : valid h (H n i), (⟨H n i, hv⟩ : Vertex w h) ∈ s.val,
     Finset.univ.filter fun i => ∃ hv : valid h (V n i), (⟨V n i, hv⟩ : Vertex w h) ∈ s.val)

theorem encoded (s : Indep w h) (e : Edge w) :
    chosen (encode s) e ↔ ∃ hv : valid h e, (⟨e,hv⟩ : Vertex w h) ∈ s.val := by
  cases e <;> simp [chosen, encode]

noncomputable def asRows (s : Indep w h) : Config h (∅ : Mask w) := by
  refine ⟨encode s, rowsOfSafe _ (fun e he => ((encoded s e).mp he).choose) ?_⟩
  intro e d he hd hc
  obtain ⟨ve, se⟩ := (encoded s e).mp he
  obtain ⟨vd, sd⟩ := (encoded s d).mp hd
  have ha : (gridLine w h).Adj ⟨e,ve⟩ ⟨d,vd⟩ := Or.inl hc
  exact s.property se sd ha.ne ha

noncomputable def correspondence (w h : ℕ) :
    Indep w h ≃ Config h (∅ : Mask w) where
  toFun := asRows
  invFun := asSet
  left_inv s := by
    apply Subtype.ext
    ext x
    change chosen (encode s) x.val ↔ x ∈ s.val
    rw [encoded]
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.property,hx⟩⟩
  right_inv f := by
    have eq (e : Edge w) : chosen (encode (asSet f)) e ↔ chosen f.val e := by
      rw [encoded]
      exact ⟨fun ⟨_, he⟩ => he, fun he => ⟨bounded f.property e he, he⟩⟩
    apply Subtype.ext
    funext n
    exact Prod.ext (Finset.ext fun i => eq (H n i)) (Finset.ext fun i => eq (V n i))

theorem OMA.solution : type_of% @OMA.S_mo_275186_c2.main := by
  have formula (w h : ℕ) : number w h = (transfer w ^ h) ∅ ∅ :=
    (Nat.card_congr (correspondence w h)).trans (count h ∅)
  exact ⟨formula, (formula 4 6).trans value⟩
