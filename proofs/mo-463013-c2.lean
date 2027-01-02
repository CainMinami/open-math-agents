import OMAStatements.S_mo_463013_c2
import Mathlib

namespace P463013
open Cardinal Set OMA.S_mo_463013_c2

/-! ### upper bound -/

lemma level_lt {T : Type} [PartialOrder T] (h : IsTreeOfHeightOmega T) {x y : T} (hxy : x < y) :
    (Iio x).ncard < (Iio y).ncard := by
  refine ncard_lt_ncard ?_ (h.finite y)
  exact ⟨fun z hz => lt_trans hz hxy, fun hs => lt_irrefl x (hs hxy)⟩

/-- the elements of level `n` in a chain, as a partial function -/
noncomputable def trace {T : Type} [PartialOrder T] (b : Set T) (n : ℕ) : Option (level T n) := by
  classical
  exact if h : ∃ x : level T n, (x : T) ∈ b then some h.choose else none

lemma mem_iff {T : Type} [PartialOrder T] (h : IsTreeOfHeightOmega T) {b : Set T}
    (hb : IsChain (· ≤ ·) b) (x : T) :
    x ∈ b ↔ trace b (Iio x).ncard = some ⟨x, rfl⟩ := by
  unfold trace
  constructor
  · intro hx
    have he : ∃ y : level T (Iio x).ncard, (y : T) ∈ b := ⟨⟨x, rfl⟩, hx⟩
    rw [dif_pos he]
    congr 1
    apply Subtype.ext
    have h1 := he.choose_spec
    have h2 : (Iio (he.choose : T)).ncard = (Iio x).ncard := he.choose.2
    by_contra hne
    rcases hb.total h1 hx with h3 | h3
    · exact absurd h2 (level_lt h (lt_of_le_of_ne h3 hne)).ne
    · exact absurd h2 (level_lt h (lt_of_le_of_ne h3 (Ne.symm hne))).ne'
  · intro hx
    split_ifs at hx with he
    have h1 := he.choose_spec
    rw [Option.some.injEq] at hx
    rw [hx] at h1
    exact h1

lemma upper {T : Type} [PartialOrder T] (h : IsTreeOfHeightOmega T) {l : Cardinal.{0}} (hl : ℵ₀ ≤ l)
    (hlev : ∀ n, #(level T n) ≤ l) : #{b : Set T // IsMaxChain (· ≤ ·) b} ≤ l ^ ℵ₀ := by
  have hinj : Function.Injective
      (fun b : {b : Set T // IsMaxChain (· ≤ ·) b} => fun n => trace b.1 n) := by
    intro b c hbc
    apply Subtype.ext
    ext x
    rw [mem_iff h b.2.1, mem_iff h c.2.1]
    have := congrFun hbc (Iio x).ncard
    dsimp at this
    rw [this]
  refine (mk_le_of_injective hinj).trans ?_
  rw [mk_pi]
  calc prod (fun n : ℕ => #(Option (level T n))) ≤ prod (fun _ : ℕ => l) := by
        refine prod_le_prod _ _ fun n => ?_
        rw [mk_option]
        exact add_le_of_le hl (hlev n) (one_le_aleph0.trans hl)
    _ = l ^ ℵ₀ := by simp

/-! ### the tree of finite sequences -/

/-- Sequences of length `n`, padded by the base point `a`. -/
structure Seq (A : Type) (a : A) where
  len : ℕ
  val : ℕ → A
  pad : ∀ i, len ≤ i → val i = a

variable {A : Type} {a : A}

lemma Seq.ext' {x y : Seq A a} (h1 : x.len = y.len) (h2 : ∀ i, x.val i = y.val i) : x = y := by
  obtain ⟨n, f, hf⟩ := x
  obtain ⟨m, g, hg⟩ := y
  obtain rfl : n = m := h1
  obtain rfl : f = g := funext h2
  rfl

instance : PartialOrder (Seq A a) where
  le x y := x.len ≤ y.len ∧ ∀ i < x.len, x.val i = y.val i
  le_refl x := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans x y z h1 h2 := ⟨h1.1.trans h2.1, fun i hi =>
    (h1.2 i hi).trans (h2.2 i (hi.trans_le h1.1))⟩
  le_antisymm x y h1 h2 := by
    have hl := le_antisymm h1.1 h2.1
    refine Seq.ext' hl fun i => ?_
    rcases lt_or_ge i x.len with hi | hi
    · exact h1.2 i hi
    · rw [x.pad i hi, y.pad i (hl ▸ hi)]

lemma le_def (x y : Seq A a) : x ≤ y ↔ x.len ≤ y.len ∧ ∀ i < x.len, x.val i = y.val i := Iff.rfl

/-- restriction of an infinite sequence -/
noncomputable def cut (a : A) (g : ℕ → A) (n : ℕ) : Seq A a where
  len := n
  val i := if i < n then g i else a
  pad _ hi := if_neg (not_lt.2 hi)

lemma cut_val {g : ℕ → A} {n i : ℕ} (h : i < n) : (cut a g n).val i = g i := if_pos h

lemma cut_self (x : Seq A a) : cut a x.val x.len = x := by
  refine Seq.ext' rfl fun i => ?_
  rcases lt_or_ge i x.len with hi | hi
  · exact cut_val hi
  · rw [x.pad i hi]; exact if_neg (not_lt.2 hi)

lemma le_cut {x y : Seq A a} (h : x ≤ y) : x = cut a y.val x.len := by
  refine Seq.ext' rfl fun i => ?_
  rcases lt_or_ge i x.len with hi | hi
  · rw [cut_val hi]; exact h.2 i hi
  · rw [x.pad i hi]; exact (if_neg (not_lt.2 hi)).symm

lemma cut_le {g : ℕ → A} {m n : ℕ} (h : m ≤ n) : cut a g m ≤ cut a g n :=
  ⟨h, fun i hi => by
    have hi' : i < m := hi
    rw [cut_val hi', cut_val (hi'.trans_le h)]⟩

lemma Iio_eq (x : Seq A a) : Iio x = (cut a x.val) '' (Iio x.len) := by
  ext y
  constructor
  · intro hy
    have hy' : y < x := hy
    have h1 := le_cut hy'.le
    refine ⟨y.len, lt_of_le_of_ne hy'.le.1 fun he => hy'.ne ?_, h1.symm⟩
    rw [h1, he, cut_self]
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < x.len := hn
    refine lt_of_le_of_ne ?_ fun he => hn'.ne (congrArg Seq.len he)
    have := cut_le (a := a) (g := x.val) hn'.le
    rwa [cut_self] at this

lemma ncard_Iio (x : Seq A a) : (Iio x).ncard = x.len := by
  rw [Iio_eq, ncard_image_of_injective _ fun m n h => congrArg Seq.len h]
  simp [ncard_eq_toFinset_card']

lemma isTree (a : A) : IsTreeOfHeightOmega (Seq A a) where
  finite x := by rw [Iio_eq]; exact (finite_Iio _).image _
  chain x := by
    rw [Iio_eq]
    rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ -
    rcases le_total m n with h | h
    · exact Or.inl (cut_le h)
    · exact Or.inr (cut_le h)
  height n := ⟨cut a (fun _ => a) n, ncard_Iio _⟩

lemma level_card (hA : ℵ₀ ≤ #A) (n : ℕ) : #(level (Seq A a) n) ≤ #A := by
  have hinj : Function.Injective (fun x : level (Seq A a) n => fun i : Fin n => x.1.val i) := by
    intro x y hxy
    have hx : x.1.len = n := (ncard_Iio _).symm.trans x.2
    have hy : y.1.len = n := (ncard_Iio _).symm.trans y.2
    refine Subtype.ext (Seq.ext' (hx.trans hy.symm) fun i => ?_)
    rcases lt_or_ge i n with hi | hi
    · exact congrFun hxy ⟨i, hi⟩
    · rw [x.1.pad i (hx.le.trans hi), y.1.pad i (hy.le.trans hi)]
  refine (mk_le_of_injective hinj).trans ?_
  simpa using power_nat_le (n := n) hA

lemma branch (a : A) (g : ℕ → A) : IsMaxChain (· ≤ ·) (range (cut a g)) := by
  constructor
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ -
    rcases le_total m n with h | h
    · exact Or.inl (cut_le h)
    · exact Or.inr (cut_le h)
  · intro t ht hs
    refine Subset.antisymm hs fun x hx => ?_
    have h1 : cut a g (x.len + 1) ∈ t := hs ⟨_, rfl⟩
    have h2 : x ≤ cut a g (x.len + 1) := by
      rcases ht.total hx h1 with h | h
      · exact h
      · exact absurd h.1 (by show ¬ (x.len + 1 ≤ x.len); omega)
    refine ⟨x.len, ?_⟩
    refine Seq.ext' rfl fun i => ?_
    rcases lt_or_ge i x.len with hi | hi
    · rw [cut_val hi, h2.2 i hi, cut_val (by omega)]
    · rw [x.pad i hi]; exact if_neg (not_lt.2 hi)

lemma branch_inj (a : A) : Function.Injective (fun g : ℕ → A => range (cut a g)) := by
  intro g f h
  funext i
  have : cut a g (i + 1) ∈ range (cut a f) := by
    have h' : range (cut a g) = range (cut a f) := h
    rw [← h']; exact ⟨_, rfl⟩
  obtain ⟨n, hn⟩ := this
  have hn' : n = i + 1 := congrArg Seq.len hn
  subst hn'
  have := congrArg (fun x => Seq.val x i) hn
  rw [cut_val (by omega), cut_val (by omega)] at this
  exact this.symm

lemma iff_main {l : Cardinal.{0}} (hl : ℵ₀ ≤ l) : WideTreeExists l ↔ l < l ^ ℵ₀ := by
  constructor
  · rintro ⟨T, _, hT, hlev, hb⟩
    exact Order.succ_le_iff.1 (hb.trans (upper hT hl hlev))
  · intro h
    obtain ⟨A, rfl⟩ : ∃ A : Type, #A = l := ⟨l.out, mk_out l⟩
    have : Nonempty A := by
      rw [← mk_ne_zero_iff]; exact (aleph0_pos.trans_le hl).ne'
    obtain ⟨a⟩ := this
    refine ⟨Seq A a, inferInstance, isTree a, level_card hl, ?_⟩
    refine (Order.succ_le_of_lt h).trans ?_
    have h1 : #(ℕ → A) = #A ^ ℵ₀ := by simp
    rw [← h1]
    exact mk_le_of_injective (f := fun g => (⟨range (cut a g), branch a g⟩ :
      {b : Set (Seq A a) // IsMaxChain (· ≤ ·) b})) fun g f h => branch_inj a (congrArg Subtype.val h)

end P463013

open P463013 Cardinal OMA.S_mo_463013_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_463013_c2.main := by
  refine ⟨fun l hl => iff_main hl, ?_, ?_, ?_⟩
  · rw [iff_main le_rfl, aleph0_power_aleph0]; exact aleph0_lt_continuum
  · rw [iff_main (aleph0_le_aleph _)]
    have h := lt_power_cof_ord (aleph0_le_aleph Ordinal.omega0)
    have h2 : (aleph Ordinal.omega0).ord.cof = ℵ₀ := by
      rw [ord_aleph]
      simp
    rwa [h2] at h
  · rw [iff_main (aleph0_le_aleph _), two_power_aleph0,
      power_aleph0_of_le_continuum ((natCast_le_aleph0 (n := 2)).trans (aleph0_le_aleph 1))
        aleph_one_le_continuum]
