import OMAReductions.R_brualdi_shen_directed_four_cycle_decomposition_R1

/-!
# Balanced cuts and integral transition flows

A local reduction of the remaining Brualdi–Shen matrix problem.

This file uses the matching formulation and transposition theorem of
@thesky1231 in the parent reduction. The short-height argument was
inspired by that reduction and by @yuka30240's eight-row computations.
Here we contract five columns, after removing complementary columns.
The two finite checks verify both coverage and every lift in the kernel.

The single-demand construction, auxiliary flows, unrestricted rows,
polygon traversal, odd-cut argument and the idea of taking switch
relations modulo a pivot cut draw on the desk notes of @yuka30240.
The chain proof here uses only one-sided induction, and the four-row
check keeps the balanced labels as individual tokens.

For fixed height we first prove eventual solvability via cyclic matchings,
a quotient by a subgroup of attainable flows, absorption across a common
cut, and two uses of Dickson's lemma. Separately we prove an explicit
sufficient bound n² ≥ m^13 by sparse quadratic rounding, alternating
paths of internal transitions and switches through two common anchors.
Binary refinement also gives the bound n² ≥ 4m^12 ⌊log₂ m⌋.
Either estimate is used independently. In particular we recover the
wide case n ≥ 2m^7 of Li and Wang cited in the statement.

A second multiple-demand criterion uses reflection in each cycle. It
allows clusters of close cuts, even when the off-diagonal mixed profiles
are missing. The reflection and the simple cycles are both constructed
in the proof.
The supply bound also holds locally after deleting two layers of
cancelled transitions on any subset of the pure sites.

We bound the minimum positive degree by half the shorter side. Among
covers at this minimum we obtain an array with at most 4(nm+m²)
distinct transitions using a geometric series on the statistics. Each
transition can be assigned to a cell or directed pair, at most four
per statistic. The minimal table also has no shorter substitution
on a proper block lifting all flows. This includes a local replacement
from chains with enough possible break vertices.
The two hypotheses concern progress on such arrays and improving
the agreement of two rigid layers. Only the final theorem
depends on these hypotheses. Dimension ten can occur in a proper block,
so it is retained at that boundary without any sibling proof import.

We use the conventions of the parent reduction. The first argument of a table
indexes columns, and a column is a cut of the row labels. We distinguish
different occurrences of equal columns. All sums of transition flows below
are sums in the free integer module on ordered pairs, with skew symmetry.
-/

namespace CutFlow

open Finset
open scoped Pointwise

variable {R I : Type}

private def sgn (b : Bool) : ℤ := if b then 1 else -1

private def vec (a : R → Bool) (x : R) : ℤ := sgn (a x)

private def valid [Fintype R] (a : R → Bool) : Prop := ∑ x, vec a x = 0

private def across (a : R → Bool) (f : R → R) : Prop :=
  ∀ x, f (f x) = x ∧ a (f x) = !(a x)

private def net [DecidableEq R] (a : R → Bool) (f : R → R) (x y : R) : ℤ :=
  if f x = y then vec a x else 0

private def choices [DecidableEq R] (a : R → Bool) : Set (R → R → ℤ) :=
  {w | ∃ f, across a f ∧ net a f = w}

private def tab [Fintype I] (A : I → R → Bool) : Multiset (R → Bool) := univ.val.map A

private def charge (S : Multiset (R → Bool)) : R → ℤ := (S.map vec).sum

private def good [Fintype R] (S : Multiset (R → Bool)) : Prop := ∀ a ∈ S, valid a

private def flows [DecidableEq R] (S : Multiset (R → Bool)) : Set (R → R → ℤ) :=
  (S.map choices).sum

private def solves [Fintype I] [DecidableEq R] (A : I → R → Bool) : Prop :=
  ∃ f : I → R → R, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
    ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
           (univ.filter (fun i => A i y = true ∧ f i y = x)).card

private theorem sgn_neg (b : Bool) : sgn (!b) = -sgn b := by cases b <;> decide

private theorem valid_iff [Fintype R] (a : R → Bool) :
    valid a ↔ 2 * (univ.filter (fun x => a x = true)).card = Fintype.card R := by
  have h := card_filter_add_card_filter_not (s := univ) (fun x => a x = true)
  rw [card_univ] at h
  unfold valid vec sgn
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one]
  omega

@[simp] private theorem charge_add (S T : Multiset (R → Bool)) :
    charge (S + T) = charge S + charge T := by simp [charge]

@[simp] private theorem charge_cons (a : R → Bool) (S : Multiset (R → Bool)) :
    charge (a ::ₘ S) = vec a + charge S := by simp [charge]

@[simp] private theorem charge_nil : charge (0 : Multiset (R → Bool)) = 0 := by
  simp [charge]

@[simp] private theorem good_add [Fintype R] (S T : Multiset (R → Bool)) :
    good (S + T) ↔ good S ∧ good T := by
  simp only [good, Multiset.mem_add, or_imp, forall_and]

@[simp] private theorem good_cons [Fintype R] (a : R → Bool) (S : Multiset (R → Bool)) :
    good (a ::ₘ S) ↔ valid a ∧ good S := by simp [good]

@[simp] private theorem flows_add [DecidableEq R] (S T : Multiset (R → Bool)) :
    flows (S + T) = flows S + flows T := by simp [flows]

@[simp] private theorem flows_cons [DecidableEq R] (a : R → Bool) (S : Multiset (R → Bool)) :
    flows (a ::ₘ S) = choices a + flows S := by simp [flows]

@[simp] private theorem flows_nil [DecidableEq R] :
    flows (0 : Multiset (R → Bool)) = 0 := by simp [flows]

private theorem merge [DecidableEq R] {S T : Multiset (R → Bool)}
    (h : 0 ∈ flows S) (k : 0 ∈ flows T) : 0 ∈ flows (S + T) := by
  rw [flows_add]
  exact Set.mem_add.mpr ⟨_, h, _, k, zero_add _⟩

section Indexed

variable [Fintype I] (A : I → R → Bool)

@[simp] private theorem card_tab : (tab A).card = Fintype.card I := by simp [tab]

private theorem charge_tab : charge (tab A) = ∑ i, vec (A i) := by
  rw [sum_eq_multiset_sum]
  simp [charge, tab]

private theorem charge_iff : charge (tab A) = 0 ↔
    ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = Fintype.card I := by
  rw [charge_tab, funext_iff]
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact forall_congr' fun x => valid_iff (fun i => A i x)

private theorem good_iff [Fintype R] : good (tab A) ↔
    ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = Fintype.card R := by
  simp [good, tab, valid_iff]

variable [DecidableEq R]

private theorem mem_flows (w : R → R → ℤ) :
    w ∈ flows (tab A) ↔ ∃ f : I → R → R, (∀ i, across (A i) (f i)) ∧
      (∑ i, net (A i) (f i)) = w := by
  have eq : flows (tab A) = ∑ i, choices (A i) := by
    rw [sum_eq_multiset_sum]
    simp [flows, tab]
  rw [eq, Set.mem_fintype_sum]
  constructor
  · rintro ⟨g, hg, h⟩
    change ∀ i, ∃ f, across (A i) f ∧ net (A i) f = g i at hg
    choose f hf he using hg
    exact ⟨f, hf, by simp only [he, h]⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨_, fun i => ⟨f i, hf i, rfl⟩, h⟩

private theorem net_eq {a : R → Bool} {f : R → R} (h : across a f) (x y : R) :
    net a f x y = (if a x = true ∧ f x = y then 1 else 0) -
      (if a y = true ∧ f y = x then 1 else 0) := by
  have iff : f y = x ↔ f x = y := ⟨fun e => by rw [← e, (h y).1],
    fun e => by rw [← e, (h x).1]⟩
  simp only [iff]
  by_cases e : f x = y
  · subst y
    cases eq : a x <;> simp [net, vec, sgn, (h x).2, eq]
  · simp [net, e]

private theorem flows_iff : 0 ∈ flows (tab A) ↔ solves A := by
  rw [mem_flows]
  apply exists_congr
  intro f
  refine and_congr_right fun hf => ?_
  rw [funext_iff]
  apply forall_congr'
  intro x
  rw [funext_iff]
  apply forall_congr'
  intro y
  simp only [Finset.sum_apply, net_eq (hf _), Pi.zero_apply, sum_sub_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  omega

end Indexed

/-! ### The two splitting operations -/

private def atom (S : Multiset (R → Bool)) : Prop :=
  S ≠ 0 ∧ ∀ T < S, charge T = 0 → T = 0

/-- Split along *any* proper nonempty zero sum, with multiplicities. -/
private theorem primitive_reduction [Fintype R] [DecidableEq R]
    (hc : ∀ S : Multiset (R → Bool), good S → charge S = 0 → atom S → 0 ∈ flows S)
    (S : Multiset (R → Bool)) (hg : good S) (hz : charge S = 0) : 0 ∈ flows S := by
  induction S using Multiset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = 0
    · simp [he]
    by_cases ht : atom S
    · exact hc _ hg hz ht
    obtain ⟨T, hT, hq, hne⟩ := not_forall.mp (show ¬ ∀ T < S, charge T = 0 → T = 0 from
      fun h => ht ⟨he, h⟩) |>.imp fun _ h => by simpa only [not_forall, exists_prop] using h
    obtain ⟨U, rfl⟩ := Multiset.le_iff_exists_add.mp hT.le
    rw [charge_add, hq, zero_add] at hz
    rw [good_add] at hg
    have hU : U < T + U := by
      have hpos := Multiset.card_pos.mpr hne
      exact lt_of_le_of_ne (le_add_self) fun h => by
        have := congrArg Multiset.card h
        rw [Multiset.card_add] at this
        omega
    exact merge (ih T hT hg.1 hq) (ih U hU hg.2 hz)

private theorem contract [DecidableEq R] {S T : Multiset (R → Bool)} {a : R → Bool}
    (h : choices a ⊆ flows S) (k : 0 ∈ flows (a ::ₘ T)) : 0 ∈ flows (S + T) := by
  rw [flows_cons] at k
  obtain ⟨u, hu, v, hv, he⟩ := Set.mem_add.mp k
  rw [flows_add]
  exact Set.mem_add.mpr ⟨u, h hu, v, hv, he⟩

private theorem as_table (S : Multiset (R → Bool)) :
    ∃ A : Fin S.card → R → Bool, tab A = S := by
  suffices ∀ L : List (R → Bool), ∃ A : Fin (Multiset.card (L : Multiset (R → Bool))) →
      R → Bool, tab A = ↑L by
    have h := this S.toList
    rw [Multiset.coe_toList] at h
    exact h
  intro L
  change ∃ A : Fin L.length → R → Bool, tab A = ↑L
  refine ⟨L.get, ?_⟩
  have h : (univ : Finset (Fin L.length)).val = ↑(List.finRange L.length) := by
    let U : Finset (Fin L.length) := ⟨↑(List.finRange L.length), by simpa using List.nodup_finRange L.length⟩
    have he : univ = U := by ext; simp [U]
    exact congrArg Finset.val he
  rw [tab, h, Multiset.map_coe, List.map_get_finRange]

private theorem exists_across [Fintype R] {a : R → Bool} (ha : valid a) :
    ∃ f, across a f := by
  let p := fun x => a x = true
  have e : Fintype.card {x // p x} = Fintype.card {x // ¬p x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ] at h
    have h' : 2 * (univ.filter p).card = Fintype.card R := (valid_iff _).mp ha
    change (univ.filter p).card = (univ.filter (fun x => ¬p x)).card
    omega
  let b := Fintype.equivOfCardEq e
  let f := fun x => if h : p x then (b ⟨x, h⟩).val else (b.symm ⟨x, h⟩).val
  refine ⟨f, fun x => ?_⟩
  by_cases h : p x
  · have k := (b ⟨x, h⟩).property
    have hh : a x = true := h
    have hk : a (b ⟨x,h⟩).val ≠ true := k
    simp [f, h, k, hh, hk]
  · have k := (b.symm ⟨x, h⟩).property
    have hh : a x ≠ true := h
    have hk : a (b.symm ⟨x,h⟩).val = true := k
    simp [f, h, k, hh, hk]

private theorem opposite [Fintype R] [DecidableEq R] {a b : R → Bool}
    (ha : valid a) (h : vec a + vec b = 0) :
    0 ∈ choices a + choices b := by
  obtain ⟨f, hf⟩ := exists_across ha
  have hb (x : R) : b x = !a x := by
    have hh : sgn (a x) + sgn (b x) = 0 := congrFun h x
    revert hh
    cases a x <;> cases b x <;> decide
  have hg : across b f := fun x => ⟨(hf x).1, by rw [hb, hb, (hf x).2]⟩
  refine Set.mem_add.mpr ⟨_, ⟨_,hf,rfl⟩, _, ⟨_,hg,rfl⟩, ?_⟩
  funext x y
  change net a f x y + net b f x y = 0
  by_cases hxy : f x = y
  · simp only [net, hxy, if_true]
    exact congrFun h x
  · simp [net, hxy]

/-! ### A short contraction at small heights -/

private theorem negative_term {S : Multiset (R → Bool)} (w : (R → ℤ) →+ ℤ)
    (h : w (charge S) < 0) : ∃ b ∈ S, w (vec b) < 0 := by
  by_contra! k
  apply h.not_ge
  rw [charge, map_multiset_sum]
  refine Multiset.sum_nonneg ?_
  intro z hz
  obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hv
  exact k _ hb

section Pair

variable [Fintype R]

private def dot (a : R → Bool) : (R → ℤ) →+ ℤ where
  toFun v := ∑ x, vec a x * v x
  map_zero' := by simp
  map_add' u v := by simp only [Pi.add_apply, mul_add, sum_add_distrib]

private theorem dot_self (a : R → Bool) :
    dot a (vec a) = Fintype.card R := by
  have h (x : R) : vec a x * vec a x = 1 := by
    unfold vec
    cases a x <;> decide
  change (∑ x, vec a x * vec a x) = _
  simp [h]

private def common (a b : R → Bool) (q : Bool) :=
  univ.filter (fun x => a x = q ∧ b x = q)

private theorem common_card {a b : R → Bool} (ha : valid a) (hb : valid b)
    (q : Bool) : 4 * ((common a b q).card : ℤ) = Fintype.card R + dot a (vec b) := by
  have h (x : R) : 4 * (if a x = q ∧ b x = q then (1:ℤ) else 0) =
      1 + vec a x * vec b x + sgn q * vec a x + sgn q * vec b x := by
    unfold vec
    cases a x <;> cases b x <;> cases q <;> decide
  unfold valid at ha hb
  have e := sum_congr (s₁ := univ) rfl fun x _ => h x
  rw [← mul_sum, sum_boole, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ha, hb, sum_const, card_univ, nsmul_eq_mul, mul_one,
    mul_zero, add_zero, add_zero] at e
  exact e

private theorem neg_pair {a : R → Bool} {S : Multiset (R → Bool)}
    (hm : 0 < Fintype.card R) (hz : charge (a ::ₘ S) = 0) :
    ∃ b ∈ S, dot a (vec b) < 0 := by
  apply negative_term
  rw [charge_cons, add_eq_zero_iff_neg_eq] at hz
  rw [← hz, map_neg, dot_self]
  omega

private theorem no_agreement {a b : R → Bool} (h : ∀ q, (common a b q).card = 0) :
    vec a + vec b = 0 := by
  funext x
  have ne : a x ≠ b x := by
    intro e
    have hh := card_eq_zero.mp (h (b x))
    have hx : x ∈ common a b (b x) := mem_filter.mpr ⟨mem_univ _, e, rfl⟩
    simp [hh] at hx
  change sgn (a x) + sgn (b x) = 0
  revert ne
  cases a x <;> cases b x <;> decide

omit [Fintype R] in
private theorem force_reverse {x y : R} {S : Multiset (R → Bool)}
    (h : charge S x < charge S y) :
    ∃ c ∈ S, c x = false ∧ c y = true := by
  let w : (R → ℤ) →+ ℤ :=
    { toFun := fun v => v x - v y
      map_zero' := by simp
      map_add' := fun _ _ => by simp only [Pi.add_apply]; abel }
  obtain ⟨c, hc, hlt⟩ := negative_term w (show w (charge S) < 0 from sub_neg.mpr h)
  refine ⟨c, hc, ?_⟩
  change sgn (c x) - sgn (c y) < 0 at hlt
  revert hlt
  cases c x <;> cases c y <;> decide

private theorem triple {a b : R → Bool} {S : Multiset (R → Bool)}
    (ha : valid a) (hb : valid b) (hg : good S)
    (hz : vec a + vec b + charge S = 0)
    (h : ∀ q, (common a b q).card = 1) :
    ∃ c T d, S = c ::ₘ T ∧ valid d ∧ vec a + vec b + vec c = vec d := by
  obtain ⟨x, hx⟩ := card_eq_one.mp (h true)
  obtain ⟨y, hy⟩ := card_eq_one.mp (h false)
  have hx' := (mem_filter.mp (show x ∈ common a b true by simp [hx])).2
  have hy' := (mem_filter.mp (show y ∈ common a b false by simp [hy])).2
  have hlt : charge S x < charge S y := by
    have u := congrFun hz x
    have v := congrFun hz y
    simp only [Pi.add_apply, vec, hx'.1, hx'.2, hy'.1, hy'.2, Pi.zero_apply,
      sgn, Bool.false_eq_true, if_false, if_true] at u v
    omega
  obtain ⟨c, hc, hcx, hcy⟩ := force_reverse hlt
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hc
  let d := fun t => if a t = b t then a t else c t
  have hd : vec a + vec b + vec c = vec d := by
    funext z
    have hp (u : a z = true) (v : b z = true) : c z = false := by
      have hmem : z ∈ common a b true := mem_filter.mpr ⟨mem_univ _,u,v⟩
      rw [hx, mem_singleton] at hmem
      exact hmem.symm ▸ hcx
    have hn (u : a z = false) (v : b z = false) : c z = true := by
      have hmem : z ∈ common a b false := mem_filter.mpr ⟨mem_univ _,u,v⟩
      rw [hy, mem_singleton] at hmem
      exact hmem.symm ▸ hcy
    simp only [d, Pi.add_apply, vec]
    revert hp hn
    cases a z <;> cases b z <;> cases c z <;> decide
  refine ⟨c, T, d, hT, ?_, hd⟩
  have hv := hg c hc
  unfold valid at *
  simp only [← hd, Pi.add_apply, sum_add_distrib, ha, hb, hv, add_zero]

end Pair

section Small

variable [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
private theorem two_or_three {a : R → Bool} {S : Multiset (R → Bool)}
    (hpos : 0 < Fintype.card R) (hsize : Fintype.card R ≤ 8)
    (hg : good (a ::ₘ S)) (hz : charge (a ::ₘ S) = 0) :
    (∃ b T, S = b ::ₘ T ∧ vec a + vec b = 0) ∨
    (4 < Fintype.card R ∧ ∃ b c T d, S = b ::ₘ c ::ₘ T ∧ valid d ∧
      vec a + vec b + vec c = vec d) := by
  obtain ⟨b, hb, hl⟩ := neg_pair hpos hz
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hb
  simp only [good_cons] at hg
  have h := common_card hg.1 hg.2.1
  by_cases ht : (common a b true).card = 0
  · exact Or.inl ⟨b,T,rfl,no_agreement (fun q => by
      have := h q
      have := h true
      omega)⟩
  have hh : ∀ q, (common a b q).card = 1 := by
    intro q
    have := h q
    have := h true
    omega
  have hm : 4 < Fintype.card R := by
    have := h true
    omega
  simp only [charge_cons, ← add_assoc] at hz
  obtain ⟨c,U,d,hu,hd,he⟩ := triple hg.1 hg.2.1 hg.2.2 hz hh
  exact Or.inr ⟨hm,b,c,U,d,by rw [hu],hd,he⟩

private theorem drop_pair {a b : R → Bool} {T : Multiset (R → Bool)}
    (ha : valid a) (h : vec a + vec b = 0) (ht : 0 ∈ flows T) :
    0 ∈ flows (a ::ₘ b ::ₘ T) := by
  rw [flows_cons, flows_cons, ← add_assoc]
  exact Set.mem_add.mpr ⟨_, opposite ha h, _, ht, zero_add _⟩

/-- The two- and four-row cases need no tables. -/
private theorem four (hm : 0 < Fintype.card R) (hs : Fintype.card R ≤ 4)
    (S : Multiset (R → Bool)) (hg : good S) (hz : charge S = 0) : 0 ∈ flows S := by
  induction S using Multiset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = 0
    · simp [he]
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero he
    obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨b,T,rfl,h⟩ := (two_or_three hm (by omega) hg hz).resolve_right
      (fun e => (not_lt_of_ge hs) e.1)
    simp only [good_cons] at hg
    simp only [charge_cons, ← add_assoc, h, zero_add] at hz
    apply drop_pair hg.1 h
    exact ih _ (Multiset.lt_iff_cons_le.mpr ⟨b, Multiset.le_cons_self _ _⟩) hg.2.2 hz

private theorem flip_small [LinearOrder R] {S : Multiset (R → Bool)}
    (hs : 0 < S.card) (h : S.card ≤ 4) (hg : good S) (hz : charge S = 0) :
    0 ∈ flows S := by
  obtain ⟨A, he⟩ := as_table S
  rw [← he] at hg hz ⊢
  let B : R → Fin S.card → Bool := fun x i => A i x
  have hB := four (R := Fin S.card) (by simpa using hs) (by simpa using h) (tab B)
    ((good_iff _).mpr ((charge_iff _).mp hz)) ((charge_iff _).mpr ((good_iff _).mp hg))
  exact (flows_iff _).mpr (FourCycles.transpose (A := B) ((flows_iff _).mp hB))

end Small

private def lifts [Fintype I] [DecidableEq R] (A : I → R → Bool) (d : R → Bool) : Prop :=
  choices d ⊆ flows (tab A)

/-- Relabel the five columns or the row set independently. -/
private theorem relabel {J U : Type}
    [Fintype I] [Fintype J] [DecidableEq R] [DecidableEq U]
    {A : I → R → Bool} {d : R → Bool} {B : J → U → Bool} {e : U → Bool}
    (p : J ≃ I) (q : U ≃ R) (hA : ∀ j x, A (p j) (q x) = B j x)
    (hd : ∀ x, d (q x) = e x) (hl : lifts B e) : lifts A d := by
  rintro _ ⟨f, hf, rfl⟩
  let g : U → U := fun x => q.symm (f (q x))
  have hg : across e g := by
    intro x
    simp [g, ← hd, (hf _).1, (hf _).2]
  obtain ⟨t, ht, h⟩ := (mem_flows B _).mp (hl ⟨g,hg,rfl⟩)
  let F := fun i x => q (t (p.symm i) (q.symm x))
  have he (j : J) (x : U) : F (p j) (q x) = q (t j x) := by simp [F]
  apply (mem_flows _ _).mpr
  refine ⟨F, ?_, ?_⟩
  · intro i y
    obtain ⟨j, rfl⟩ := p.surjective i
    obtain ⟨x, rfl⟩ := q.surjective y
    simp only [F, Equiv.symm_apply_apply, hA, (ht _ _).1, (ht _ _).2, and_self]
  · funext x y
    obtain ⟨u, rfl⟩ := q.surjective x
    obtain ⟨v, rfl⟩ := q.surjective y
    have h' := congrFun (congrFun h u) v
    rw [← p.sum_comp (fun i => net (A i) (F i))]
    simp only [Finset.sum_apply, net, vec, he, q.injective.eq_iff, hA, hd]
    simpa only [Finset.sum_apply, net, vec, g, Equiv.symm_apply_eq] using h'

private theorem five_induction [Fintype R] [LinearOrder R]
    (hm : 0 < Fintype.card R) (hs : Fintype.card R ≤ 8)
    (h5 : ∀ (A : Fin 5 → R → Bool) (d : R → Bool),
      good (tab A) → valid d → charge (tab A) = vec d →
      (∀ i j, ∃ x, A i x = A j x) → lifts A d)
    (S : Multiset (R → Bool)) (hg : good S) (hz : charge S = 0) : 0 ∈ flows S := by
  induction S using WellFounded.induction (measure Multiset.card).wf with
  | h S ih =>
    by_cases he : S = 0
    · simp [he]
    by_cases hfree : ∀ a ∈ S, ∀ b ∈ S, ∃ x, a x = b x
    case neg =>
      push Not at hfree
      obtain ⟨a, ha, b, hb, bad⟩ := hfree
      obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
      have hb' : b ∈ T := (Multiset.mem_cons.mp hb).resolve_left (by
        rintro rfl
        obtain ⟨x⟩ := Fintype.card_pos_iff.mp hm
        exact bad x rfl)
      obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem hb'
      have h : vec a + vec b = 0 := no_agreement (fun q => card_eq_zero.mpr
        (eq_empty_iff_forall_notMem.mpr fun x hx =>
          bad x ((mem_filter.mp hx).2.1.trans (mem_filter.mp hx).2.2.symm)))
      simp only [good_cons] at hg
      simp only [charge_cons, ← add_assoc, h, zero_add] at hz
      exact drop_pair hg.1 h (ih U (by change U.card < _; simp) hg.2.2 hz)
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero he
    obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
    rcases two_or_three hm hs hg hz with ⟨b,T,rfl,h⟩ | ⟨_,b,c,T,d,rfl,hd,h⟩
    · simp only [good_cons] at hg
      simp only [charge_cons, ← add_assoc, h, zero_add] at hz
      exact drop_pair hg.1 h (ih T (by change T.card < _; simp) hg.2.2 hz)
    have ht : charge (d ::ₘ T) = 0 := by
      simpa only [charge_cons, ← add_assoc, h] using hz
    have hg' : good (d ::ₘ T) := (good_cons _ _).mpr
      ⟨hd, by simp only [good_cons] at hg; exact hg.2.2.2⟩
    rcases two_or_three hm hs hg' ht with ⟨e,U,rfl,h'⟩ | ⟨_,e,f,U,k,rfl,hk,h'⟩
    · let L : Multiset (R → Bool) := a ::ₘ b ::ₘ c ::ₘ e ::ₘ 0
      have eq : a ::ₘ b ::ₘ c ::ₘ e ::ₘ U = L + U := by simp [L]
      rw [eq] at hg hz ⊢
      have hL : charge L = 0 := by simp only [L, charge_cons, charge_nil, add_zero, ← add_assoc, h, h']
      rw [good_add] at hg
      rw [charge_add, hL, zero_add] at hz
      apply merge (flip_small (by simp [L]) (by simp [L]) hg.1 hL)
      exact ih U (by change U.card < _; simp; omega) hg.2 hz
    · let L : Multiset (R → Bool) := a ::ₘ b ::ₘ c ::ₘ e ::ₘ f ::ₘ 0
      have eq : a ::ₘ b ::ₘ c ::ₘ e ::ₘ f ::ₘ U = L + U := by simp [L]
      rw [eq] at hg hz hfree ⊢
      have hL : charge L = vec k := by simp only [L, charge_cons, charge_nil, add_zero, ← add_assoc, h, h']
      rw [good_add] at hg
      rw [charge_add, hL] at hz
      have lift : choices k ⊆ flows L := by
        have ex : ∃ A : Fin 5 → R → Bool, tab A = L := by
          have t : ∃ A : Fin L.card → R → Bool, tab A = L := as_table L
          rw [show L.card = 5 by simp [L]] at t
          exact t
        obtain ⟨A, hA⟩ := ex
        rw [← hA] at hL hg ⊢
        rw [← hA] at hfree
        have hm' (j) : A j ∈ tab A + U :=
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨j,by simp,rfl⟩))
        exact h5 A k hg.1 hk hL fun i j => hfree _ (hm' i) _ (hm' j)
      exact contract lift (ih (k ::ₘ U) (by change (k ::ₘ U).card < _; simp) ((good_cons _ _).mpr ⟨hk,hg.2⟩)
        (by rw [charge_cons]; exact hz))

/-! ### The five-column lemma

Adjoin the negative of the sum as a sixth column. On either side of the
sum cut every row now has a minority two-set among the five old columns.
The two lists of two-sets have the same degree sequence. Sort the columns
by this sequence, then sort the rows separately on the two sides.
-/

private def masks : List ℕ := [3,5,6,9,10,12,17,18,20,24]

private def digit (p i : ℕ) : ℕ := p / 32 ^ i % 32

private def bit (p i : ℕ) : Bool := decide (p / 2 ^ i % 2 = 1)

private def rows5 : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | n+1, lo =>
    (masks.filter fun a => lo ≤ a).flatMap fun a =>
      (rows5 n a).map (fun p => a + 32 * p)

private theorem digit_succ {a : ℕ} (h : a < 32) (p i : ℕ) :
    digit (a + 32 * p) (i+1) = digit p i := by
  unfold digit
  rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h, zero_add]

private theorem rows5_complete {n lo : ℕ} (f : Fin n → ℕ) (hf : ∀ i, f i ∈ masks)
    (hs : Monotone f) (hl : ∀ i, lo ≤ f i) :
    ∃ p ∈ rows5 n lo, ∀ i, digit p i.val = f i := by
  induction n generalizing lo with
  | zero => exact ⟨0, by simp [rows5], fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨p,hp,he⟩ := ih (lo := f 0) (fun i => f i.succ) (fun i => hf _)
      (fun _ _ h => hs (Fin.succ_le_succ_iff.mpr h)) (fun i => hs (Fin.zero_le _))
    have lt : f 0 < 32 := (show ∀ a ∈ masks, a < 32 by decide) _ (hf 0)
    refine ⟨f 0 + 32*p, List.mem_flatMap.mpr ⟨f 0, List.mem_filter.mpr
      ⟨hf _, decide_eq_true (hl _)⟩, List.mem_map.mpr ⟨p,hp,rfl⟩⟩, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp [digit, Nat.mod_eq_of_lt lt]
    | succ i => exact (digit_succ lt p i.val).trans (he i)

private theorem minority (g : Fin 5 → Bool) (q : Bool) (h : (∑ j, sgn (g j)) = sgn q) :
    ∃ a ∈ masks, ∀ j : Fin 5, bit a j.val = decide (g j ≠ q) := by
  have t := (show ∀ (u v w x y q : Bool),
      sgn u + (sgn v + (sgn w + (sgn x + sgn y))) = sgn q →
      ∃ a ∈ masks, ∀ j : Fin 5, bit a j.val = decide (![u,v,w,x,y] j ≠ q)
      by decide +kernel) (g 0) (g 1) (g 2) (g 3) (g 4) q
  have eg : ![g 0,g 1,g 2,g 3,g 4] = g := by funext i; fin_cases i <;> rfl
  rw [eg] at t
  exact t (by simpa [Fin.sum_univ_succ] using h)

private def side (h p : ℕ) (x : Fin h) (j : Fin 5) := bit (digit p x.val) j.val

private def model (h p q : ℕ) (j : Fin 5) : Fin h ⊕ Fin h → Bool :=
  Sum.elim (fun x => !(side h p x j)) (fun y => side h q y j)

private def mark (h : ℕ) : Fin h ⊕ Fin h → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

private def freq (h p : ℕ) (j : Fin 5) : ℕ :=
  ∑ x : Fin h, (side h p x j).toNat

private def ordered (f : Fin 5 → ℕ) : Bool :=
  decide (f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3 ∧ f 3 ≤ f 4)

private def halves (h : ℕ) := (rows5 h 0).filter (fun p => ordered (freq h p))

private def basis5 (h : ℕ) : Prop :=
  ∀ p ∈ halves h, ∀ q ∈ halves h, freq h p = freq h q →
    (∀ i j, ∃ x, model h p q i x = model h p q j x) → lifts (model h p q) (mark h)


private theorem sort_half {h : ℕ} (B : Fin h → Fin 5 → Bool)
    (q : Bool) (hb : ∀ x, (∑ j, sgn (B x j)) = sgn q) :
    ∃ (e : Equiv.Perm (Fin h)) (p : ℕ), p ∈ rows5 h 0 ∧
      ∀ x j, side h p x j = decide (B (e x) j ≠ q) := by
  choose a ha he using fun x => minority _ q (hb x)
  let e := Tuple.sort a
  obtain ⟨p, hp, hh⟩ := rows5_complete (a ∘ e) (fun _ => ha _) (Tuple.monotone_sort a)
    (fun _ => Nat.zero_le _)
  refine ⟨e,p,hp,fun x j => ?_⟩
  rw [side, hh]
  exact he _ _

private theorem side_equiv [Fintype R] {h : ℕ} (hc : Fintype.card R = h + h)
    {d : R → Bool} (hd : valid d) :
    ∃ e : (Fin h ⊕ Fin h) ≃ R, ∀ x, d (e x) = mark h x := by
  let p := fun x => d x = true
  have hp : (univ.filter p).card = h := by
    have hh : 2 * (univ.filter p).card = Fintype.card R := (valid_iff d).mp hd
    omega
  have hn : (univ.filter (fun x => ¬p x)).card = h := by
    have t := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ, hp] at t
    omega
  let a := (Fintype.equivFinOfCardEq (α := {x // p x})
    (n := h) (by rw [Fintype.card_subtype]; exact hp)).symm
  let b := (Fintype.equivFinOfCardEq (α := {x // ¬p x})
    (n := h) (by rw [Fintype.card_subtype]; exact hn)).symm
  refine ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl p), ?_⟩
  rintro (x|y)
  · exact (a x).property
  · exact Bool.eq_false_iff.mpr (b y).property

private theorem freq_eq {h p q : ℕ} {j : Fin 5} (hj : valid (model h p q j)) :
    freq h p j = freq h q j := by
  have a (x : Fin h) : vec (model h p q j) (.inl x) = 1 - 2 * ((side h p x j).toNat : ℤ) := by
    change sgn (!(side h p x j)) = _
    cases side h p x j <;> decide
  have b (x : Fin h) : vec (model h p q j) (.inr x) = 2 * ((side h q x j).toNat : ℤ) - 1 := by
    change sgn (side h q x j) = _
    cases side h q x j <;> decide
  rw [valid, Fintype.sum_sum_type] at hj
  simp only [a,b,sum_sub_distrib,← mul_sum,← Nat.cast_sum] at hj
  unfold freq
  omega

private theorem normalized [Fintype R] [DecidableEq R] {h : ℕ}
    (hc : Fintype.card R = h + h) (check : basis5 h)
    (A : Fin 5 → R → Bool) (d : R → Bool) (hg : good (tab A))
    (hd : valid d) (hz : charge (tab A) = vec d)
    (hfree : ∀ i j, ∃ x, A i x = A j x) : lifts A d := by
  obtain ⟨e,he⟩ := side_equiv hc hd
  let deg := fun j => ∑ x : Fin h, (decide (A j (e (.inl x)) ≠ true)).toNat
  let s := Tuple.sort deg
  have hb (r : Fin h ⊕ Fin h) : (∑ j, sgn (A (s j) (e r))) = sgn (mark h r) := by
    rw [Equiv.sum_comp s (fun j => sgn (A j (e r))), ← he]
    rw [charge_tab] at hz
    have hh := congrFun hz (e r)
    rw [Finset.sum_apply] at hh
    exact hh
  obtain ⟨l,p,hp,hl⟩ := sort_half (fun x j => A (s j) (e (.inl x))) true (fun x => hb (.inl x))
  obtain ⟨r,q,hq,hr⟩ := sort_half (fun x j => A (s j) (e (.inr x))) false (fun x => hb (.inr x))
  let u := (Equiv.sumCongr l r).trans e
  have equiv (j x) : A (s j) (u x) = model h p q j x := by
    cases x with
    | inl x =>
      change A (s j) (e (.inl (l x))) = !(side h p x j)
      rw [hl]
      cases A (s j) (e (.inl (l x))) <;> decide
    | inr y =>
      change A (s j) (e (.inr (r y))) = side h q y j
      rw [hr]
      cases A (s j) (e (.inr (r y))) <;> decide
  have eq : freq h p = freq h q := by
    funext j
    apply freq_eq
    have v : valid (A (s j)) := hg _ (Multiset.mem_map.mpr ⟨s j, by simp,rfl⟩)
    rw [valid, ← u.sum_comp] at v
    simpa only [valid, vec, equiv] using v
  have ho : ordered (freq h p) = true := by
    have dge : freq h p = deg ∘ s := by
      funext j
      simp only [freq, hl, Function.comp_apply, deg]
      exact Equiv.sum_comp l (fun x => (decide (A (s j) (e (.inl x)) ≠ true)).toNat)
    rw [dge]
    have mon : Monotone (deg ∘ s) := Tuple.monotone_sort deg
    exact decide_eq_true ⟨mon (by decide), mon (by decide), mon (by decide), mon (by decide)⟩
  have hf (i j) : ∃ x, model h p q i x = model h p q j x := by
    obtain ⟨y, hy⟩ := hfree (s i) (s j)
    obtain ⟨x, rfl⟩ := u.surjective y
    exact ⟨x, by rw [← equiv, ← equiv, hy]⟩
  refine relabel s u equiv ?_ (check p (List.mem_filter.mpr ⟨hp,ho⟩)
    q (List.mem_filter.mpr ⟨hq,eq ▸ ho⟩) eq hf)
  rintro (x|x)
  · exact he (.inl (l x))
  · exact he (.inr (r x))

/-! Each certificate below stores the partners in the five involutions,
in base eight, one digit for each cell. A separate permutation list encodes
the prescribed matching on the sum cut. -/

private def oct (w i : ℕ) : ℕ := w / 8 ^ i % 8

private def unrow (h : ℕ) [NeZero h] (i : ℕ) : Fin h ⊕ Fin h :=
  if i < h then .inl (Fin.ofNat h i) else .inr (Fin.ofNat h (i - h))

private def rowno {h : ℕ} : Fin h ⊕ Fin h → ℕ :=
  Sum.elim Fin.val (fun x => h + x.val)

private def matching (h : ℕ) [NeZero h] (w : ℕ) (x : Fin h ⊕ Fin h) :=
  unrow h (oct w (rowno x))

private def tableF (h : ℕ) [NeZero h] (w : ℕ) (i : Fin 5) (x : Fin h ⊕ Fin h) :=
  unrow h (oct w (i.val * (h+h) + rowno x))

private def fullList (h : ℕ) [NeZero h] (L : List ℕ) : Prop :=
  ∀ g : Fin h → Fin h, Function.Injective g → ∃ a ∈ L,
    ∀ i, matching h a (.inl i) = .inr (g i) ∧ matching h a (.inr (g i)) = .inl i

private theorem fullList_apply {h : ℕ} [NeZero h] {L : List ℕ} (hl : fullList h L)
    (f : Fin h ⊕ Fin h → Fin h ⊕ Fin h) (hf : across (mark h) f) :
    ∃ a ∈ L, matching h a = f := by
  have ex (i : Fin h) : ∃ j, f (.inl i) = .inr j := by
    have t := (hf (.inl i)).2
    cases he : f (.inl i) with
    | inr j => exact ⟨j, rfl⟩
    | inl j => rw [he] at t; contradiction
  choose g hg using ex
  have hinj : Function.Injective g := by
    intro x y e
    have inv : Function.Involutive f := fun i => (hf i).1
    exact Sum.inl.inj (inv.injective (by rw [hg, hg, e]))
  obtain ⟨a,ha,hs⟩ := hl g hinj
  refine ⟨a,ha,?_⟩
  funext x
  cases x with
  | inl i => exact (hs i).1.trans (hg i).symm
  | inr j =>
    obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj j
    rw [(hs i).2, ← hg, (hf _).1]

private def matchTest (h : ℕ) [NeZero h] (p q a w : ℕ) : Bool :=
  let A := model h p q
  let f := tableF h w
  let g := matching h a
  let v := fun (i : Fin 5) x y => net (A i) (f i) x y
  decide ((∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
    ∀ x y, v 0 x y + (v 1 x y + (v 2 x y + (v 3 x y + v 4 x y))) =
      net (mark h) g x y)

private theorem matchTest_sound {h : ℕ} [NeZero h] {p q a w : ℕ}
    (ht : matchTest h p q a w = true) :
    net (mark h) (matching h a) ∈ flows (tab (model h p q)) := by
  unfold matchTest at ht
  simp only [decide_eq_true_eq] at ht
  apply (mem_flows _ _).mpr
  refine ⟨tableF h w, ht.1, ?_⟩
  funext x y
  simp only [Finset.sum_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    sum_empty, add_zero]
  exact ht.2 x y

private def validTests (h : ℕ) [NeZero h] (p q : ℕ) : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: L, w :: W => matchTest h p q a w && validTests h p q L W

private theorem validTests_sound {h : ℕ} [NeZero h] {p q : ℕ} {L W : List ℕ}
    (ht : validTests h p q L W = true) :
    ∀ a ∈ L, net (mark h) (matching h a) ∈ flows (tab (model h p q)) := by
  induction L generalizing W with
  | nil => simp
  | cons a L ih =>
    cases W with
    | nil => contradiction
    | cons w W =>
      rw [validTests, Bool.and_eq_true] at ht
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact matchTest_sound ht.1
      · exact ih ht.2 _ h

private theorem ready {h : ℕ} [NeZero h] {p q : ℕ} {L W : List ℕ} (hl : fullList h L)
    (ht : validTests h p q L W = true) : lifts (model h p q) (mark h) := by
  rintro _ ⟨f,hf,rfl⟩
  obtain ⟨a,ha,rfl⟩ := fullList_apply hl f hf
  exact validTests_sound ht _ ha

private def permAt (n : ℕ) [NeZero n] (a : ℕ) (i : Fin n) := Fin.ofNat n (oct a i.val)

private def injTest (n : ℕ) [NeZero n] (a : ℕ) : Bool :=
  decide (∀ i j, permAt n a i = permAt n a j → i = j)

private def routeTest (h : ℕ) [NeZero h] (keys : List (ℕ × ℕ)) (p q r s a b c : ℕ) :=
  let u := Sum.map (permAt h b) (permAt h c)
  decide ((r,s) ∈ keys) && injTest 5 a && injTest h b && injTest h c &&
    decide (∀ i x, model h p q (permAt 5 a i) (u x) = model h r s i x)

private theorem as_perm {n : ℕ} [NeZero n] {a : ℕ} (ha : injTest n a = true) :
    Function.Bijective (permAt n a) := by
  have hi : Function.Injective (permAt n a) := fun _ _ => of_decide_eq_true ha _ _
  exact ⟨hi,Finite.surjective_of_injective hi⟩

private theorem route_sound {h : ℕ} [NeZero h] {keys : List (ℕ × ℕ)}
    (hk : ∀ z ∈ keys, lifts (model h z.1 z.2) (mark h))
    {p q r s a b c : ℕ} (hr : routeTest h keys p q r s a b c = true) :
    lifts (model h p q) (mark h) := by
  simp only [routeTest, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨hr,ha⟩,hb⟩,hc⟩,he⟩ := hr
  refine relabel (Equiv.ofBijective _ (as_perm ha))
    (Equiv.sumCongr (Equiv.ofBijective _ (as_perm hb)) (Equiv.ofBijective _ (as_perm hc)))
    he ?_ (hk (r,s) hr)
  rintro (x|x) <;> rfl

private abbrev Route := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def routesPass (h : ℕ) [NeZero h] (keys : List (ℕ × ℕ)) (T : List Route) : Bool :=
  T.all fun ⟨p,q,r,s,a,b,c⟩ => routeTest h keys p q r s a b c

private def covered (h : ℕ) (T : List Route) (p q : ℕ) : Bool :=
  !(decide (∀ j, freq h p j = freq h q j)) ||
  T.any (fun t => t.1 == p && t.2.1 == q) ||
  decide (∃ i j, ∀ x, model h p q i x ≠ model h p q j x)

private theorem certify_basis {h : ℕ} [NeZero h] (keys : List (ℕ × ℕ)) (T : List Route)
    (hk : ∀ z ∈ keys, lifts (model h z.1 z.2) (mark h))
    (hr : routesPass h keys T = true)
    (hc : (halves h).all (fun p => (halves h).all (covered h T p)) = true) :
    basis5 h := by
  intro p hp q hq he hf
  have ok := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
  have no : ¬ ∃ i j, ∀ x, model h p q i x ≠ model h p q j x := by
    rintro ⟨i,j,e⟩
    obtain ⟨x,hx⟩ := hf i j
    exact e x hx
  have hey : ∀ j, freq h p j = freq h q j := congrFun he
  rw [covered, decide_eq_true hey, decide_eq_false no] at ok
  simp only [Bool.not_true, Bool.false_or, Bool.or_false, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨_,_,r,s,a,b,c⟩,ht,rfl,rfl⟩ := ok
  exact route_sound hk (p := _) (q := _) (r := r) (s := s) (a := a) (b := b) (c := c)
    (List.all_eq_true.mp hr _ ht)

private def keys3 : List (ℕ × ℕ) := [
  (25219, 18988), (25226, 25164), (25228, 25228)]

private def routes3 : List Route := [
  (25219, 18988, 25219, 18988, 18056, 136, 136), (25157, 21034, 25219, 18988, 18000, 136, 136),
  (25126, 21065, 25219, 18988, 17937, 136, 136), (21065, 25126, 25219, 18988, 17496, 136, 136),
  (21034, 25157, 25219, 18988, 17433, 136, 136), (18988, 25219, 25219, 18988, 16922, 136, 136),
  (25226, 25164, 25226, 25164, 18056, 136, 136), (25164, 25226, 25226, 25164, 14472, 129, 129),
  (25228, 25228, 25228, 25228, 18056, 136, 136)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem routes3_ok : routesPass 3 keys3 routes3 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private theorem coverage3 : (halves 3).all (fun p => (halves 3).all (covered 3 routes3 p)) = true := by decide +kernel
private def orders3 : List ℕ := [69987, 41259, 66396, 34028, 8989, 5349]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem complete3 : fullList 3 orders3 := by
  intro g hg
  have ht : ∀ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c →
      ∃ t ∈ orders3, ∀ i : Fin 3, matching 3 t (.inl i) = .inr (![a, b, c] i) ∧
         matching 3 t (.inr (![a, b, c] i)) = .inl i := by decide +kernel
  have he : ![g 0,g 1,g 2] = g := by funext i; fin_cases i <;> rfl
  have hh := ht (g 0) (g 1) (g 2) ⟨fun e => (by decide : (0 : Fin 3) ≠ 1) (hg e), fun e => (by decide : (0 : Fin 3) ≠ 2) (hg e), fun e => (by decide : (1 : Fin 3) ≠ 2) (hg e)⟩
  rwa [he] at hh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample3_0 : lifts (model 3 25219 18988) (mark 3) := by
  apply ready (W := [
  330506154445865812643887425, 330506154445865813776054314, 516217865866367384825430876,
    516217865866367384825398508, 378702553879257226039067484, 222642508719864059529823468]) complete3
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample3_1 : lifts (model 3 25226 25164) (mark 3) := by
  apply ready (W := [
  516218799391087394505953635, 516218799391087394505924907, 516218799391087394505950044,
    516218799391087394505917676, 516218799391087394505892637, 516218799391087394505888997]) complete3
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample3_2 : lifts (model 3 25228 25228) (mark 3) := by
  apply ready (W := [
  378702179994234617875730787, 378702179994234617875702059, 378702179994234617875727196,
    378702179994234617875694828, 378702179994234617875669789, 378702179994234617875666149]) complete3
  decide +kernel

private theorem basis3 : basis5 3 := by
  apply certify_basis keys3 routes3 _ routes3_ok coverage3
  intro z hz
  simp only [keys3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact sample3_0
  · exact sample3_1
  · exact sample3_2

private def keys4 : List (ℕ × ℕ) := [
  (807299, 807299), (807299, 811205), (807299, 807237), (811205, 807299), (811205, 674185),
  (807237, 807299), (807237, 805253), (807237, 804230), (807237, 607628), (811651, 805420),
  (807497, 811558), (807497, 807466), (811206, 674186), (807238, 805254), (807238, 608652),
  (811654, 807500), (807500, 811654), (807500, 807500), (811658, 811596), (811660, 811660),
  (807505, 807505)]

private def routes4 : List Route := [
  (807299, 807299, 807299, 807299, 18056, 1672, 1672), (807299, 811205, 807299, 811205, 18056, 1672, 1672),
  (807299, 807237, 807299, 807237, 18056, 1672, 1672), (807299, 805253, 807299, 807237, 14472, 1616, 1616),
  (807299, 807206, 807299, 807237, 17608, 1224, 1217), (807299, 804230, 807299, 807237, 13576, 720, 706),
  (807299, 676169, 807299, 811205, 17608, 1224, 1672), (807299, 674185, 807299, 807237, 10440, 1112, 1616),
  (807299, 673162, 807299, 807237, 9992, 664, 706), (807299, 607628, 807299, 811205, 13576, 720, 538),
  (811205, 807299, 811205, 807299, 18056, 1672, 1672), (811205, 674185, 811205, 674185, 18056, 1672, 1672),
  (811205, 673162, 811205, 674185, 14472, 1672, 538), (807237, 807299, 807237, 807299, 18056, 1672, 1672),
  (807237, 805253, 807237, 805253, 18056, 1672, 1672), (807237, 804230, 807237, 804230, 18056, 1672, 1672),
  (807237, 674185, 807237, 804230, 17601, 1217, 1672), (807237, 673162, 807237, 805253, 17601, 1217, 1672),
  (807237, 607628, 807237, 607628, 18056, 1672, 1672), (805253, 807299, 807237, 807299, 14472, 1616, 1616),
  (805253, 807237, 807237, 805253, 14472, 1616, 1616), (805253, 807206, 807237, 804230, 14472, 1616, 1616),
  (805253, 676169, 807237, 607628, 14472, 1616, 538), (805253, 674185, 807237, 805253, 13569, 706, 538),
  (805253, 673162, 807237, 804230, 13569, 706, 538), (807206, 807299, 807237, 807299, 17608, 1217, 1224),
  (807206, 805253, 807237, 804230, 18049, 1672, 1672), (807206, 804230, 807237, 805253, 18049, 1672, 1672),
  (807206, 674185, 807237, 805253, 17608, 1217, 1672), (807206, 673162, 807237, 804230, 17608, 1217, 1672),
  (807206, 607628, 807237, 607628, 17608, 1217, 1672), (804230, 807299, 807237, 807299, 13576, 706, 720),
  (804230, 807237, 807237, 804230, 14465, 1616, 1616), (804230, 807206, 807237, 805253, 14465, 1616, 1616),
  (804230, 676169, 807237, 607628, 13576, 706, 538), (804230, 674185, 807237, 804230, 13576, 706, 538),
  (804230, 673162, 807237, 805253, 13576, 706, 538), (676169, 807299, 811205, 807299, 17608, 1672, 1224),
  (676169, 805253, 811205, 674185, 17608, 1672, 1672), (676169, 804230, 811205, 674185, 10440, 1672, 538),
  (674185, 807299, 807237, 807299, 10440, 1616, 1112), (674185, 811205, 807237, 607628, 10440, 1616, 538),
  (674185, 807237, 807237, 804230, 10440, 1616, 1049), (674185, 805253, 807237, 805253, 9985, 706, 538),
  (674185, 807206, 807237, 805253, 10440, 1616, 1049), (674185, 804230, 807237, 804230, 9985, 706, 538),
  (673162, 807299, 807237, 807299, 9992, 706, 664), (673162, 811205, 807237, 607628, 9992, 706, 538),
  (673162, 807237, 807237, 805253, 10433, 1616, 1049), (673162, 805253, 807237, 804230, 9992, 706, 538),
  (673162, 807206, 807237, 804230, 10433, 1616, 1049), (673162, 804230, 807237, 805253, 9992, 706, 538),
  (607628, 807299, 811205, 807299, 13576, 538, 720), (607628, 807237, 811205, 674185, 13576, 538, 1616),
  (607628, 807206, 811205, 674185, 9992, 538, 1049), (811651, 805420, 811651, 805420, 18056, 1672, 1672),
  (811589, 807466, 811651, 805420, 18000, 1672, 1672), (811558, 807497, 811651, 805420, 17937, 1672, 1672),
  (807497, 811558, 807497, 811558, 18056, 1672, 1672), (807497, 807466, 807497, 807466, 18056, 1672, 1672),
  (807497, 805420, 807497, 807466, 18000, 1616, 1672), (807466, 811589, 807497, 811558, 18049, 1672, 1672),
  (807466, 807497, 807497, 807466, 18049, 1672, 1672), (807466, 805420, 807497, 807466, 17937, 1616, 1616),
  (805420, 811651, 807497, 811558, 17986, 1672, 1672), (805420, 807497, 807497, 807466, 17986, 1672, 1616),
  (805420, 807466, 807497, 807466, 17930, 1616, 1616), (811206, 674186, 811206, 674186, 18056, 1672, 1672),
  (807238, 805254, 807238, 805254, 18056, 1672, 1672), (807238, 674186, 807238, 805254, 17608, 1217, 1672),
  (807238, 608652, 807238, 608652, 18056, 1672, 1672), (805254, 807238, 807238, 805254, 14472, 1616, 1616),
  (805254, 676170, 807238, 608652, 14472, 1616, 538), (805254, 674186, 807238, 805254, 13576, 706, 538),
  (676170, 805254, 811206, 674186, 17608, 1672, 1672), (674186, 811206, 807238, 608652, 10440, 1616, 538),
  (674186, 807238, 807238, 805254, 10440, 1616, 1049), (674186, 805254, 807238, 805254, 9992, 706, 538),
  (608652, 807238, 811206, 674186, 13576, 538, 1616), (811654, 807500, 811654, 807500, 18056, 1672, 1672),
  (807562, 807500, 811654, 807500, 17608, 1112, 1224), (807500, 811654, 807500, 811654, 18056, 1672, 1672),
  (807500, 807562, 807500, 811654, 17608, 1224, 1112), (807500, 807500, 807500, 807500, 18056, 1672, 1672),
  (811658, 811596, 811658, 811596, 18056, 1672, 1672), (811596, 811658, 811658, 811596, 14472, 1665, 1665),
  (811660, 811660, 811660, 811660, 18056, 1672, 1672), (807505, 807505, 807505, 807505, 18056, 1672, 1672)]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
private theorem routes4_ok : routesPass 4 keys4 routes4 = true := by decide +kernel
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 4096 in
private theorem coverage4 : (halves 4).all (fun p => (halves 4).all (covered 4 routes4 p)) = true := by decide +kernel
private def orders4 : List ℕ := [6852524, 5017068, 6623092, 4557812, 2952572, 2722748, 6823845, 4988389, 6565685, 4471285, 2895165, 2636221, 6365030, 4299750, 6336302, 4241902, 2206526, 2177406, 859495, 629671, 830767, 571823, 371511, 342391]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem complete4 : fullList 4 orders4 := by
  intro g hg
  have ht : ∀ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d →
      ∃ t ∈ orders4, ∀ i : Fin 4, matching 4 t (.inl i) = .inr (![a, b, c, d] i) ∧
         matching 4 t (.inr (![a, b, c, d] i)) = .inl i := by decide +kernel
  have he : ![g 0,g 1,g 2,g 3] = g := by funext i; fin_cases i <;> rfl
  have hh := ht (g 0) (g 1) (g 2) (g 3) ⟨fun e => (by decide : (0 : Fin 4) ≠ 1) (hg e), fun e => (by decide : (0 : Fin 4) ≠ 2) (hg e), fun e => (by decide : (0 : Fin 4) ≠ 3) (hg e), fun e => (by decide : (1 : Fin 4) ≠ 2) (hg e), fun e => (by decide : (1 : Fin 4) ≠ 3) (hg e), fun e => (by decide : (2 : Fin 4) ≠ 3) (hg e)⟩
  rwa [he] at hh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_0 : lifts (model 4 807299 807299) (mark 4) := by
  apply ready (W := [
  586367857471794306295348262135697324, 586367857471794306295348262133861868, 586367857471794306295348262135467892,
    586367857471794306295348262133402612, 586367857471794306295348262131797372, 586367857471794306295348262131567548,
    540640769440287595967908758520749953, 540640769440287595967908758518914497, 708497357289593548211125405094403634,
    729443382182324670777562760481231347, 708497357289593548211125405090733114, 729443382182324670777562760479396283,
    911818739809476379358312420103778113, 911818739809476379358312420101712833, 711054011413348822590962148245040682,
    933971013592647816756994726673048043, 711054011413348822590962148240910906, 933971013592647816756994726670983547,
    618494539084663129369355172096867649, 618494539084663129369355172096637825, 786351117151341358592861891866721322,
    786315078319884935127645506729734571, 786351117151341358592861891866262066, 786315078319884935127645506729505139]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_1 : lifts (model 4 807299 811205) (mark 4) := by
  apply ready (W := [
  911498197083283519969194792276496300, 911498197083283519969194792274660844, 911498197083283519969194792276266868,
    911498197083283519969194792274201588, 911498197083283519969194792272596348, 911498197083283519969194792272366524,
    618173969861453233881719565451825068, 618173969861453233881719565449989612, 618173969861453243183623193269440372,
    786315074930068830723680287825686899, 618173969861453243183623193265769852, 933971008162147237420202071702987131,
    911818755573656259739287666444824385, 911818755573656259739287666442759105, 911818755573656259739287738905587242,
    890836682066841120950047556632633835, 911818755573656259739287738901457466, 890836682066841120950047556630569339,
    911818746772673701177526393370410305, 911818746772673701177526393370180481, 618494539084663243506339203915775018,
    890836673265858562388286283560055211, 618494539084663243506339203915315762, 890836673265858562388286283559825779]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_2 : lifts (model 4 807299 807237) (mark 4) := by
  apply ready (W := [
  618173971911786816934315429246570412, 618173971911786816934315429244734956, 618173971911786816934315429246340980,
    618173971911786816934315429244275700, 618173971911786816934315429242670460, 618173971911786816934315429242440636,
    786351113186671329499609486672420737, 786351113186671329499609486670585281, 786351113186671329499609559132954162,
    786351093123617046797642755641543668, 786351113186671329499609559129283642, 786351093123617046797642755639708604,
    933971013592647194323534355752906561, 933971013592647194323534355750841281, 618173965509324884675325411908423596,
    933971013592647194323534526979039723, 618173965509324884675325411904293820, 933971013592647194323534526976975227,
    618494539084663243506339131455012161, 618494539084663243506339131454782337, 911818746772673701177526465831173162,
    452092659322066540694972422894973355, 911818746772673701177526465830713906, 452092659322066540694972422894743923]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_3 : lifts (model 4 811205 807299) (mark 4) := by
  apply ready (W := [
  618173971911786692370371811123695532, 618173971911786692370371811121860076, 618173971911786692370371811123466100,
    618173971911786692370371811121400820, 618173971911786692370371811119795580, 618173971911786692370371811119565756,
    618173971930893396371331008514527148, 618173971930893396371331008512691692, 711054049891259024843797677759336308,
    732036123561241372006193120481217524, 711054049891259024843797677755665788, 732036123561241372006193120479382460,
    618173971930893201529833067905355636, 618173971930893201529833067903290356, 890836657669145607761294189969051564,
    911818721422951698466517699183545836, 890836657669145607761294189964921788, 911818721422951698466517699181481340,
    618173971930893201529740700355465076, 618173971930893396371227087519387564, 911818741197951068789230649001966634,
    911818741197951070446273836897333675, 911818741197951068789230649001507378, 911818741197951070446273836897104243]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_4 : lifts (model 4 811205 674185) (mark 4) := by
  apply ready (W := [
  451808150987273698515758190153994156, 451808150987273698515758190152158700, 451808150987273698515758190153764724,
    451808150987273698515758190151699444, 451808150987273698515758190150094204, 451808150987273698515758190149864380,
    911818755568300679313602811831841195, 618494509273129089935038257603957235, 934007077851545669771243927258947122,
    934007077849396993021538329818452467, 934007077851545669771243927255276602, 934007077849396993021538329816617403,
    618494532274318955234275550961954625, 618494532274318955234275550959889345, 934007072823642035180582025965923882,
    933971024035349941170897040893338091, 934007072823642035180582025961794106, 933971024035349941170897040891273595,
    911818755570449356063203999722830890, 911818755568300679313498890836701611, 934007077851544362358041099339889706,
    934007077849395685608335501901230507, 934007077851544362358041099339430450, 934007077849395685608335501901001075]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_5 : lifts (model 4 807237 807299) (mark 4) := by
  apply ready (W := [
  618173971911786580621421696516657068, 618173971911786580621421696514821612, 618173971911786580621421696516427636,
    618173971911786580621421696514362356, 618173971911786580621421696512757116, 618173971911786580621421696512527292,
    933971006287312147711792312241250177, 933971006287312147711792312239414721, 586367819146737395777056200636915250,
    708497301544485877610658996655852532, 586367819146737395777056200633244730, 708497301544485877610658996654017468,
    933971006287312147711776850376224577, 933971006287312147711776850374159297, 786351117151343130336557456988106282,
    395220962939788239495480170441903596, 786351117151343130336557456983976506, 395220962939788239495480170439839100,
    890836669095973918188530218948197697, 890836669095973918188530218947967873, 786351097327650255967649990282378282,
    890836669095973921061263831256854955, 786351097327650255967649990281919026, 890836669095973921061263831256625523]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_6 : lifts (model 4 807237 805253) (mark 4) := by
  apply ready (W := [
  933971041929859734162279623614304172, 933971041929859734162279623612468716, 933971041929859734162279623614074740,
    933971041929859734162279623612009460, 933971041929859734162279623610404220, 933971041929859734162279623610174396,
    890836659313346339111048512807788417, 890836659313346339111048512805952961, 786315068297896913526786044796931956,
    933971041929859734162278171929840628, 786315068297896913526786044793261436, 933971041929859734162278171928005564,
    452092652674889459010950125514223425, 452092652674889459010950125512158145, 586367819146737779748056880324341290,
    419965949371984562459680226281578987, 586367819146737779748056880320211514, 419965949371984562459680226279514491,
    890836669095974071432523873537326401, 890836669095974071432523873537096577, 786351127139186721910194716403366954,
    786315078319887567725822943777321387, 786351127139186721910194716402907698, 786315078319887567725822943777091955]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_7 : lifts (model 4 807237 804230) (mark 4) := by
  apply ready (W := [
  786351117111840516194188404200631850, 786315068297896544433761048878703083, 786315068297896913526800613528137537,
    786315068297896913526800613526072257, 786315068297896544433761048876638587, 786351117111840516194188404196502074,
    786351127139186721910319306927185442, 711054023873129325704995522448134627, 911498189627143652072840616176201473,
    911498189627143652072840616174107073, 711054023873129325704995522446041403, 786351127139186721910319306922997818,
    933971013592647967128236833791614822, 933971013592647967128236833789549542, 933971013592647967128236833791586094,
    933971013592647967128236833789491694, 933971013592647967128236833787456318, 933971013592647967128236833787427198,
    933971003810020234806530429643988838, 451808134560672406095820609286151142, 933971003810020234806530429643960110,
    451808134560672406095820609286093294, 911498211561893723160533686181276417, 911498211561893723160533686181247297]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_8 : lifts (model 4 807237 607628) (mark 4) := by
  apply ready (W := [
  786315071678061505275782611706359598, 933971029035452219786111407606522347, 911498198428123618867379559646457665,
    911498198428123618867379559644392385, 933971029035452219786111407604457851, 786315071678061505275782611702229822,
    933971024035346789742519935177924454, 933971029035451695206788259881882083, 729443360252928125823145072712429313,
    729443360252928125823145072710334913, 933971029035451695206788259879788859, 933971024035346789742519935173736830,
    933971024035349196959440744831065958, 933971024035349196959440744829000678, 933971024035349196959440744831037230,
    933971024035349196959440744828942830, 933971024035349196959440744826907454, 933971024035349196959440744826878334,
    618173942252013558133959123326279526, 618494499354706925707610135767490082, 618173942252013558133959123326250798,
    618494499354707450286931831809961514, 933970978910988550480774245656668929, 933970978910988550480774245656639809]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_9 : lifts (model 4 811651 805420) (mark 4) := by
  apply ready (W := [
  542912920055142462391849817614212993, 542912920055142462391849817612377537, 542912953414241528838046334220394034,
    542912953386440957353393221397795315, 542912953414241528838046334216723514, 542912953386440957353393221395960251,
    734654376239236580856595833307013029, 734654376239236580856595833305177573, 734654376239236580856595833306754869,
    734654376239236580856595833304660469, 734654376239236580856595833303084349, 734654376239236580856595833302825405,
    716445843017558099898850701415554981, 734654376213584482561478526700887525, 695650114148976510831634324438396725,
    695650114148976510831634324436302325, 734654376213584482561478526698794301, 716445843017558099898850701411367357,
    588986067190532690220331696577584613, 425357737629249105257758840853110693, 259173293303690610235013940011347261,
    259173293303690610235013940011088317, 425357737629249105257758840852852533, 588986067190532690220331696577067509]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_10 : lifts (model 4 807497 811558) (mark 4) := by
  apply ready (W := [
  542912920055142583352054674530918273, 542912920055142583352054674529082817, 524735444429229738167211149777854002,
    524735444429229738167176500129193522, 524735444429229738167211149774183482, 524735453111734974639504873162169402,
    734654351873242239193998651856265125, 734654351873242239193998651854429669, 734654351873242239193998651856006965,
    734654351873242239193998651853912565, 734654351873242239193998651852336445, 734654351873242239193998651852077501,
    732036101868001096745659134817803810, 734654351873242239193987098409180645, 734654354954609990310112981744561921,
    734654354954609990310112981742467521, 734654351873242239193987098407087421, 732036101868001096745659134813616186,
    732036110668981063540036312677456930, 734654343190737002721597151666249637, 734654363755589957104490159604215041,
    734654363755589957104490159603956097, 734654343190737002721597151665991477, 732036110668981063540036312676939826]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_11 : lifts (model 4 807497 807466) (mark 4) := by
  apply ready (W := [
  588986077417310043047701209319890817, 588986077417310043047701209318055361, 586367822145265499074909236044914226,
    419965978269936122026407066421580275, 586367822145265499074909236041243706, 419965978269936122026407066419745211,
    588986077417310188219271533526785957, 588986077417310188219271533524950501, 588986077417310188219271533526527797,
    588986077417310188219271533524433397, 588986077417310188219271533522857277, 588986077417310188219271533522598333,
    588986077417310034975270181299298213, 734654376549837540007407314696674789, 734654363755589439586972993210789121,
    406900778899152364021709218115378625, 734654376549837540007407314694581565, 588986077417310034975270181295110589,
    406900778902358839098709597599047141, 588986077417310188219167612531646373, 588986097982163142602060620469611777,
    588986097982163142602060620469352833, 588986077417310188219167612531388213, 406900778902358839098709597598530037]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_12 : lifts (model 4 811206 674186) (mark 4) := by
  apply ready (W := [
  934007077851545669771246328095477676, 934007077851545669771246328093642220, 934007077851545669771246328095248244,
    934007077851545669771246328093182964, 934007077851545669771246328091577724, 934007077851545669771246328091347900,
    934007077851545669771246328095448997, 934007077851545669771246328093613541, 934007077851545669771246328095190837,
    934007077851545669771246328093096437, 934007077851545669771246328091520317, 934007077851545669771246328091261373,
    934007077851545669771246328094990182, 934007077851545669771246328092924902, 934007077851545669771246328094961454,
    934007077851545669771246328092867054, 934007077851545669771246328090831678, 934007077851545669771246328090802558,
    934007077851545669771246328089484647, 934007077851545669771246328089254823, 934007077851545669771246328089455919,
    934007077851545669771246328089196975, 934007077851545669771246328088996663, 934007077851545669771246328088967543]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_13 : lifts (model 4 807238 805254) (mark 4) := by
  apply ready (W := [
  786315078319887567725963921714614188, 786315078319887567725963921712778732, 786315078319887567725963921714384756,
    786315078319887567725963921712319476, 786315078319887567725963921710714236, 786315078319887567725963921710484412,
    786315078319887567725963921714585509, 786315078319887567725963921712750053, 786315078319887567725963921714327349,
    786315078319887567725963921712232949, 786315078319887567725963921710656829, 786315078319887567725963921710397885,
    786315078319887567725963921714126694, 786315078319887567725963921712061414, 786315078319887567725963921714097966,
    786315078319887567725963921712003566, 786315078319887567725963921709968190, 786315078319887567725963921709939070,
    786315078319887567725963921708621159, 786315078319887567725963921708391335, 786315078319887567725963921708592431,
    786315078319887567725963921708333487, 786315078319887567725963921708133175, 786315078319887567725963921708104055]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_14 : lifts (model 4 807238 608652) (mark 4) := by
  apply ready (W := [
  933971029035452219786116166415060908, 933971029035452219786116166413225452, 933971029035452219786116166414831476,
    933971029035452219786116166412766196, 933971029035452219786116166411160956, 933971029035452219786116166410931132,
    933971029035452219786116166415032229, 933971029035452219786116166413196773, 933971029035452219786116166414774069,
    933971029035452219786116166412679669, 933971029035452219786116166411103549, 933971029035452219786116166410844605,
    933971029035452219786116166414573414, 933971029035452219786116166412508134, 933971029035452219786116166414544686,
    933971029035452219786116166412450286, 933971029035452219786116166410414910, 933971029035452219786116166410385790,
    933971029035452219786116166409067879, 933971029035452219786116166408838055, 933971029035452219786116166409039151,
    933971029035452219786116166408780207, 933971029035452219786116166408579895, 933971029035452219786116166408550775]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_15 : lifts (model 4 811654 807500) (mark 4) := by
  apply ready (W := [
  586367824174641372843677642471804844, 586367824174641372843677642469969388, 586367824174641372843677642471575412,
    586367824174641372843677642469510132, 586367824174641372843677642467904892, 586367824174641372843677642467675068,
    586367824174641372843677642471776165, 586367824174641372843677642469940709, 586367824174641372843677642471518005,
    586367824174641372843677642469423605, 586367824174641372843677642467847485, 586367824174641372843677642467588541,
    586367824174641372843677642471317350, 586367824174641372843677642469252070, 586367824174641372843677642471288622,
    586367824174641372843677642469194222, 586367824174641372843677642467158846, 586367824174641372843677642467129726,
    586367824174641372843677642465811815, 586367824174641372843677642465581991, 586367824174641372843677642465783087,
    586367824174641372843677642465524143, 586367824174641372843677642465323831, 586367824174641372843677642465294711]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_16 : lifts (model 4 807500 811654) (mark 4) := by
  apply ready (W := [
  734654351873242257707171923540610988, 734654351873242257707171923538775532, 734654351873242257707171923540381556,
    734654351873242257707171923538316276, 734654351873242257707171923536711036, 734654351873242257707171923536481212,
    734654351873242257707171923540582309, 734654351873242257707171923538746853, 734654351873242257707171923540324149,
    734654351873242257707171923538229749, 734654351873242257707171923536653629, 734654351873242257707171923536394685,
    734654351873242257707171923540123494, 734654351873242257707171923538058214, 734654351873242257707171923540094766,
    734654351873242257707171923538000366, 734654351873242257707171923535964990, 734654351873242257707171923535935870,
    734654351873242257707171923534617959, 734654351873242257707171923534388135, 734654351873242257707171923534589231,
    734654351873242257707171923534330287, 734654351873242257707171923534129975, 734654351873242257707171923534100855]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_17 : lifts (model 4 807500 807500) (mark 4) := by
  apply ready (W := [
  716445828008951833508412535966568364, 716445828008951833508412535964732908, 716445828008951833508412535966338932,
    716445828008951833508412535964273652, 716445828008951833508412535962668412, 716445828008951833508412535962438588,
    716445828008951833508412535966539685, 716445828008951833508412535964704229, 716445828008951833508412535966281525,
    716445828008951833508412535964187125, 716445828008951833508412535962611005, 716445828008951833508412535962352061,
    716445828008951833508412535966080870, 716445828008951833508412535964015590, 716445828008951833508412535966052142,
    716445828008951833508412535963957742, 716445828008951833508412535961922366, 716445828008951833508412535961893246,
    716445828008951833508412535960575335, 716445828008951833508412535960345511, 716445828008951833508412535960546607,
    716445828008951833508412535960287663, 716445828008951833508412535960087351, 716445828008951833508412535960058231]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_18 : lifts (model 4 811658 811596) (mark 4) := by
  apply ready (W := [
  552320549270873118853084884832391084, 552320549270873118853084884830555628, 552320549270873118853084884832161652,
    552320549270873118853084884830096372, 552320549270873118853084884828491132, 552320549270873118853084884828261308,
    552320549270873118853084884832362405, 552320549270873118853084884830526949, 552320549270873118853084884832104245,
    552320549270873118853084884830009845, 552320549270873118853084884828433725, 552320549270873118853084884828174781,
    552320549270873118853084884831903590, 552320549270873118853084884829838310, 552320549270873118853084884831874862,
    552320549270873118853084884829780462, 552320549270873118853084884827745086, 552320549270873118853084884827715966,
    552320549270873118853084884826398055, 552320549270873118853084884826168231, 552320549270873118853084884826369327,
    552320549270873118853084884826110383, 552320549270873118853084884825910071, 552320549270873118853084884825880951]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_19 : lifts (model 4 811660 811660) (mark 4) := by
  apply ready (W := [
  552320549270873085430462683088981932, 552320549270873085430462683087146476, 552320549270873085430462683088752500,
    552320549270873085430462683086687220, 552320549270873085430462683085081980, 552320549270873085430462683084852156,
    552320549270873085430462683088953253, 552320549270873085430462683087117797, 552320549270873085430462683088695093,
    552320549270873085430462683086600693, 552320549270873085430462683085024573, 552320549270873085430462683084765629,
    552320549270873085430462683088494438, 552320549270873085430462683086429158, 552320549270873085430462683088465710,
    552320549270873085430462683086371310, 552320549270873085430462683084335934, 552320549270873085430462683084306814,
    552320549270873085430462683082988903, 552320549270873085430462683082759079, 552320549270873085430462683082960175,
    552320549270873085430462683082701231, 552320549270873085430462683082500919, 552320549270873085430462683082471799]) complete4
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem sample4_20 : lifts (model 4 807505 807505) (mark 4) := by
  apply ready (W := [
  542912917465028572558820752509931436, 542912917465028572558820752508095980, 542912917465028572558820752509702004,
    542912917465028572558820752507636724, 542912917465028572558820752506031484, 542912917465028572558820752505801660,
    542912917465028297105424273621278593, 542912917465028297105424273619443137, 504289684329212508445678261795884916,
    340661360018106992732221041078012916, 504289684329212508445678261792214396, 340661360018106992732221041076177852,
    520187211278512219105510823150554996, 520187211278512219105510823148489716, 542912917465028459560666754102390314,
    540640753730152871782629637000061419, 542912917465028459560666754098260538, 540640753730152871782629636997996923,
    208862978171648027716644770363018620, 208862978171648027716644770362788796, 540640742861881542596307335143816234,
    215718353389518623699418784616452012, 540640742861881542596307335143356978, 215718353389518623699418784616222580]) complete4
  decide +kernel

private theorem basis4 : basis5 4 := by
  apply certify_basis keys4 routes4 _ routes4_ok coverage4
  intro z hz
  simp only [keys4, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sample4_0
  · exact sample4_1
  · exact sample4_2
  · exact sample4_3
  · exact sample4_4
  · exact sample4_5
  · exact sample4_6
  · exact sample4_7
  · exact sample4_8
  · exact sample4_9
  · exact sample4_10
  · exact sample4_11
  · exact sample4_12
  · exact sample4_13
  · exact sample4_14
  · exact sample4_15
  · exact sample4_16
  · exact sample4_17
  · exact sample4_18
  · exact sample4_19
  · exact sample4_20

/-- Uniform width, including arbitrary repeated columns. -/
private theorem small {m : ℕ} (hp : 0 < m) (he : Even m) (hs : m ≤ 8)
    (S : Multiset (Fin m → Bool)) (hg : good S) (hz : charge S = 0) : 0 ∈ flows S := by
  rw [even_iff_two_dvd] at he
  rcases show m ≤ 4 ∨ m = 6 ∨ m = 8 by omega with h|rfl|rfl
  · exact four (by simpa using hp) (by simpa using h) _ hg hz
  · exact five_induction (by simp) (by simp) (normalized (by simp) basis3) S hg hz
  · exact five_induction (by simp) (by simp) (normalized (by simp) basis4) S hg hz

theorem through_eight {m n : ℕ} (hp : 0 < m) (he : Even m) (hs : m ≤ 8)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  exact (flows_iff _).mp (small hp he hs _ ((good_iff _).mpr (by simpa using hc))
    ((charge_iff _).mpr (by simpa using hr)))

section LinkProofs

/-! ### Local transitions with prescribed imbalance

A patch assigns opposite partners on just the indicated set of labels.
They can be joined along disjoint supports, including within one row pair.
-/

variable [DecidableEq R]

private def arc (x y : R) (u v : R) : ℤ :=
  (if u = x ∧ v = y then 1 else 0) - (if u = y ∧ v = x then 1 else 0)

private theorem back (x y : R) : arc y x = -arc x y := by
  funext u v
  simp only [arc, Pi.neg_apply, neg_sub]

private def patch (p : R → Bool) (s : Finset R) (w : R → R → ℤ) : Prop :=
  ∃ f : R → R, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ p (f x) = !(p x)) ∧
    ∀ x y, (if x ∈ s then net p f x y else 0) = w x y

private theorem patch_empty (p : R → Bool) : patch p ∅ 0 :=
  ⟨id, by simp, by simp⟩

private theorem patch_arc {p : R → Bool} {x y : R} (hx : p x = true) (hy : p y = false) :
    patch p {x,y} (arc x y) := by
  have ne : x ≠ y := by rintro rfl; simp [hx] at hy
  let f := fun u => if u = x then y else x
  refine ⟨f,?_,?_⟩
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl|rfl <;> simp [f,ne.symm,hx,hy]
  · intro u v
    by_cases h : u = x
    · subst u
      simp [arc, f, net, vec, hx, ne, sgn, eq_comm]
    by_cases k : u = y
    · subst u
      simp [arc, f, net, vec, hy, ne, ne.symm, sgn, eq_comm, neg_ite]
    simp [arc, h, k]

private theorem patch_join {p : R → Bool} {s t : Finset R} {v w : R → R → ℤ}
    (hv : patch p s v) (hw : patch p t w) (hd : Disjoint s t) :
    patch p (s ∪ t) (v + w) := by
  obtain ⟨f,hf,ef⟩ := hv
  obtain ⟨g,hg,eg⟩ := hw
  let F := fun x => if x ∈ s then f x else g x
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with a|b
    · obtain ⟨m,h,e⟩ := hf _ a
      simp [F,a,m,h,e]
    · obtain ⟨m,h,e⟩ := hg _ b
      have k := disjoint_right.mp hd
      simp [F, k b, k m, m, h, e]
  · intro x y
    rw [Pi.add_apply, Pi.add_apply, ← ef, ← eg]
    by_cases h : x ∈ s
    · simp [h, disjoint_left.mp hd h, net, F]
    · simp [h, net, F]

private theorem patch_extend {p : R → Bool} {s : Finset R} {v : R → R → ℤ} {x y : R}
    (hx : p x = true) (hy : p y = false) (h : x ∉ s) (k : y ∉ s)
    (hv : patch p s v) : patch p (insert x (insert y s)) (arc x y + v) := by
  simpa using patch_join (patch_arc hx hy) hv (by simp [h,k])

private theorem patch_zero {p : R → Bool} {s : Finset R} {v : R → R → ℤ}
    (hv : patch p s v) : ∑ x ∈ s, vec p x = 0 := by
  obtain ⟨f,hf,_⟩ := hv
  have e : ∑ x ∈ s, vec p x = ∑ x ∈ s, -vec p x := by
    refine sum_bij' (fun x _ => f x) (fun x _ => f x)
      (fun _ hx => (hf _ hx).1) (fun _ hx => (hf _ hx).1)
      (fun _ hx => (hf _ hx).2.1) (fun _ hx => (hf _ hx).2.1) ?_
    intro x hx
    simp [vec, (hf _ hx).2.2, sgn_neg]
  rw [sum_neg_distrib] at e
  omega

private theorem patch_exists {p : R → Bool} {s : Finset R} (hs : ∑ x ∈ s, vec p x = 0) :
    ∃ v, patch p s v := by
  let a := fun x : s => p x.val
  have ha : valid a := by
    rw [sum_subtype s (p := fun x => x ∈ s) (fun x => Iff.rfl)] at hs
    exact hs
  obtain ⟨f,hf⟩ := exists_across ha
  let F := fun x => if hx : x ∈ s then (f ⟨x,hx⟩).val else x
  refine ⟨_,F,?_,fun _ _ => rfl⟩
  intro x hx
  have k := (f ⟨x,hx⟩).property
  have e := hf ⟨x,hx⟩
  simp only [F, dif_pos hx, k, dif_pos, Subtype.coe_eta, e.1, true_and]
  exact e.2

private theorem patch_opp {p q : R → Bool} {s : Finset R} {w : R → R → ℤ}
    (h : ∀ x ∈ s, q x = !p x) (hw : patch p s w) : patch q s (-w) := by
  obtain ⟨f,hf,he⟩ := hw
  refine ⟨f,fun x hx => ⟨(hf _ hx).1,(hf _ hx).2.1,?_⟩,?_⟩
  · rw [h _ (hf _ hx).1, h _ hx, (hf _ hx).2.2]
  · intro x y
    rw [Pi.neg_apply, Pi.neg_apply, ← he]
    by_cases hx : x ∈ s
    · simp [net,vec,h _ hx,hx,sgn_neg,neg_ite]
    · simp [hx]

private theorem patch_finish [Fintype R] {p : R → Bool} {w : R → R → ℤ}
    (hw : patch p univ w) : w ∈ choices p := by
  obtain ⟨f,hf,he⟩ := hw
  exact ⟨f, fun x => (hf x (mem_univ x)).2, funext fun x => funext fun y => by
    simpa using he x y⟩

private theorem complete_pair [Fintype R] {p q : R → Bool} {s : Finset R}
    {u v : R → R → ℤ} (hp : valid p) (ho : ∀ x ∉ s, q x = !p x)
    (hu : patch p s u) (hv : patch q s v) : u + v ∈ choices p + choices q := by
  have hc := sum_add_sum_compl s (vec p)
  rw [patch_zero hu, zero_add, show (∑ x, vec p x) = 0 from hp] at hc
  obtain ⟨w,hw⟩ := patch_exists hc
  have hh := patch_opp (q := q) (fun x hx => ho x (mem_compl.mp hx)) hw
  have a := patch_join hu hw disjoint_compl_right
  have b := patch_join hv hh disjoint_compl_right
  rw [union_compl] at a b
  exact Set.mem_add.mpr ⟨_,patch_finish a,_,patch_finish b,by abel⟩

private theorem patch2 {p : R → Bool} {x y z w : R} (hx : p x = true) (hy : p y = false)
    (hz : p z = true) (hw : p w = false) (hd : x ≠ z ∧ y ≠ w) :
    patch p {x,y,z,w} (arc x y + arc z w) := by
  have hxw : x ≠ w := by intro h; simp [h, hw] at hx
  have hyz : y ≠ z := by intro h; simp [h, hz] at hy
  exact patch_extend hx hy (by simp [hd.1,hxw]) (by simp [hd.2,hyz]) (patch_arc hz hw)

private theorem patch3 {p : R → Bool} {x y z w a b : R}
    (hx : p x = true) (hy : p y = false) (hz : p z = true) (hw : p w = false)
    (ha : p a = true) (hb : p b = false)
    (hd : x ≠ z ∧ x ≠ a ∧ z ≠ a ∧ y ≠ w ∧ y ≠ b ∧ w ≠ b) :
    patch p {x,y,z,w,a,b} (arc x y + (arc z w + arc a b)) := by
  have hxw : x ≠ w := by intro h; simp [h, hw] at hx
  have hxb : x ≠ b := by intro h; simp [h, hb] at hx
  have hyz : y ≠ z := by intro h; simp [h, hz] at hy
  have hya : y ≠ a := by intro h; simp [h, ha] at hy
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  exact patch_extend hx hy (by simp [h1,h2,hxw,hxb]) (by simp [h4,h5,hyz,hya])
    (patch2 hz hw ha hb ⟨h3,h6⟩)

private def twice (x y : R) := arc x y + arc x y

private def fork (x y a b : R) := arc x a + arc x b + arc a y + arc b y

private def bend (x y a b : R) := arc x y + arc x a + arc a b + arc b y

private theorem fork_swap (x y a b : R) : fork x y a b = fork x y b a := by
  unfold fork
  ac_rfl

private def single [Fintype R] (p q : R → Bool) (x y : R) : Prop :=
  valid p ∧ valid q ∧ p x = true ∧ q x = true ∧ p y = false ∧ q y = false ∧
    ∀ a, a ≠ x → a ≠ y → q a = !p a

private def mixed (x y a : R) : Prop := a ≠ x ∧ a ≠ y

section Strips

variable [Fintype R] {p q : R → Bool} {x y z a b w : R}

omit [DecidableEq R] in
private theorem single_ne (d : single p q x y) : x ≠ y := by
  obtain ⟨_,_,h,_,k,_⟩ := d
  rintro rfl
  rw [k] at h
  contradiction

private theorem orient (d : single p q x y) (ha : mixed x y a) :
    ∃ r s, single r s x y ∧ r a = true ∧ choices p + choices q = choices r + choices s ∧
      (∀ i j, mixed x y i → mixed x y j → (r i = r j ↔ p i = p j)) := by
  obtain ⟨hp,hq,px,qx,py,qy,hh⟩ := d
  cases t : p a with
  | true => exact ⟨p,q,⟨hp,hq,px,qx,py,qy,hh⟩,t,rfl,fun _ _ _ _ => Iff.rfl⟩
  | false =>
    refine ⟨q,p,⟨hq,hp,qx,px,qy,py,?_⟩, by rw [hh a ha.1 ha.2, t]; rfl, add_comm _ _, ?_⟩
    · intro i h k
      rw [hh i h k, Bool.not_not]
    · intro i j hi hj
      rw [hh i hi.1 hi.2,hh j hj.1 hj.2]
      simp

private theorem direct (d : single p q x y) : twice x y ∈ choices p + choices q := by
  obtain ⟨hp,_,px,qx,py,qy,hh⟩ := d
  apply complete_pair hp _ (patch_arc px py) (patch_arc qx qy)
  intro z hz
  simp only [mem_insert, mem_singleton, not_or] at hz
  exact hh z hz.1 hz.2

private theorem two_hubs (d : single p q x y) (ha : mixed x y a) (hb : mixed x y b)
    (h : p a ≠ p b) :
    fork x y a b ∈ choices p + choices q ∧ bend x y a b ∈ choices p + choices q := by
  obtain ⟨r,s,⟨hr,_,rx,sx,ry,sy,hh⟩,ra,he,heq⟩ := orient d ha
  have rb : r b = false := Bool.eq_false_iff.mpr (fun t => h ((heq a b ha hb).mp (ra.trans t.symm)))
  have sa : s a = false := by rw [hh _ ha.1 ha.2,ra]; rfl
  have sb : s b = true := by rw [hh _ hb.1 hb.2,rb]; rfl
  have ho : ∀ u ∉ ({x,b,a,y} : Finset R), s u = !r u := by
    intro u hu
    exact hh u (by rintro rfl; simp at hu) (by rintro rfl; simp at hu)
  have t := patch2 sx sa sb sy ⟨hb.1.symm,ha.2⟩
  rw [show ({x,a,b,y} : Finset R) = {x,b,a,y} by rw [insert_comm a b]] at t
  have h1 := complete_pair hr ho (patch2 rx rb ra ry ⟨ha.1.symm,hb.2⟩) t
  have u := patch2 rx ry ra rb ⟨ha.1.symm,hb.2.symm⟩
  rw [show ({x,y,a,b} : Finset R) = {x,b,a,y} by
    ext; simp only [mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at u
  have h2 := complete_pair hr ho u t
  rw [he]
  constructor
  · convert h1 using 1; unfold fork; ac_rfl
  · convert h2 using 1; unfold bend; ac_rfl

private theorem long_strip (d : single p q x y)
    (ha : mixed x y a) (hb : mixed x y b) (hz : mixed x y z) (hw : mixed x y w)
    (hab : p a ≠ p b) (haz : p a = p z) (hzw : p z ≠ p w) (az : a ≠ z) (bw : b ≠ w) :
    fork x z a b - fork y z a w ∈ choices p + choices q ∧
    bend x z a b - fork y z x w ∈ choices p + choices q := by
  obtain ⟨r,s,⟨hr,_,rx,sx,ry,sy,hh⟩,ra,he,heq⟩ := orient d ha
  have rb : r b = false := Bool.eq_false_iff.mpr
    (fun t => hab ((heq a b ha hb).mp (ra.trans t.symm)))
  have rz : r z = true := ((heq a z ha hz).mpr haz).symm.trans ra
  have rw' : r w = false := Bool.eq_false_iff.mpr
    (fun t => hzw ((heq z w hz hw).mp (rz.trans t.symm)))
  have sa : s a = false := by rw [hh _ ha.1 ha.2,ra]; rfl
  have sb : s b = true := by rw [hh _ hb.1 hb.2,rb]; rfl
  have sz : s z = false := by rw [hh _ hz.1 hz.2,rz]; rfl
  have sw : s w = true := by rw [hh _ hw.1 hw.2,rw']; rfl
  have ho : ∀ u ∉ ({x,a,b,z,w,y} : Finset R), s u = !r u := by
    intro u hu
    exact hh u (by rintro rfl; simp at hu) (by rintro rfl; simp at hu)
  have t := patch3 sx sa sb sz sw sy ⟨hb.1.symm,hw.1.symm,bw,az,ha.2,hz.2⟩
  have u := patch3 rx rb rz rw' ra ry ⟨hz.1.symm,ha.1.symm,az.symm,bw,hb.2,hw.2⟩
  have v := patch3 rx ry ra rb rz rw' ⟨ha.1.symm,hz.1.symm,az,hb.2.symm,hw.2.symm,bw⟩
  rw [show ({x,b,z,w,a,y} : Finset R) = {x,a,b,z,w,y} by
    ext; simp only [mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at u
  rw [show ({x,y,a,b,z,w} : Finset R) = {x,a,b,z,w,y} by
    ext; simp only [mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at v
  rw [he]
  constructor
  · convert complete_pair hr ho u t using 1
    unfold fork
    rw [back a y, back w y, back z w]
    abel
  · convert complete_pair hr ho v t using 1
    unfold fork bend
    rw [back x y, back w y, back z w]
    abel

private theorem split_strip (d : single p q x y)
    (ha : mixed x y a) (hb : mixed x y b) (hz : mixed x y z) (hw : mixed x y w)
    (hab : p a ≠ p b) (hbz : p b = p z) (hzw : p z ≠ p w) (aw : a ≠ w) (bz : b ≠ z) :
    bend x z a b - fork y z b w ∈ choices p + choices q := by
  obtain ⟨r,s,⟨hr,_,rx,sx,ry,sy,hh⟩,ra,he,heq⟩ := orient d ha
  have rb : r b = false := Bool.eq_false_iff.mpr
    (fun t => hab ((heq a b ha hb).mp (ra.trans t.symm)))
  have rz : r z = false := ((heq b z hb hz).mpr hbz).symm.trans rb
  have rw' : r w = true := by
    have hn := (heq z w hz hw).not.mpr hzw
    cases v : r w
    · exact (hn (rz.trans v.symm)).elim
    · rfl
  have sa : s a = false := by rw [hh _ ha.1 ha.2,ra]; rfl
  have sb : s b = true := by rw [hh _ hb.1 hb.2,rb]; rfl
  have sz : s z = true := by rw [hh _ hz.1 hz.2,rz]; rfl
  have sw : s w = false := by rw [hh _ hw.1 hw.2,rw']; rfl
  have ho : ∀ u ∉ ({x,a,z,w,b,y} : Finset R), s u = !r u := by
    intro u hu
    exact hh u (by rintro rfl; simp at hu) (by rintro rfl; simp at hu)
  have t := patch3 sx sa sz sw sb sy ⟨hz.1.symm,hb.1.symm,bz.symm,aw,ha.2,hw.2⟩
  have u := patch3 rx rz ra rb rw' ry ⟨ha.1.symm,hw.1.symm,aw,bz.symm,hz.2,hb.2⟩
  rw [show ({x,z,a,b,w,y} : Finset R) = {x,a,z,w,b,y} by
    ext; simp only [mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at u
  rw [he]
  convert complete_pair hr ho u t using 1
  unfold bend fork
  rw [back b y, back w y, back z w]
  abel

end Strips

/-! ### Chaining

For a chain from x to z the two families of possible auxiliary labels
are an undirected graph (fork) and a directed graph (bend). Only indegrees
are needed for the second one. We maintain the same lower bound at every
length, by recycling a blocked choice as the first internal vertex.
-/

private def many (k : ℕ) (P : R → Prop) : Prop :=
  ∃ s : Finset R, k ≤ s.card ∧ ∀ b ∈ s, P b

private def rich (k : ℕ) (x z : R) (C : Set (R → R → ℤ)) : Prop :=
  twice x z ∈ C ∧
  (∀ a, mixed x z a → many k (fun b => mixed x z b ∧ b ≠ a ∧ fork x z a b ∈ C)) ∧
  ∀ b, mixed x z b → many k (fun a => mixed x z a ∧ a ≠ b ∧ bend x z a b ∈ C)

section Rich

variable {k : ℕ} {P Q : R → Prop} {p q : R → Bool} {x y z a b w : R}
  {C : Set (R → R → ℤ)}

omit [DecidableEq R] in
private theorem enough (h : many k P) (f : ∀ u, P u → Q u) : many k Q := by
  obtain ⟨s,hs,e⟩ := h
  exact ⟨s,hs,fun u hu => f u (e u hu)⟩

private theorem exchange (h : many k P) (t y : R) (hy : ¬ P y)
    (ht : P t → Q y) (ho : ∀ a, P a → a ≠ t → Q a) : many k Q := by
  obtain ⟨s,hs,e⟩ := h
  refine ⟨s.image (Equiv.swap t y),by rwa [card_image_of_injective _ (Equiv.swap t y).injective],?_⟩
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  have hh := e u hu
  by_cases eq : u = t
  · subst u
    rw [Equiv.swap_apply_left]
    exact ht hh
  have ne : u ≠ y := by rintro rfl; exact hy hh
  rw [Equiv.swap_apply_of_ne_of_ne eq ne]
  exact ho _ hh eq

omit [DecidableEq R] in
private theorem combine {A B : Set (R → R → ℤ)} {f g : R → R → ℤ}
    (h : f - g ∈ A) (k' : g ∈ B) : f ∈ A + B :=
  Set.mem_add.mpr ⟨_,h,_,k',sub_add_cancel _ _⟩

variable [Fintype R]

private theorem meet (hc : Fintype.card R = 2*k+2) (d : y ≠ z) (ha : mixed y z a)
    (h : many k P) (g : many k Q)
    (m : ∀ u, P u → mixed y z u ∧ u ≠ a) (n : ∀ u, Q u → mixed y z u ∧ u ≠ a) :
    ∃ u, P u ∧ Q u := by
  obtain ⟨s,hs,es⟩ := h
  obtain ⟨t,ht,et⟩ := g
  by_contra! hh
  have hd : Disjoint s t := disjoint_left.mpr fun u hu hv => hh u (es _ hu) (et _ hv)
  have dis : Disjoint (s ∪ t) {y,z,a} := by
    apply disjoint_left.mpr
    intro u hu
    have e : mixed y z u ∧ u ≠ a := (mem_union.mp hu).elim
      (fun h' => m _ (es _ h')) (fun h' => n _ (et _ h'))
    simp [e.1.1,e.1.2,e.2]
  have hcard := card_le_univ ((s ∪ t) ∪ {y,z,a})
  have h3 : ({y,z,a} : Finset R).card = 3 := by
    simp [d,ha.1.symm,ha.2.symm]
  rw [card_union_of_disjoint dis, card_union_of_disjoint hd, h3, hc] at hcard
  omega

private theorem supply (hc : Fintype.card R = 2*k+2) (d : single p q x y) (a : R) :
    many k (fun u => mixed x y u ∧ p a ≠ p u) := by
  let s := univ.filter (fun u => p a ≠ p u)
  have hcard : s.card = k + 1 := by
    have h := (valid_iff p).mp d.1
    have h' := card_filter_add_card_filter_not (s := univ) (fun i => p i = true)
    rw [card_univ] at h'
    unfold s
    cases p a with
    | true =>
      simp only [ne_eq, eq_comm (a := true)]
      omega
    | false =>
      simp only [ne_eq, eq_comm (a := false), Bool.not_eq_false]
      omega
  obtain ⟨_,_,hx,_,hy,_⟩ := d
  refine ⟨(s.erase x).erase y,?_,?_⟩
  · by_cases h : x ∈ s
    · have ny : y ∉ s := by
        have := (mem_filter.mp h).2
        intro g
        have := (mem_filter.mp g).2
        grind
      rw [erase_eq_of_notMem (fun e => ny (mem_of_mem_erase e)),card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      by_cases h' : y ∈ s
      · rw [card_erase_of_mem h']; omega
      · rw [erase_eq_of_notMem h']; omega
  · intro u hu
    obtain ⟨e,h⟩ := mem_erase.mp hu
    obtain ⟨e',h⟩ := mem_erase.mp h
    exact ⟨⟨e',e⟩,(mem_filter.mp h).2⟩

private theorem rich_one (hc : Fintype.card R = 2*k+2) (d : single p q x y) :
    rich k x y (choices p + choices q) := by
  refine ⟨direct d,fun a ha => enough (supply hc d a) ?_,fun b hb => enough (supply hc d b) ?_⟩
  · rintro b ⟨hb, h⟩
    exact ⟨hb,fun e => h (congrArg p e.symm),(two_hubs d ha hb h).1⟩
  · rintro a ⟨ha, h⟩
    exact ⟨ha,fun e => h (congrArg p e.symm),(two_hubs d ha hb h.symm).2⟩


private theorem linked (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (h : rich k y z C) :
    ∃ w, mixed x y w ∧ p z ≠ p w ∧ fork y z x w ∈ C := by
  have hx : mixed y z x := ⟨single_ne d,hz.1.symm⟩
  obtain ⟨w,⟨hw,hn⟩,_,_,he⟩ := meet hc hz.2.symm hx (supply hc d z) (h.2.1 x hx)
    (fun u hu => ⟨⟨hu.1.2,fun e => hu.2 (congrArg p e.symm)⟩,hu.1.1⟩)
    (fun _ hu => ⟨hu.1, hu.2.1⟩)
  exact ⟨w,hw,hn,he⟩

private theorem early (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (ha : mixed x z a) (hy : a ≠ y) (h : rich k y z C) :
    fork x z a y ∈ choices p + choices q + C := by
  have hyz : mixed y z a := ⟨hy,ha.2⟩
  have hs : many k (fun w => mixed y z w ∧ w ≠ a ∧
      (w = x ∨ mixed x y w ∧ p a ≠ p w)) := by
    apply exchange (supply hc d a) z x
    · exact fun e => e.1.1 rfl
    · exact fun _ => ⟨⟨single_ne d,hz.1.symm⟩,ha.1.symm,Or.inl rfl⟩
    · rintro u ⟨hu,hn⟩ hne
      exact ⟨⟨hu.2,hne⟩,fun e => hn (congrArg p e.symm),Or.inr ⟨hu,hn⟩⟩
  obtain ⟨w,⟨_,_,hw⟩,_,_,he⟩ := meet hc hz.2.symm hyz hs (h.2.2 a hyz)
    (fun _ hu => ⟨hu.1, hu.2.1⟩) (fun _ hu => ⟨hu.1, hu.2.1⟩)
  refine combine ?_ he
  rcases hw with rfl|⟨hw,hn⟩
  · convert direct d using 1
    unfold twice fork bend
    rw [back w y]
    abel
  · convert (two_hubs d (a := a) ⟨ha.1,hy⟩ hw hn).2 using 1
    unfold fork bend
    rw [back a w, back y w]
    abel

private theorem propagate (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (h : rich k y z C)
    (ha : mixed x y a) (hb : mixed x y b) (az : a ≠ z) (_bz : b ≠ z)
    (hab : p a ≠ p b) (haz : p a = p z) :
    fork x z a b ∈ choices p + choices q + C ∧ bend x z a b ∈ choices p + choices q + C := by
  constructor
  · have ha' : mixed y z a := ⟨ha.2,az⟩
    obtain ⟨w,⟨hw,hn⟩,_,_,he⟩ := meet hc hz.2.symm ha' (supply hc d z) (h.2.1 a ha')
      (fun _ hu => ⟨⟨hu.1.2,fun e => hu.2 (congrArg p e.symm)⟩,
        fun e => hu.2 (haz.symm.trans (congrArg p e.symm))⟩) (fun _ hu => ⟨hu.1,hu.2.1⟩)
    refine combine ?_ he
    by_cases bw : b = w
    · subst w
      convert (two_hubs d ha hb hab).1 using 1
      unfold fork
      rw [back y a, back y b]
      abel
    exact (long_strip d ha hb hz hw hab haz hn az bw).1
  · obtain ⟨w,hw,hn,he⟩ := linked hc d hz h
    refine combine ?_ he
    by_cases bw : b = w
    · subst w
      convert (two_hubs d ha hb hab).2 using 1
      unfold fork bend
      rw [back y x, back y b]
      abel
    exact (long_strip d ha hb hz hw hab haz hn az bw).2

private theorem fork_many (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (h : rich k y z C) (ha : mixed x z a) :
    many k (fun b => mixed x z b ∧ b ≠ a ∧ fork x z a b ∈ choices p + choices q + C) := by
  by_cases ay : a = y
  · subst a
    apply enough (supply hc d z)
    rintro b ⟨hb,hn⟩
    have hb' : mixed x z b := ⟨hb.1,fun e => hn (congrArg p e.symm)⟩
    exact ⟨hb',hb.2, (fork_swap x z b y) ▸ early hc d hz hb' hb.2 h⟩
  have hxy : mixed x y a := ⟨ha.1,ay⟩
  apply exchange (supply hc d a) z y
  · exact fun e => e.1.2 rfl
  · exact fun _ => ⟨⟨(single_ne d).symm,hz.2.symm⟩,Ne.symm ay,early hc d hz ha ay h⟩
  · rintro b ⟨hb,hn⟩ bz
    refine ⟨⟨hb.1,bz⟩,fun e => hn (congrArg p e.symm),?_⟩
    by_cases az : p a = p z
    · exact (propagate hc d hz h hxy hb ha.2 bz hn az).1
    have he : p b = p z := by revert hn az; cases p a <;> cases p b <;> cases p z <;> decide
    rw [fork_swap]
    exact (propagate hc d hz h hb hxy bz ha.2 hn.symm he).1

private theorem early_bend (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (hb : mixed x z b) (hy : b ≠ y) (h : rich k y z C) :
    bend x z y b ∈ choices p + choices q + C := by
  have ht : mixed y z b := ⟨hy,hb.2⟩
  have hs : many k (fun w => mixed y z w ∧ w ≠ b ∧
      (w = x ∨ mixed x y w ∧ p z ≠ p w)) := by
    apply exchange (supply hc d z) b x
    · exact fun e => e.1.1 rfl
    · exact fun _ => ⟨⟨single_ne d,hz.1.symm⟩,hb.1.symm,Or.inl rfl⟩
    · rintro u ⟨hu,hn⟩ hne
      exact ⟨⟨hu.2,fun e => hn (congrArg p e.symm)⟩,hne,Or.inr ⟨hu,hn⟩⟩
  obtain ⟨w,⟨_,_,hw⟩,_,_,he⟩ := meet hc hz.2.symm ht hs (h.2.1 b ht)
    (fun _ hu => ⟨hu.1, hu.2.1⟩) (fun _ hu => ⟨hu.1, hu.2.1⟩)
  refine combine ?_ he
  rcases hw with rfl|⟨hw,hn⟩
  · convert direct d using 1
    unfold twice fork bend
    rw [back w y]
    abel
  · convert (two_hubs d hz hw hn).2 using 1
    unfold fork bend
    rw [back w y, back z w]
    abel

private theorem bend_many (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (h : rich k y z C) (hb : mixed x z b) :
    many k (fun a => mixed x z a ∧ a ≠ b ∧ bend x z a b ∈ choices p + choices q + C) := by
  by_cases by' : b = y
  · subst b
    apply enough (supply hc d z)
    rintro a ⟨ha,hn⟩
    refine ⟨⟨ha.1,fun e => hn (congrArg p e.symm)⟩, ha.2, combine ?_ h.1⟩
    convert (two_hubs d ha hz hn.symm).1 using 1
    unfold fork bend twice
    rw [back y z]
    abel
  have hxy : mixed x y b := ⟨hb.1,by'⟩
  have cheap : mixed x z y ∧ y ≠ b ∧ bend x z y b ∈ choices p + choices q + C :=
    ⟨⟨(single_ne d).symm,hz.2.symm⟩,Ne.symm by',early_bend hc d hz hb by' h⟩
  by_cases bz : p b = p z
  · have hb' : mixed y z b := ⟨by',hb.2⟩
    obtain ⟨w,⟨hw,hn⟩,_,_,he⟩ := meet hc hz.2.symm hb' (supply hc d z) (h.2.1 b hb')
      (fun _ hu => ⟨⟨hu.1.2,fun e => hu.2 (congrArg p e.symm)⟩,
        fun e => hu.2 (bz.symm.trans (congrArg p e.symm))⟩) (fun _ hu => ⟨hu.1,hu.2.1⟩)
    apply exchange (supply hc d b) w y (fun e => e.1.2 rfl) (fun _ => cheap)
    rintro a ⟨ha,hba⟩ aw
    exact ⟨⟨ha.1,fun e => hba (bz.trans (congrArg p e.symm))⟩,
      fun e => hba (congrArg p e.symm), combine (split_strip d ha hxy hz hw
        hba.symm bz hn aw hb.2) he⟩
  · apply exchange (supply hc d b) z y (fun e => e.1.2 rfl) (fun _ => cheap)
    rintro a ⟨ha,hba⟩ az
    have he : p a = p z := by revert hba bz; cases p a <;> cases p b <;> cases p z <;> decide
    exact ⟨⟨ha.1,az⟩,fun e => hba (congrArg p e.symm),
      (propagate hc d hz h ha hxy az hb.2 hba.symm he).2⟩

private theorem rich_step (hc : Fintype.card R = 2*k+2) (d : single p q x y)
    (hz : mixed x y z) (h : rich k y z C) :
    rich k x z (choices p + choices q + C) := by
  refine ⟨?_,fun _ => fork_many hc d hz h,fun _ => bend_many hc d hz h⟩
  obtain ⟨w,hw,hn,he⟩ := linked hc d hz h
  refine combine ?_ he
  convert (two_hubs d hz hw hn).2 using 1
  unfold twice fork bend
  rw [back y x,back y w,back w z]
  abel

end Rich

/-! ### From surplus to deficit

Blocks can either be internally closed or realize a unit demand with
the two auxiliary families above. The path extraction uses only integer
charges. It needs neither a prior cycle partition nor a connectedness
assumption on the demand digraph.
-/

private def delta (x y t : R) : ℤ :=
  (if t = x then 2 else 0) - (if t = y then 2 else 0)

private theorem telescopes (x y z : R) : delta x y + delta y z = delta x z := by
  funext t
  simp only [Pi.add_apply,delta]
  abel

private theorem single_charge [Fintype R] {p q : R → Bool} {x y : R}
    (hd : single p q x y) : vec p + vec q = delta x y := by
  have ne := single_ne hd
  obtain ⟨_,_,px,qx,py,qy,ho⟩ := hd
  funext u
  by_cases hx : u = x
  · subst u
    simp [delta,vec,px,qx,sgn,ne]
  by_cases hy : u = y
  · subst u
    simp [delta,vec,py,qy,sgn,ne.symm]
  simp [delta,vec,hx,hy,ho _ hx hy,sgn_neg]

private def link (k : ℕ) (x y : R) (V : Set (R → R → ℤ)) :=
  rich k x y V ∧ ∀ z C, mixed x y z → rich k y z C → rich k x z (V + C)

private inductive Routed (k : ℕ) : Multiset (R → Bool) → Prop
  | closed {S} : charge S = 0 → 0 ∈ flows S → Routed k S
  | add {A S} {x y : R} : x ≠ y → charge A = delta x y → link k x y (flows A) →
      Routed k S → Routed k (A + S)

section Routing

variable {k : ℕ} {S T : Multiset (R → Bool)} {x y z : R}

private theorem Routed.join (h : Routed k S) (g : Routed k T) : Routed k (S + T) := by
  induction h generalizing T with
  | closed hz hw =>
    rename_i U
    induction g with
    | closed hq hv => exact .closed (by rw [charge_add,hz,hq,zero_add]) (merge hw hv)
    | add hn hq hr _ ih =>
      rw [add_left_comm]
      exact .add hn hq hr ih
  | add hn hq hr _ ih =>
    rw [add_assoc]
    exact .add hn hq hr (ih g)

private theorem Routed.even (h : Routed k S) (t : R) : Even (charge S t) := by
  induction h with
  | closed h _ => simp [h]
  | add _ h _ _ ih =>
    rw [charge_add,h,Pi.add_apply]
    apply Even.add _ ih
    unfold delta
    split <;> split <;> decide

private theorem start (h : Routed k S) (hp : 0 < charge S x) :
    ∃ A T y, S = A + T ∧ Routed k T ∧ x ≠ y ∧ charge A = delta x y ∧ link k x y (flows A) := by
  induction h with
  | closed hz _ => simp [hz] at hp
  | @add A S a b ne ha hr hs ih =>
    by_cases e : x = a
    · subst a
      exact ⟨A,S,b,rfl,hs,ne,ha,hr⟩
    have hpos : 0 < charge S x := by
      rw [charge_add,ha,Pi.add_apply,delta,if_neg e] at hp
      split at hp <;> omega
    obtain ⟨B,T,y,eq,ht,hy,hb,he⟩ := ih hpos
    exact ⟨B,A+T,y,by rw [eq,add_left_comm],.add ne ha hr ht,hy,hb,he⟩

end Routing

section Routing

variable {k : ℕ} {S T : Multiset (R → Bool)} {x y z : R}

omit [DecidableEq R] in
private theorem drop_size (S T : Multiset (R → Bool)) (x : R)
    (hp : 0 < charge S x) : T.card < (S + T).card := by
  have hn : S ≠ 0 := by rintro rfl; simp at hp
  rw [Multiset.card_add]
  exact Nat.lt_add_of_pos_left (Multiset.card_pos.mpr hn)

/-- The remaining columns form another routed table. Strictly positive
charge at the initial label is at least two, so that label cannot be
the new deficit after removing just one block. -/
private theorem route (h : Routed k S) (hp : 0 < charge S x) :
    ∃ A T z, S = A + T ∧ Routed k T ∧ charge S z < 0 ∧
      charge A = delta x z ∧ rich k x z (flows A) := by
  induction S using WellFounded.induction (measure Multiset.card).wf generalizing x with
  | h S ih =>
    obtain ⟨A,T,y,rfl,ht,ne,ha,hr⟩ := start h hp
    by_cases hy : charge (A+T) y < 0
    · exact ⟨A,T,y,rfl,ht,hy,ha,hr.1⟩
    have hpos : 0 < charge T y := by
      simp [ha,delta,ne.symm] at hy
      omega
    have hax : 0 < charge A x := by simp [ha,delta,ne]
    obtain ⟨B,U,z,hT,hu,hz,hb,he⟩ := ih T (drop_size _ T _ hax) ht hpos
    have hzx : z ≠ x := by
      rintro rfl
      obtain ⟨t,h2⟩ := h.even z
      simp only [charge_add,ha,Pi.add_apply,delta,ne,↓reduceIte] at h2 hp
      omega
    have hzy : z ≠ y := by rintro rfl; omega
    refine ⟨A+B,U,z,by rw [hT,add_assoc],hu,?_,?_,?_⟩
    · simpa [ha,delta,hzx,hzy] using hz
    · rw [charge_add,ha,hb,telescopes]
    · rw [flows_add]
      exact hr.2 _ _ ⟨hzx,hzy⟩ he

private theorem Routed.balanced (h : Routed k S) (hz : charge S = 0) : 0 ∈ flows S := by
  induction S using WellFounded.induction (measure Multiset.card).wf with
  | h S ih =>
    cases h with
    | closed _ hw => exact hw
    | @add A T x y hn ha hr ht =>
      have hax : 0 < charge A x := by simp [ha,delta,hn]
      have hpy : 0 < charge T y := by
        have hh := congrFun hz y
        simp [ha,delta,hn.symm] at hh
        omega
      obtain ⟨B,U,z,rfl,hu,hz',hb,he⟩ := route ht hpy
      have hzx : z = x := by
        by_contra hne
        have hh := congrFun hz z
        rw [charge_add,ha,Pi.add_apply,delta,if_neg hne,Pi.zero_apply] at hh
        split at hh <;> omega
      subst z
      rw [← add_assoc] at hz ⊢
      have h0 : charge (A+B) = 0 := by
        rw [charge_add,ha,hb,telescopes]
        funext t
        simp [delta]
      rw [charge_add,h0,zero_add] at hz
      apply merge
      · rw [flows_add]
        refine Set.mem_add.mpr ⟨_,hr.1.1,_,he.1,?_⟩
        unfold twice
        rw [back x y]
        abel
      · apply ih U _ hu hz
        change U.card < (A+(B+U)).card
        have hlt := drop_size A (B+U) x hax
        rw [Multiset.card_add B U] at hlt
        omega


variable [Fintype R]

private theorem total_zero (h : Routed k S) : ∑ x, charge S x = 0 := by
  induction h with
  | closed hz _ => simp [hz]
  | add _ ha _ _ ih =>
    simp only [charge_add, ha, Pi.add_apply, sum_add_distrib, ih, add_zero,
      delta, sum_sub_distrib]
    simp

private def boundary (S : Multiset (R → Bool)) := univ.filter (fun x => charge S x ≠ 0)

private theorem end_patch (h : Routed k S) (p : R → Bool)
    (hs : ∀ t, charge S t ≠ 0 → charge S t = -(vec p t + vec p t)) :
    ∃ v, patch p (boundary S) v ∧ -(v+v) ∈ flows S := by
  induction S using WellFounded.induction (measure Multiset.card).wf with
  | h S ih =>
    by_cases he : charge S = 0
    · have hh := h.balanced he
      exact ⟨0,by simpa [boundary,he] using patch_empty p,by simpa using hh⟩
    obtain ⟨x,hx⟩ : ∃ x, 0 < charge S x := by
      by_contra! hn
      apply he
      funext u
      exact (sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp (total_zero h) u (mem_univ u)
    obtain ⟨A,T,z,rfl,ht,hz,ha,hr⟩ := route h hx
    have hx' := hs x hx.ne'
    have hz' := hs z hz.ne
    have px : p x = false := by
      unfold vec sgn at hx'
      split at hx'
      · omega
      · exact Bool.eq_false_iff.mpr (by assumption)
    have pz : p z = true := by
      unfold vec sgn at hz'
      split at hz'
      · assumption
      · omega
    have ne : x ≠ z := by rintro rfl; omega
    have hax : 0 < charge A x := by simp [ha,delta,ne]
    have tx : charge T x = 0 := by
      simp [ha,delta,vec,sgn,px,ne] at hx'
      omega
    have tz : charge T z = 0 := by
      simp [ha,delta,vec,sgn,pz,ne.symm] at hz'
      omega
    have ht' (u) (he : u ≠ x) (hg : u ≠ z) :
        charge (A + T) u = charge T u := by simp [ha,delta,he,hg]
    have hsmall : ∀ u, charge T u ≠ 0 → charge T u = -(vec p u + vec p u) := by
      intro u hu
      have eq := ht' u (fun e => hu (e ▸ tx)) (fun e => hu (e ▸ tz))
      rw [← eq] at hu ⊢
      exact hs _ hu
    obtain ⟨v,hv,hw⟩ := ih T (drop_size _ T _ hax) ht hsmall
    have eq : boundary (A+T) = insert z (insert x (boundary T)) := by
      ext u
      by_cases ex : u = x
      · subst u; simp [boundary,hx.ne',-charge_add]
      by_cases ez : u = z
      · subst u; simp [boundary,hz.ne,-charge_add]
      simp [boundary,ex,ez,ht' _ ex ez,-charge_add]
    rw [eq,flows_add]
    refine ⟨_,patch_extend pz px (by simp [boundary,tz]) (by simp [boundary,tx]) hv,
      Set.mem_add.mpr ⟨_,hr.1,_,hw,?_⟩⟩
    unfold twice
    rw [back x z]
    abel

/-- No restriction at all is imposed on the overlap of p and q. The
remaining chains with nonzero total charge prescribe their partners. -/
private theorem exception {p q : R → Bool} (hp : valid p)
    (h : Routed k S) (hz : charge (p ::ₘ q ::ₘ S) = 0) :
    0 ∈ flows (p ::ₘ q ::ₘ S) := by
  have t (x : R) : sgn (p x) + (sgn (q x) + charge S x) = 0 := by
    rw [charge_cons,charge_cons] at hz
    exact congrFun hz x
  have eq (x : R) (hx : charge S x ≠ 0) : q x = p x := by
    have hh := t x
    unfold sgn at hh
    cases e : p x <;> cases f : q x <;> simp [e,f] at hh ⊢ <;> omega
  have opp (x : R) (hx : x ∉ boundary S) : q x = !p x := by
    have hh := t x
    simp [boundary] at hx
    rw [hx,add_zero] at hh
    revert hh
    cases p x <;> cases q x <;> decide
  obtain ⟨v,hv,hw⟩ := end_patch h p (by
    intro u hu
    have ht := t u
    rw [eq u hu] at ht
    unfold vec
    omega)
  have hq : patch q (boundary S) v := by
    obtain ⟨f,hf,ef⟩ := hv
    have ee (x) (hx : x ∈ boundary S) := eq x (mem_filter.mp hx).2
    refine ⟨f,fun x hx => ⟨(hf _ hx).1,(hf _ hx).2.1,?_⟩,?_⟩
    · rw [ee _ (hf _ hx).1, ee _ hx, (hf _ hx).2.2]
    · intro x y
      rw [← ef]
      by_cases hx : x ∈ boundary S
      · simp [net,hx,vec,ee _ hx]
      · simp [hx]
  rw [flows_cons,flows_cons,← add_assoc]
  exact Set.mem_add.mpr ⟨_,complete_pair hp opp hv hq,_,hw,add_neg_cancel _⟩

end Routing

section Criteria

variable [Fintype R] {k : ℕ}

private theorem routed_pair (hc : Fintype.card R = 2*k+2) {p q : R → Bool}
    (hp : valid p) (hq : valid q) (h : (common p q true).card ≤ 1) :
    Routed k (p ::ₘ q ::ₘ 0) := by
  have eq (c : Bool) : (common p q c).card = (common p q true).card := by
    have h1 := common_card hp hq c
    have h2 := common_card hp hq true
    omega
  by_cases h0 : (common p q true).card = 0
  · have hz := no_agreement (fun c => (eq c).trans h0)
    exact .closed (by simp only [charge_cons, charge_nil, add_zero,hz])
      (drop_pair hp hz (by simp))
  have h1 : (common p q true).card = 1 := by omega
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  obtain ⟨y,hy⟩ := card_eq_one.mp ((eq false).trans h1)
  have hx' := (mem_filter.mp (show x ∈ common p q true by simp [hx])).2
  have hy' := (mem_filter.mp (show y ∈ common p q false by simp [hy])).2
  have d : single p q x y := by
    refine ⟨hp,hq,hx'.1,hx'.2,hy'.1,hy'.2,?_⟩
    intro u hux huy
    have t : ¬ (p u = true ∧ q u = true) := fun e =>
      hux (mem_singleton.mp (hx ▸ (show u ∈ common p q true from
        mem_filter.mpr ⟨mem_univ _,e⟩)))
    have f : ¬ (p u = false ∧ q u = false) := fun e =>
      huy (mem_singleton.mp (hy ▸ (show u ∈ common p q false from
        mem_filter.mpr ⟨mem_univ _,e⟩)))
    revert t f
    cases p u <;> cases q u <;> decide
  rw [← add_zero (p ::ₘ q ::ₘ (0 : Multiset (R → Bool)))]
  refine .add (single_ne d) ?_ ?_ (.closed charge_nil (by simp))
  · simpa only [charge_cons,charge_nil,add_zero] using single_charge d
  · simp only [flows_cons,flows_nil,add_zero]
    exact ⟨rich_one hc d,fun _ _ => rich_step hc d⟩

omit [Fintype R] in
private theorem routed_sum (B : I → Multiset (R → Bool)) (s : Finset I)
    (h : ∀ i ∈ s, Routed k (B i)) : Routed k (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .closed charge_nil (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).join (ih fun j hj => h j (mem_insert_of_mem hj))

omit [Fintype R] [DecidableEq R] in
private theorem tab_pairs {J : Type} [Fintype I] [Fintype J] (A : I → R → Bool)
    (e : (J ⊕ J) ≃ I) : tab A = ∑ i : J, (A (e (.inl i)) ::ₘ A (e (.inr i)) ::ₘ 0) := by
  have eq : tab A = ∑ i, ({A i} : Multiset (R → Bool)) := by
    rw [tab, ← Multiset.sum_map_singleton (univ.val.map A), Multiset.map_map]
    rfl
  rw [eq, ← e.sum_comp, Fintype.sum_sum_type, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by simp)

/-- In a pairing of the columns one pair may be arbitrary. Every other
pair has at most one common positive entry. -/
private theorem one_free {J : Type} [Fintype I] [Fintype J]
    (hc : Fintype.card R = 2*k+2) (A : I → R → Bool)
    (hg : good (tab A)) (hz : charge (tab A) = 0) (e : (J ⊕ J) ≃ I)
    (r : J) (hh : ∀ j, j ≠ r → (common (A (e (.inl j))) (A (e (.inr j))) true).card ≤ 1) :
    0 ∈ flows (tab A) := by
  classical
  have hv (i : I) : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  let B := fun i => (A (e (.inl i)) ::ₘ A (e (.inr i)) ::ₘ (0 : Multiset (R → Bool)))
  have h := routed_sum (k := k) B (univ.erase r)
    (fun i hi => routed_pair hc (hv _) (hv _) (hh i (mem_erase.mp hi).1))
  have eq : tab A = A (e (.inl r)) ::ₘ A (e (.inr r)) ::ₘ ∑ i ∈ univ.erase r, B i := by
    rw [tab_pairs A e, ← add_sum_erase _ B (mem_univ r)]
    simp [B]
  rw [eq] at hz ⊢
  exact exception (hv _) h hz

end Criteria

/-- Single-demand chains with one unrestricted pair, in the exact
matching language of the parent problem. -/
theorem one_exceptional_pair {m n : ℕ} (hm : 0 < m) (hem : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    (e : (Fin (n/2) ⊕ Fin (n/2)) ≃ Fin n) (r : Fin (n/2))
    (hp : ∀ i, i ≠ r →
      (univ.filter (fun x => A (e (.inl i)) x = true ∧ A (e (.inr i)) x = true)).card ≤ 1) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have h : Fintype.card (Fin m) = 2 * (m/2-1) + 2 := by
    rw [Fintype.card_fin]
    obtain ⟨u,hu⟩ := hem
    omega
  exact (flows_iff _).mp (one_free h A ((good_iff _).mpr (by simpa using hc))
    ((charge_iff _).mpr (by simpa using hr)) e r hp)

end LinkProofs

/-! ### Mixed supplies on triangle trees

The argument only uses the incidence data of the doubled tree. In
particular it also allows different polygons to use the same row pair.
A node has to receive one label, simultaneously usable at its incident
pairs, distinct from earlier labels at each of those pairs.
-/

section Palette

variable {J N : Type} [DecidableEq J] [DecidableEq N] [DecidableEq R]
  {p q : J → R → Bool} {U : N → Finset J} {c c' : N → J → Bool}
  {s t : Finset N} {L : N → R}

private def suitable (p q : J → R → Bool) (j : J) (b : Bool) (x : R) : Prop :=
  p j x = b ∧ q j x = !b

private def labelled (p q : J → R → Bool) (U : N → Finset J)
    (c : N → J → Bool) (s : Finset N) (L : N → R) : Prop :=
  (∀ i ∈ s, ∀ j ∈ U i, suitable p q j (c i j) (L i)) ∧
  ∀ i ∈ s, ∀ a ∈ s, ∀ j ∈ U i, j ∈ U a → L i = L a → i = a

omit [DecidableEq J] [DecidableEq R] [DecidableEq N] in
private theorem labelled.change (h : labelled p q U c s L)
    (he : ∀ i ∈ s, ∀ j ∈ U i, c' i j = c i j) : labelled p q U c' s L :=
  ⟨fun i hi j hj => by rw [he i hi j hj]; exact h.1 i hi j hj,h.2⟩

omit [DecidableEq J] [DecidableEq R] in
private theorem labelled.more (h : labelled p q U c s L) {a : N} {x : R} (ha : a ∉ s)
    (hx : ∀ j ∈ U a, suitable p q j (c a j) x)
    (hn : ∀ i ∈ s, ∀ j ∈ U a, j ∈ U i → L i ≠ x) :
    labelled p q U c (insert a s) (Function.update L a x) := by
  have he (i : N) (hi : i ∈ s) : Function.update L a x i = L i :=
    Function.update_of_ne (by rintro rfl; exact ha hi) _ _
  constructor
  · intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi
    · rw [Function.update_self]; exact hx j hj
    · rw [he i hi]; exact h.1 _ hi _ hj
  · intro i hii b hbb j hj hj' e
    rcases mem_insert.mp hii with rfl|hi
    · rcases mem_insert.mp hbb with rfl|hb
      · rfl
      rw [Function.update_self,he _ hb] at e
      exact (hn _ hb _ hj hj' e.symm).elim
    rw [he _ hi] at e
    rcases mem_insert.mp hbb with rfl|hb
    · rw [Function.update_self] at e
      exact (hn _ hi _ hj' hj e).elim
    rw [he _ hb] at e
    exact h.2 _ hi _ hb _ hj hj' e

private def loadAt (U : N → Finset J) (s : Finset N) (j : J) :=
  s.filter (fun i => j ∈ U i)

private def needAt (U : N → Finset J) (s : Finset N) (c : N → J → Bool) (j : J) (b : Bool) :=
  s.filter (fun i => j ∈ U i ∧ c i j = b)

omit [DecidableEq J] [DecidableEq N] in
private theorem scarcity {V : Finset J} {m : ℕ} (W : J → Finset N) (L : N → R)
    (hm : ∀ j ∈ V, (W j).card ≤ m) :
    (V.biUnion (fun j => (W j).image L)).card ≤ V.card * m :=
  card_biUnion_le_card_mul _ _ _ (fun j hj => card_image_le.trans (hm j hj))

omit [DecidableEq R] [DecidableEq N] in
private theorem load_lt {j : J} {a : N} (hst : s ⊆ t) (hs : a ∉ s)
    (ht : a ∈ t) (hj : j ∈ U a) :
    (loadAt U s j).card < (loadAt U t j).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (filter_subset_filter _ hst)).mpr ?_
  exact ⟨a,mem_filter.mpr ⟨ht,hj⟩,fun e => hs (mem_filter.mp e).1⟩

variable [Fintype R]

private def basket (p q : J → R → Bool) (S : Finset J) (c : J → Bool) : Finset R :=
  univ.filter (fun x => ∀ j ∈ S, p j x = c j ∧ q j x = !(c j))

private theorem connector {D : ℕ} {a : N} (h : labelled p q U c s L) (ha : a ∉ s)
    (hw : (U a).card ≤ 2) (cap : ∀ j b, (needAt U s c j b).card ≤ 8*D)
    (stock : 16*D < (basket p q (U a) (c a)).card) :
    ∃ M, labelled p q U c (insert a s) M := by
  let W := fun j => needAt U s c j (c a j)
  have hle := scarcity (V := U a) W L (m := 8*D) (fun j _ => cap _ _)
  have hlt : (U a).card * (8*D) ≤ 16*D := by
    have := Nat.mul_le_mul_right (8*D) hw
    omega
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (hle.trans hlt) stock)
  have hx' : ∀ j ∈ U a, suitable p q j (c a j) x := (mem_filter.mp hx).2
  refine ⟨_,h.more ha hx' ?_⟩
  intro i hi j hj hji e
  have he := (h.1 _ hi j hji).1
  rw [e,(hx' _ hj).1] at he
  exact hn (mem_biUnion.mpr ⟨j,hj,mem_image.mpr
    ⟨i,mem_filter.mpr ⟨hi,hji,he.symm⟩,e⟩⟩)


private def plain (p q : J → R → Bool) (j : J) : Finset R :=
  univ.filter (fun x => p j x = q j x)

omit [DecidableEq N] in
private theorem twins {D T : ℕ} {u v w : J} (hc : 0 < D)
    (cap : ∀ j ∈ ({u,v,w} : Finset J), (loadAt U s j).card < 6*D)
    (hpure : (plain p q w).card ≤ 2*T)
    (col : J → Bool) (stock : 18*D+2*T ≤ (basket p q {u,v} col).card) (L : N → R) :
    ∃ x y b, x ≠ y ∧
      ∀ z ∈ ({x,y} : Finset R),
        (∀ j ∈ ({u,v} : Finset J), suitable p q j (col j) z) ∧ suitable p q w b z ∧
        ∀ i ∈ s, ∀ j ∈ ({u,v,w} : Finset J), j ∈ U i → L i ≠ z := by
  let W : Finset J := {u,v,w}
  let used := W.biUnion (fun j => (loadAt U s j).image L)
  let ok := basket p q {u,v} col \ (plain p q w ∪ used)
  have hW : W.card ≤ 3 := by
    have h1 := card_insert_le u ({v,w} : Finset J)
    have h2 := card_insert_le v ({w} : Finset J)
    rw [card_singleton] at h2
    unfold W
    omega
  have hu : used.card ≤ 3 * (6*D-1) :=
    (scarcity (V := W) (loadAt U s) L (m := 6*D-1) (fun j hj =>
      Nat.le_sub_one_of_lt (cap _ hj))).trans (Nat.mul_le_mul_right _ hW)
  have h3 : 2 < ok.card := by
    have h1 := le_card_sdiff (plain p q w ∪ used) (basket p q {u,v} col)
    have h2 := card_union_le (plain p q w) used
    unfold ok
    omega
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := p w) (t := univ) (s := ok) (by simpa using h3) (fun _ _ => mem_univ _)
  refine ⟨x,y,p w x,hne,?_⟩
  intro z hz
  have h : z ∈ ok ∧ p w z = p w x := by
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,rfl⟩
    · exact ⟨hy,he.symm⟩
  obtain ⟨hm,hout⟩ := mem_sdiff.mp h.1
  refine ⟨(mem_filter.mp hm).2,⟨h.2,?_⟩,?_⟩
  · have ne : p w z ≠ q w z := fun e => hout (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,e⟩))
    rw [← h.2]
    revert ne
    cases p w z <;> cases q w z <;> decide
  · intro i hi j hj hj' e
    exact hout (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨hi,hj'⟩,e⟩⟩))

omit [DecidableEq J] [Fintype R] in
private theorem labelled.twice {a b : N} {x y : R}
    (h : labelled p q U c s L) (ha : a ∉ s) (hb : b ∉ s) (hab : a ≠ b)
    (hn : x ≠ y) (he : U a = U b)
    (hx : ∀ j ∈ U a, suitable p q j (c a j) x)
    (hy : ∀ j ∈ U b, suitable p q j (c b j) y)
    (hfree : ∀ z ∈ ({x,y} : Finset R), ∀ i ∈ s, ∀ j ∈ U a, j ∈ U i → L i ≠ z) :
    ∃ M, labelled p q U c (insert b (insert a s)) M := by
  have h' := h.more ha hx (hfree x (by simp))
  refine ⟨_, h'.more (by simp [Ne.symm hab,hb]) hy ?_⟩
  intro i hii j hj hji
  rcases mem_insert.mp hii with rfl|hi
  · rw [Function.update_self]; exact hn
  rw [Function.update_of_ne (show i ≠ a by rintro rfl; exact ha hi)]
  exact hfree y (by simp) i hi j (he.symm ▸ hj) hji


variable {t₀ : ℕ}

private def forest (e : (Fin t₀ × Bool) ↪ N) (d : Finset (Fin t₀)) :=
  d.biUnion (fun i => {e (i,false),e (i,true)})

private theorem forest_mem {e : (Fin t₀ × Bool) ↪ N} {a : N} {d : Finset (Fin t₀)} :
    a ∈ forest e d ↔ ∃ i ∈ d, ∃ b, a = e (i,b) := by
  simp [forest,Bool.exists_bool]

private theorem forest_insert (e : (Fin t₀ × Bool) ↪ N) (d : Finset (Fin t₀)) (a : Fin t₀) :
    forest e (insert a d) = insert (e (a,true)) (insert (e (a,false)) (forest e d)) := by
  ext x
  simp only [forest_mem,mem_insert,or_and_right,exists_or]
  simp [Bool.exists_bool,or_left_comm,or_assoc]

private def growth (p q : J → R → Bool) (U : N → Finset J)
    (C : (ℕ → Bool) → N → J → Bool) (e : (Fin t₀ × Bool) ↪ N)
    (D T : ℕ) (a : Fin t₀) : Prop :=
  ∃ u v w, (∀ b, U (e (a,b)) = {u,v,w}) ∧ (plain p q w).card ≤ 2*T ∧
    ∀ σ, ∃ col : J → Bool, 18*D+2*T ≤ (basket p q {u,v} col).card ∧
      ∀ sign, ∃ τ, (∀ i < a, ∀ b, ∀ j ∈ U (e (i,b)), C τ (e (i,b)) j = C σ (e (i,b)) j) ∧
        (∀ b, ∀ j ∈ ({u,v} : Finset J), C τ (e (a,b)) j = col j) ∧
        (∀ b, C τ (e (a,b)) w = sign)

private theorem label_triangles [Nonempty R] {e : (Fin t₀ × Bool) ↪ N} {D T : ℕ}
    {C : (ℕ → Bool) → N → J → Bool}
    (hd : 0 < D)
    (hcap : ∀ j, (loadAt U (forest e univ) j).card ≤ 6*D)
    (hg : ∀ a, growth p q U C e D T a) (d : Finset (Fin t₀)) :
    ∃ σ L, labelled p q U (C σ) (forest e d) L := by
  induction d using Finset.induction_on_max with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty R›
    exact ⟨fun _ => false,fun _ => x,by simp [forest,labelled]⟩
  | insert a d smaller ih =>
    obtain ⟨σ,L,h⟩ := ih
    obtain ⟨u,v,w,he,hp,hg'⟩ := hg a
    obtain ⟨col,hcol,hnew⟩ := hg' σ
    have fresh (b) : e (a,b) ∉ forest e d := by
      intro hm
      obtain ⟨i,hi,c,eq⟩ := forest_mem.mp hm
      have hne : a = i := (Prod.mk.inj (e.injective eq)).1
      exact (smaller _ hi).ne hne.symm
    have hlt (j) (hj : j ∈ ({u,v,w} : Finset J)) : (loadAt U (forest e d) j).card < 6*D := by
      apply lt_of_lt_of_le _ (hcap j)
      apply load_lt _ (fresh false)
      · exact forest_mem.mpr ⟨a,mem_univ _,false,rfl⟩
      · rw [he]; exact hj
      · intro x hx
        obtain ⟨i,_,b,rfl⟩ := forest_mem.mp hx
        exact forest_mem.mpr ⟨i,mem_univ _,b,rfl⟩
    obtain ⟨x,y,sign,hxy,test⟩ := twins hd hlt hp col hcol L
    obtain ⟨τ,hτ,hleft,hright⟩ := hnew sign
    have hh : labelled p q U (C τ) (forest e d) L := by
      apply h.change
      intro n hn j hj
      obtain ⟨i,hi,b,rfl⟩ := forest_mem.mp hn
      exact hτ i (smaller _ hi) b j hj
    have fit (z) (hz : z ∈ ({x,y} : Finset R)) (b) (j) (hj : j ∈ U (e (a,b))) :
        suitable p q j (C τ (e (a,b)) j) z := by
      rw [he] at hj
      by_cases ej : j = w
      · subst j; rw [hright]; exact (test _ hz).2.1
      have hm : j ∈ ({u,v} : Finset J) := by simpa [ej] using hj
      rw [hleft b j hm]
      exact (test _ hz).1 j hm
    rw [forest_insert]
    refine ⟨τ,hh.twice (fresh false) (fresh true) (fun heq =>
      Bool.false_ne_true (Prod.mk.inj (e.injective heq)).2) hxy (by rw [he,he])
      (fit x (by simp) false) (fit y (by simp) true) ?_⟩
    intro z hz i hi j hj
    rw [he] at hj
    exact (test _ hz).2.2 i hi j hj

private theorem finish_labelling [Fintype N] {D : ℕ} (h : labelled p q U c s L)
    (hc : ∀ j b, (needAt U univ c j b).card ≤ 8*D)
    (hconn : ∀ a ∉ s, (U a).card ≤ 2 ∧ 16*D < (basket p q (U a) (c a)).card) :
    ∃ M, labelled p q U c univ M := by
  suffices ∀ v : Finset N, Disjoint v s → ∃ M, labelled p q U c (v ∪ s) M by
    simpa only [union_comm sᶜ,union_compl] using this sᶜ disjoint_compl_left
  intro v
  induction v using Finset.induction_on with
  | empty => exact fun _ => ⟨L,by simpa using h⟩
  | @insert a v ha ih =>
    intro dis
    obtain ⟨hs,hv⟩ := disjoint_insert_left.mp dis
    obtain ⟨M,hm⟩ := ih hv
    rw [insert_union]
    refine connector hm (by simp [hs,ha]) (hconn a hs).1 ?_ (hconn a hs).2
    exact fun j b => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hc j b)

end Palette

/-! ### Identifying formal labels

One and the same identification is used on every formal flow. It is
injective on the support seen by each pair, not necessarily globally.
This is why the construction still works when demand cycles overlap.
-/

section Identification

variable {N J : Type} [DecidableEq N] [DecidableEq R] [Fintype N]

private def pushFlow (τ : N → R) : (N → N → ℤ) →+ (R → R → ℤ) where
  toFun v x y := ∑ a, ∑ b, if τ a = x ∧ τ b = y then v a b else 0
  map_zero' := by ext; simp
  map_add' v w := by
    ext x y
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    split <;> simp

private theorem push_patch {p : R → Bool} {p' : N → Bool} {s : Finset N} {v : N → N → ℤ}
    (τ : N → R) (hi : Set.InjOn τ ↑s) (hp : ∀ a ∈ s, p (τ a) = p' a)
    (hv : patch p' s v) : patch p (s.image τ) (pushFlow τ v) := by
  classical
  obtain ⟨f,hf,he⟩ := hv
  have back' (x : R) (hx : x ∈ s.image τ) : ∃ a ∈ s, τ a = x := mem_image.mp hx
  let g := fun x => if h : x ∈ s.image τ then τ (f (back' x h).choose) else x
  have hit (a : N) (ha : a ∈ s) : g (τ a) = τ (f a) := by
    have h := mem_image_of_mem τ ha
    have hh := (back' _ h).choose_spec
    simp only [g,dif_pos h,hi hh.1 ha hh.2]
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hin,hpa⟩ := hf a ha
    rw [hit a ha,hit _ hm,hin,hp _ hm,hp _ ha,hpa]
    exact ⟨mem_image_of_mem τ hm,rfl,rfl⟩
  · intro x y
    change _ = ∑ a, ∑ b, if τ a = x ∧ τ b = y then v a b else 0
    have zero (a b) (hn : a ∉ s ∨ τ a ≠ x) :
        (if τ a = x ∧ τ b = y then v a b else (0:ℤ)) = 0 := by
      rcases hn with hn|hn
      · rw [← he]; simp [hn]
      · simp [hn]
    by_cases hx : x ∈ s.image τ
    · rw [if_pos hx]
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      rw [sum_eq_single a]
      · rw [sum_eq_single (f a)]
        · rw [← he]
          simp [ha,net,hit _ ha,vec,hp _ ha]
        · intro b _ hn
          rw [← he]
          simp [net,Ne.symm hn]
        · simp
      · intro b _ hba
        apply sum_eq_zero
        exact fun z _ => zero _ _ (or_iff_not_imp_left.mpr fun hb h =>
          hba (hi (not_not.mp hb) ha h))
      · simp
    · rw [if_neg hx]
      symm
      refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => zero _ _ ?_
      exact or_iff_not_imp_left.mpr fun ha heq =>
        hx (mem_image.mpr ⟨a,not_not.mp ha,heq⟩)

variable [DecidableEq J] [Fintype J] [Fintype R]

private def surface (p q : J → R → Bool) (U : N → Finset J) (j : J) : Finset (R ⊕ N) :=
  univ.filter (Sum.elim (fun x => decide (p j x = q j x)) (fun n => decide (j ∈ U n))
    · = true)

private def symbolic (p q : J → R → Bool) (U : N → Finset J) (c : N → J → Bool) : Prop :=
  ∃ v w : J → (R ⊕ N) → (R ⊕ N) → ℤ,
    (∀ j, patch (Sum.elim (p j) (fun i => c i j)) (surface p q U j) (v j) ∧
      patch (Sum.elim (q j) (fun i => !(c i j))) (surface p q U j) (w j)) ∧
      (∑ j, (v j + w j)) = 0

omit [Fintype J] [DecidableEq N] in
private theorem identify {p q : J → R → Bool} {U : N → Finset J}
    {c : N → J → Bool} {L : N → R} (h : labelled p q U c univ L) (j : J) :
    Set.InjOn (Sum.elim id L) ↑(surface p q U j) ∧
    (∀ a ∈ surface p q U j, p j (Sum.elim id L a) = Sum.elim (p j) (fun i => c i j) a) ∧
    (∀ a ∈ surface p q U j, q j (Sum.elim id L a) = Sum.elim (q j) (fun i => !(c i j)) a) ∧
      ∀ x ∉ (surface p q U j).image (Sum.elim id L), q j x = !p j x := by
  have hin (a : R) : Sum.inl a ∈ surface p q U j ↔ p j a = q j a := by simp [surface]
  have hout (i : N) : Sum.inr i ∈ surface p q U j ↔ j ∈ U i := by simp [surface]
  have ne (i : N) (hi : j ∈ U i) : p j (L i) ≠ q j (L i) := by
    obtain ⟨ha,hb⟩ := h.1 _ (mem_univ _) _ hi
    rw [ha,hb]
    cases c i j <;> decide
  refine ⟨?_,?_,?_,?_⟩
  · rintro (x|i) hx (y|b) hy he
    · exact congrArg Sum.inl (show x = y from he)
    · change x = L b at he
      subst x
      exact (ne b ((hout b).mp hy) ((hin _).mp hx)).elim
    · change L i = y at he
      subst y
      exact (ne i ((hout i).mp hx) ((hin _).mp hy)).elim
    · exact congrArg Sum.inr (h.2 _ (mem_univ _) _ (mem_univ _) j
        ((hout i).mp hx) ((hout b).mp hy) he)
  · rintro (x|i) hi
    · rfl
    · exact (h.1 _ (mem_univ _) j ((hout i).mp hi)).1
  · rintro (x|i) hi
    · rfl
    · exact (h.1 _ (mem_univ _) j ((hout i).mp hi)).2
  · intro x hx
    have hn : p j x ≠ q j x := fun e => hx (mem_image.mpr ⟨.inl x,(hin _).mpr e,rfl⟩)
    revert hn
    cases p j x <;> cases q j x <;> decide

private theorem lift_symbolic {p q : J → R → Bool} {U : N → Finset J}
    {c : N → J → Bool} {L : N → R} (hp : ∀ j, valid (p j))
    (h : labelled p q U c univ L) (hS : symbolic p q U c) :
    0 ∈ flows (∑ j, (p j ::ₘ q j ::ₘ 0)) := by
  obtain ⟨v,w,hw,hz⟩ := hS
  let τ := Sum.elim id L
  have hi (j : J) : pushFlow τ (v j + w j) ∈ flows (p j ::ₘ q j ::ₘ 0) := by
    obtain ⟨hin,hp',hq',ho⟩ := identify h j
    rw [flows_cons, flows_cons, flows_nil, add_zero, map_add]
    exact complete_pair (hp j) ho (push_patch τ hin hp' (hw j).1)
      (push_patch τ hin hq' (hw j).2)
  suffices ∀ s : Finset J, (∑ j ∈ s, pushFlow τ (v j + w j)) ∈
      flows (∑ j ∈ s, (p j ::ₘ q j ::ₘ 0)) by
    simpa only [← map_sum,hz,map_zero] using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    rw [sum_insert hs, sum_insert hs, flows_add]
    exact Set.mem_add.mpr ⟨_,hi i,_,ih,rfl⟩

end Identification

section Zigzag

variable {N J : Type} [DecidableEq J] [Fintype J] [DecidableEq N] [Fintype N]
  [Fintype R] [DecidableEq R] [Nonempty R]

/-- A supply condition for a doubly traversed tree. First assign a pair
of labels to each triangle in order, then the remaining nodes. The tree
is specified through its incidences and signs, so no embedding or planar
graph libraries are needed. -/
private theorem fill_tree {t₀ D T : ℕ} {p q : J → R → Bool}
    (U : N → Finset J) (C : (ℕ → Bool) → N → J → Bool) (e : (Fin t₀ × Bool) ↪ N)
    (hp : ∀ j, valid (p j)) (hd : 0 < D)
    (hcap : ∀ j, (loadAt U (forest e univ) j).card ≤ 6*D)
    (hg : ∀ a, growth p q U C e D T a)
    (hc : ∀ σ j b, (needAt U univ (C σ) j b).card ≤ 8*D)
    (hconn : ∀ σ, ∀ a ∉ forest e univ,
      (U a).card ≤ 2 ∧ 16*D < (basket p q (U a) (C σ a)).card)
    (hs : ∀ σ, symbolic p q U (C σ)) : 0 ∈ flows (∑ j, (p j ::ₘ q j ::ₘ 0)) := by
  obtain ⟨σ,L,hl⟩ := label_triangles hd hcap hg univ
  obtain ⟨M,hm⟩ := finish_labelling hl (hc σ) (hconn σ)
  exact lift_symbolic hp hm (hs σ)

/-- A node uses the chosen sign at its polygon vertex or its opposite.
The natural-number identifiers distinguish occurrences of the same pair
in different polygons. -/
private def signs (K : N → J → ℕ) (B : N → Bool) (σ : ℕ → Bool) (n : N) (j : J) :=
  if B n then !(σ (K n j)) else σ (K n j)

private def entry {t₀ : ℕ} (U : N → Finset J) (K : N → J → ℕ) (B : N → Bool)
    (e : (Fin t₀ × Bool) ↪ N) (a : Fin t₀) (u v w : J) : Prop :=
  let f := e (a,false)
  let g := e (a,true)
  let r := K f w
  U f = {u,v,w} ∧ U g = U f ∧ B f = false ∧ B g = false ∧
    (∀ j ∈ U f, K g j = K f j) ∧ K f u ≠ r ∧ K f v ≠ r ∧
    ∀ i < a, ∀ b, ∀ j ∈ U (e (i,b)), K (e (i,b)) j ≠ r

omit [Fintype J] [Fintype N] [DecidableEq N] [Nonempty R] [DecidableEq R] in
private theorem grow_at {t₀ D T : ℕ} {p q : J → R → Bool}
    {U : N → Finset J} {K : N → J → ℕ} {B : N → Bool} {e : (Fin t₀ × Bool) ↪ N}
    {u v w : J} {a : Fin t₀} (ha : entry U K B e a u v w)
    (hp : (plain p q w).card ≤ 2*T)
    (hc : ∀ col, 18*D+2*T ≤ (basket p q {u,v} col).card) :
    growth p q U (signs K B) e D T a := by
  obtain ⟨hu,hv,hf,hg,hk,hr,hr',hprev⟩ := ha
  let f := e (a,false)
  let r := K f w
  refine ⟨u,v,w,?_,hp,fun σ => ⟨fun j => σ (K f j),hc _,fun b => ?_⟩⟩
  · rintro (_|_)
    · exact hu
    · exact hv.trans hu
  let τ := Function.update σ r b
  have eq (d) (j) (hj : j ∈ ({u,v,w} : Finset J)) :
      signs K B τ (e (a,d)) j = τ (K f j) := by
    cases d
    · simp [signs,hf,f]
    · simp [signs,hg,hk j (hu.symm ▸ hj),f]
  refine ⟨τ,?_,?_,?_⟩
  · intro i hi d j hj
    simp only [signs,τ,r,f,Function.update_of_ne (hprev i hi d j hj)]
  · intro d j hj
    have hj' : j ∈ ({u,v,w} : Finset J) := by simp at hj ⊢; tauto
    rw [eq d j hj']
    refine Function.update_of_ne ?_ _ _
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hr
    · exact hr'
  · intro d
    rw [eq d w (by simp)]
    exact Function.update_self _ _ _

private def diagram {t₀ : ℕ} (p q : J → R → Bool) (D T : ℕ)
    (U : N → Finset J) (K : N → J → ℕ) (B : N → Bool)
    (e : (Fin t₀ × Bool) ↪ N) : Prop :=
  0 < D ∧ (∀ j, (plain p q j).card ≤ 2*T) ∧
  (∀ j, (loadAt U (forest e univ) j).card ≤ 6*D) ∧
  (∀ a, ∃ u v w, entry U K B e a u v w ∧
    ∀ col, 18*D+2*T ≤ (basket p q {u,v} col).card) ∧
  (∀ σ j b, (needAt U univ (signs K B σ) j b).card ≤ 8*D) ∧
  (∀ a ∉ forest e univ, (U a).card ≤ 2 ∧
    ∀ col, 18*D+2*T ≤ (basket p q (U a) col).card) ∧
  ∀ σ, symbolic p q U (signs K B σ)

private theorem zigzag {t₀ D T : ℕ} {p q : J → R → Bool}
    {U : N → Finset J} {K : N → J → ℕ} {B : N → Bool} {e : (Fin t₀ × Bool) ↪ N}
    (hp : ∀ j, valid (p j)) (ht : diagram p q D T U K B e) :
    0 ∈ flows (∑ j, (p j ::ₘ q j ::ₘ 0)) := by
  obtain ⟨hd,hz,hcap,hg,hc,hconn,hs⟩ := ht
  refine fill_tree (T := T) U (signs K B) e hp hd hcap ?_ hc ?_ hs
  · intro a
    obtain ⟨u,v,w,ha,hstock⟩ := hg a
    exact grow_at ha (hz _) hstock
  · intro σ n hn
    exact ⟨(hconn n hn).1,lt_of_lt_of_le (by omega) ((hconn n hn).2 _)⟩

end Zigzag

/-! ### Half-integral matchings and integral trades

A double realization consists of two sets of involutions whose signed
counts cancel in aggregate. It does not require either layer to balance.
At a minimum of the number of cells where the two layers differ, their
alternating components have no nontrivial signed zero subsum because
each component can be duplicated in either layer independently.
-/

section Layers

variable [Fintype I] [Fintype R] [DecidableEq R]

private def doubled (A : I → R → Bool) (f g : I → R → R) : Prop :=
  (∀ i, across (A i) (f i)) ∧ (∀ i, across (A i) (g i)) ∧
    ∀ x y, ∑ i, (net (A i) (f i) x y + net (A i) (g i) x y) = 0

private def changes (f g : I → R → R) :=
  (univ : Finset (I × R)).filter (fun t => f t.1 t.2 ≠ g t.1 t.2)

private def rigid (A : I → R → Bool) (f g : I → R → R) : Prop :=
  ∀ ε : I → R → ℤ, (∀ i x, -1 ≤ ε i x ∧ ε i x ≤ 1 ∧
      ε i (f i x) = ε i x ∧ ε i (g i x) = ε i x) →
    (∀ x y, ∑ i, ε i x * (net (A i) (f i) x y - net (A i) (g i) x y) = 0) →
    ∀ i x, f i x ≠ g i x → ε i x = 0

private def minimize (A : I → R → Bool) (f g : I → R → R) : Prop :=
  ∀ u v, doubled A u v → (changes f g).card ≤ (changes u v).card

variable {A : I → R → Bool} {f g : I → R → R}

omit [Fintype R] in
private theorem equal_layers (h : doubled A f f) : 0 ∈ flows (tab A) := by
  refine (mem_flows _ _).mpr ⟨f,h.1,?_⟩
  funext x y
  simp only [Finset.sum_apply, Pi.zero_apply]
  have hd := h.2.2 x y
  rw [sum_add_distrib] at hd
  omega

private theorem rigid_minimum (h : doubled A f g) (hm : minimize A f g) :
    rigid A f g := by
  intro ε he hz
  let u := fun i x => if ε i x = -1 then g i x else f i x
  let v := fun i x => if ε i x = 1 then f i x else g i x
  have hu (i) : across (A i) (u i) := by
    intro x
    by_cases hx : ε i x = -1
    · simp [u,hx,(he i x).2.2.2,(h.2.1 i x).1,(h.2.1 i x).2]
    · simp [u,hx,(he i x).2.2.1,(h.1 i x).1,(h.1 i x).2]
  have hv (i) : across (A i) (v i) := by
    intro x
    by_cases hx : ε i x = 1
    · simp [v,hx,(he i x).2.2.1,(h.1 i x).1,(h.1 i x).2]
    · simp [v,hx,(he i x).2.2.2,(h.2.1 i x).1,(h.2.1 i x).2]
  have hd : doubled A u v := by
    refine ⟨hu,hv,fun x y => ?_⟩
    have eq (i : I) : net (A i) (u i) x y + net (A i) (v i) x y =
        (net (A i) (f i) x y + net (A i) (g i) x y) +
        ε i x * (net (A i) (f i) x y - net (A i) (g i) x y) := by
      have hb := he i x
      rcases show ε i x = -1 ∨ ε i x = 0 ∨ ε i x = 1 by omega with t|t|t <;>
        simp [net,u,v,t]
      omega
    rw [sum_congr rfl (fun i _ => eq i),sum_add_distrib,h.2.2,hz,zero_add]
  have sub : changes u v ⊆ changes f g := by
    rintro ⟨i,x⟩ hh
    have ne : u i x ≠ v i x := (mem_filter.mp hh).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun t => ne ?_⟩
    change f i x = g i x at t
    simp [u,v,t]
  have eq := eq_of_subset_of_card_le sub (hm u v hd)
  intro i x hx
  have hh : (i,x) ∈ changes f g := mem_filter.mpr ⟨mem_univ _,hx⟩
  rw [← eq] at hh
  have ne : u i x ≠ v i x := (mem_filter.mp hh).2
  have hb := he i x
  by_contra hn
  rcases show ε i x = -1 ∨ ε i x = 1 by omega with t|t <;> simp [u,v,t] at ne

private theorem minimize_double (ex : ∃ f g, doubled A f g) :
    ∃ f g, doubled A f g ∧ minimize A f g ∧ rigid A f g := by
  classical
  let L := (univ : Finset ((I → R → R) × (I → R → R))).filter
    fun t => doubled A t.1 t.2
  obtain ⟨f,g,h⟩ := ex
  have hn : L.Nonempty := ⟨(f,g), mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨⟨u,v⟩,hm,hl⟩ := exists_min_image L (fun t => (changes t.1 t.2).card) hn
  have hd : doubled A u v := (mem_filter.mp hm).2
  have hp : minimize A u v := fun a b hab =>
    hl (a,b) (mem_filter.mpr ⟨mem_univ _,hab⟩)
  exact ⟨u,v,hd,hp,rigid_minimum hd hp⟩

end Layers

/-! ### Compatible cuts

Fix a reference column. If no two relative cuts cross, the labels
can all be paired with complementary profiles. In fact the same
involution works in every column.
-/

private theorem laminar_union [DecidableEq R] (v : R → ℤ) (s : Finset I)
    (U : I → Finset R) (hz : ∀ i, ∑ x ∈ U i, v x = 0)
    (hl : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i ∨ Disjoint (U i) (U j)) :
    ∑ x ∈ s.biUnion U, v x = 0 := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert]
    have hi : ∑ x ∈ U a ∩ s.biUnion U, v x = 0 := by
      rw [inter_biUnion]
      apply ih
      · intro i
        rcases hl a i with h|h|h
        · rw [inter_eq_left.mpr h,hz]
        · rw [inter_eq_right.mpr h,hz]
        · rw [disjoint_iff_inter_eq_empty.mp h,sum_empty]
      · intro i j
        rcases hl i j with h|h|h
        · exact Or.inl (inter_subset_inter Subset.rfl h)
        · exact Or.inr (Or.inl (inter_subset_inter Subset.rfl h))
        · exact Or.inr (Or.inr (h.mono inter_subset_right inter_subset_right))
    have he := sum_union_inter (s₁ := U a) (s₂ := s.biUnion U) (f := v)
    rw [hi,hz,ih U hz hl,zero_add,add_zero] at he
    exact he

private def profile (A : I → R → Bool) (a : I) (x : R) (i : I) := A a x ^^ A i x

private def crossing (A : I → R → Bool) (a : I) :=
  ∃ i j, ∀ b c : Bool, ∃ x, profile A a x i = b ∧ profile A a x j = c

section Crossing

variable [Fintype I] [Fintype R] [DecidableEq R] {A : I → R → Bool} {a : I}

omit [Fintype I] [DecidableEq R] in
private theorem cuts_zero (hv : ∀ i, valid (A i)) (a i : I) (b : Bool) :
    ∑ x ∈ univ.filter (fun x => profile A a x i ≠ b), vec (A a) x = 0 := by
  have h (x) : 2 * (if profile A a x i ≠ b then vec (A a) x else 0) =
      vec (A a) x + sgn b * vec (A i) x := by
    unfold profile vec
    cases A a x <;> cases A i x <;> cases b <;> decide
  have t := sum_congr (s₁ := univ) rfl fun x _ => h x
  rw [← mul_sum,sum_add_distrib,← mul_sum,show (∑ x, vec (A a) x) = 0 from hv _,
    show (∑ x, vec (A i) x) = 0 from hv _,mul_zero,zero_add] at t
  rw [sum_filter]
  omega

private theorem profiles_zero (hv : ∀ i, valid (A i)) (h : ¬crossing A a) (t : I → Bool) :
    ∑ x ∈ univ.filter (fun x => profile A a x = t), vec (A a) x = 0 := by
  by_cases ht : ∃ x, profile A a x = t
  case neg =>
    push Not at ht
    simp [ht]
  obtain ⟨z,rfl⟩ := ht
  let U := fun i => univ.filter (fun x => profile A a x i ≠ profile A a z i)
  have mem (i x) : x ∈ U i ↔ profile A a x i ≠ profile A a z i := by simp [U]
  have hl (i j) : U i ⊆ U j ∨ U j ⊆ U i ∨ Disjoint (U i) (U j) := by
    by_contra! he
    obtain ⟨x,hx,hx'⟩ := not_subset.mp he.1
    obtain ⟨y,hy,hy'⟩ := not_subset.mp he.2.1
    obtain ⟨w,hw,hw'⟩ := not_disjoint_iff.mp he.2.2
    simp only [mem,not_not] at hx hx' hy hy' hw hw'
    apply h
    refine ⟨i,j,fun b c => ?_⟩
    have pick (s r u : Bool) (hs : s ≠ u) (hr : r ≠ u) : s = r := by
      revert hs hr; cases s <;> cases r <;> cases u <;> decide
    by_cases hb : b = profile A a z i <;> by_cases hc : c = profile A a z j
    · exact ⟨z,hb.symm,hc.symm⟩
    · exact ⟨y,hy'.trans hb.symm,pick _ _ _ hy hc⟩
    · exact ⟨x,pick _ _ _ hx hb,hx'.trans hc.symm⟩
    · exact ⟨w,pick _ _ _ hw hb,pick _ _ _ hw' hc⟩
  have he := laminar_union (vec (A a)) univ U (fun i => cuts_zero hv _ i _) hl
  have eq : univ.filter (fun x => profile A a x = profile A a z) = (univ.biUnion U)ᶜ := by
    ext x
    simp [U,funext_iff]
  rw [eq]
  have hc := sum_compl_add_sum (univ.biUnion U) (vec (A a))
  rw [he,add_zero] at hc
  exact hc.trans (hv a)

private theorem common_involution (hv : ∀ i, valid (A i)) (h : ¬ crossing A a) :
    ∃ f, ∀ i, across (A i) f := by
  let P := profile A a
  let B (t : I → Bool) := fun x : {x // P x = t} => A a x.val
  have hb (t) : valid (B t) := by
    have ht := profiles_zero hv h t
    rw [sum_subtype _ (p := fun x => P x = t) (by intro x; simp [P])] at ht
    exact ht
  choose g hg using fun t => exists_across (hb t)
  let e := Equiv.sigmaFiberEquiv P
  let f := fun x : R => e ⟨(e.symm x).1, g _ (e.symm x).2⟩
  have evalF (t) (x : {x // P x = t}) : f (e ⟨t,x⟩) = e ⟨t,g t x⟩ := by
    unfold f
    rw [Equiv.symm_apply_apply]
  refine ⟨f,fun i x => ?_⟩
  obtain ⟨⟨t,x⟩,rfl⟩ := e.surjective x
  rw [evalF,evalF,(hg _ _).1]
  refine ⟨rfl,?_⟩
  have he : P (g t x).val i = P x.val i :=
    congrFun ((g t x).property.trans x.property.symm) i
  have hflip : A a (g t x).val = !(A a x.val) := (hg t x).2
  change A i (g t x).val = !(A i x.val)
  unfold P profile at he
  rw [hflip] at he
  revert he
  cases A a x.val <;> cases A i (g t x).val <;> cases A i x.val <;> decide

private theorem laminar_solution (hg : good (tab A)) (hz : charge (tab A) = 0)
    (h : ¬crossing A a) : 0 ∈ flows (tab A) := by
  obtain ⟨f,hf⟩ := common_involution (A := A)
    (fun i => hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)) h
  refine (mem_flows _ _).mpr ⟨fun _ => f,hf,?_⟩
  funext x y
  have ht := congrFun hz x
  rw [charge_tab,Finset.sum_apply] at ht
  by_cases he : f x = y
  · simpa only [Finset.sum_apply,net,if_pos he, Pi.zero_apply] using ht
  · simp [Finset.sum_apply,net,he]

end Crossing

/-! ### Multiplicities

For a column with k positive entries, complete any prescribed matching
to a factorization by cyclically shifting its positive endpoints. The
k-fold sum is a gradient, independent of the prescribed first matching.
-/

section Multiplicity

variable [Fintype R] [DecidableEq R] {k : ℕ} [NeZero k]

private theorem rotate_cut {a : R → Bool} {f : R → R} (hf : across a f)
    (hc : (univ.filter fun x => a x = true).card = k) :
    ∃ g : Fin k → R → R, g 0 = f ∧ (∀ i, across a (g i)) ∧
      ∀ x y, ∑ i, net a (g i) x y =
        (if a x then 1 else 0) - (if a y then 1 else 0) := by
  let X := {x // a x = true}
  let e : X ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hc)
  have hneg (x : R) (h : a x ≠ true) : a (f x) = true := by
    rw [(hf x).2,Bool.eq_false_iff.mpr h]; rfl
  let g := fun i : Fin k => fun x : R => if h : a x = true then
    f (e.symm (e ⟨x,h⟩ + i)).val else (e.symm (e ⟨f x,hneg x h⟩ - i)).val
  have pos (i : Fin k) (x : X) : g i x.val = f (e.symm (e x + i)).val := by
    simp [g,x.property]
  have neg (i : Fin k) (x : X) : g i (f x.val) = (e.symm (e x - i)).val := by
    simp [g,(hf x.val).2,x.property,(hf x.val).1]
  have points (x : R) : ∃ u : X, x = u.val ∨ x = f u.val := by
    by_cases h : a x = true
    · exact ⟨⟨x,h⟩,Or.inl rfl⟩
    exact ⟨⟨f x,hneg x h⟩,Or.inr (hf x).1.symm⟩
  have flip (u : X) : a (f u.val) = false := by rw [(hf _).2,u.property]; rfl
  have inv : Function.Involutive f := fun x => (hf x).1
  have gg (i) : across a (g i) := by
    intro x
    obtain ⟨u,rfl|rfl⟩ := points x
    · rw [pos,neg,flip,u.property]
      simp
    · rw [neg,pos,flip,(e.symm (e u - i)).property]
      simp
  have ee (x y : R) : (∑ i, if a x = true ∧ g i x = y then (1:ℤ) else 0) =
      if a x = true ∧ a y = false then 1 else 0 := by
    obtain ⟨u,rfl|rfl⟩ := points x
    · obtain ⟨v,rfl|rfl⟩ := points y
      · have h (i) : g i u.val ≠ v.val := by
          intro he
          have ht := (gg i u.val).2
          rw [he,u.property,v.property] at ht
          contradiction
        simp [u.property,v.property,h]
      · have h (i) : g i u.val = f v.val ↔ i = e v - e u := by
          rw [pos,inv.injective.eq_iff,Subtype.val_inj,Equiv.symm_apply_eq,add_comm,
            eq_sub_iff_add_eq]
        simp [u.property,flip,h]
    · simp [flip]
  refine ⟨g,?_,gg,?_⟩
  · funext x
    obtain ⟨u,rfl|rfl⟩ := points x
    · rw [pos,add_zero,Equiv.symm_apply_apply]
    · rw [neg,sub_zero,Equiv.symm_apply_apply,(hf _).1]
  · intro x y
    simp only [net_eq (gg _),sum_sub_distrib,ee]
    cases a x <;> cases a y <;> decide

variable [Fintype I] {A : I → R → Bool}

private theorem rotate_table (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    {v : R → R → ℤ} (hv : v ∈ flows (tab A)) :
    -v ∈ (k-1) • flows (tab A) := by
  obtain ⟨f,hf,rfl⟩ := (mem_flows _ _).mp hv
  have h (i : I) : (univ.filter fun x => A i x = true).card = k := by
    have ht := (good_iff A).mp hg i
    omega
  choose g h0 h1 h2 using fun i => rotate_cut (hf i) (h i)
  let V := fun t => ∑ i, net (A i) (g i t)
  have eq : (∑ t, V t) = 0 := by
    have hr := (charge_iff A).mp hz
    funext x y
    dsimp only [V]
    rw [sum_comm]
    simp only [Finset.sum_apply, h2, sum_sub_distrib, sum_boole, Pi.zero_apply]
    have hx := hr x
    have hy := hr y
    omega
  rw [← add_sum_erase _ V (mem_univ 0),add_eq_zero_iff_neg_eq] at eq
  have H : (∑ t ∈ univ.erase (0 : Fin k), V t) ∈
      ∑ _t ∈ univ.erase (0 : Fin k), flows (tab A) := by
    apply (Set.mem_finsetSum _ _ _).mpr
    exact ⟨V,fun {t} _ => (mem_flows A _).mpr ⟨fun i => g i t,fun i => h1 i t,rfl⟩,rfl⟩
  rw [← eq,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at H
  simpa only [V,h0] using H

end Multiplicity

section Periods

variable {G : Type} [AddCommGroup G]

private def returns (V : Set G) : AddSubgroup G where
  carrier := {x | ∃ n : ℕ, 0 ∈ n • V ∧ x ∈ n • V ∧ -x ∈ n • V}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨n,hn,hx,hx'⟩ ⟨m,hm,hy,hy'⟩
    refine ⟨n+m,?_⟩
    rw [add_smul,neg_add]
    exact ⟨by simpa only [zero_add] using Set.add_mem_add hn hm, Set.add_mem_add hx hy,
      Set.add_mem_add hx' hy'⟩
  neg_mem' := by
    rintro x ⟨n,hn,hx,hx'⟩
    exact ⟨n,hn,hx',by rwa [neg_neg]⟩

private theorem return_of_sub {V : Set G} {x y : G} {k : ℕ}
    (hx : x ∈ V) (hy : y ∈ V) (hx' : -x ∈ (k-1) • V) (hy' : -y ∈ (k-1) • V) :
    x - y ∈ returns V := by
  refine ⟨1+(k-1),?_⟩
  rw [add_smul,one_smul,neg_sub,sub_eq_add_neg,sub_eq_add_neg]
  exact ⟨by simpa using Set.add_mem_add hx hx', Set.add_mem_add hx hy', Set.add_mem_add hy hx'⟩

private theorem scale_add {V : Set G} {n m : ℕ} (h : 0 ∈ n • V) (g : 0 ∈ m • V) :
    0 ∈ (n + m) • V := by
  rw [add_smul]
  exact Set.mem_add.mpr ⟨0,h,0,g,zero_add _⟩

private theorem scale_mul {V : Set G} {n : ℕ} (h : 0 ∈ n • V) (m : ℕ) :
    0 ∈ (m * n) • V := by
  rw [mul_smul]
  simpa using (Set.nsmul_mem_nsmul (n := m) h)

private theorem cofinal {V : Set G} {x : G} (hx : x ∈ V) (hr : x ∈ returns V) :
    ∃ n : ℕ, ∀ m ≥ n, 0 ∈ m • V := by
  obtain ⟨n,hz,_,hn⟩ := hr
  have h : 0 ∈ (n+1) • V := by
    rw [add_smul,one_smul]
    exact Set.mem_add.mpr ⟨_,hn,_,hx,neg_add_cancel _⟩
  by_cases he : n = 0
  · subst n
    exact ⟨0,fun m _ => by simpa using scale_mul h m⟩
  refine ⟨n*n,fun m hm => ?_⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero he
  have hle : m % n ≤ m / n := (Nat.mod_lt _ hn').le.trans ((Nat.le_div_iff_mul_le hn').mpr hm)
  have eq : (m/n - m%n)*n + m%n*(n+1) = m := by
    rw [Nat.sub_mul,Nat.mul_add,mul_one,← add_assoc,
      Nat.sub_add_cancel (Nat.mul_le_mul_right n hle),mul_comm,add_comm,Nat.mod_add_div]
  exact eq ▸ scale_add (scale_mul hz _) (scale_mul h _)

end Periods

private theorem some_choice [Fintype I] [Fintype R] [DecidableEq R]
    {A : I → R → Bool} (hg : good (tab A)) : (flows (tab A)).Nonempty := by
  choose f hf using fun i => exists_across (hg (A i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩))
  exact ⟨_,(mem_flows _ _).mpr ⟨f,hf,rfl⟩⟩

private theorem local_sub [Fintype I] [Fintype R] [DecidableEq R] {k : ℕ} [NeZero k]
    {A : I → R → Bool} (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (i : I) {x y : R → R → ℤ} (hx : x ∈ choices (A i)) (hy : y ∈ choices (A i)) :
    x-y ∈ returns (flows (tab A)) := by
  classical
  obtain ⟨S,he⟩ := Multiset.exists_cons_of_mem
    (show A i ∈ tab A from Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  have hs : good (A i ::ₘ S) := he ▸ hg
  obtain ⟨B,hB⟩ := as_table S
  obtain ⟨w,hw⟩ := some_choice (A := B) (hB.symm ▸ (good_cons _ _).mp hs |>.2)
  rw [hB] at hw
  have hm (z) (h : z ∈ choices (A i)) : z+w ∈ flows (tab A) := by
    rw [he,flows_cons]
    exact Set.add_mem_add h hw
  have h1 := hm x hx
  have h2 := hm y hy
  simpa only [add_sub_add_right_eq_sub] using return_of_sub h1 h2
    (rotate_table hc hg hz h1) (rotate_table hc hg hz h2)


/-! ### The switch lattice

A matching switch changes the sum by an alternating quadrangle. Below
we work with arbitrary abelian coefficients, including torsion. -/

private theorem four_switch [Fintype R] [DecidableEq R] {p : R → Bool} (hp : valid p)
    {x y z w : R} (hx : p x = true) (hy : p y = false)
    (hz : p z = true) (hw : p w = false) :
    ∃ a ∈ choices p, ∃ b ∈ choices p,
      (arc x y + arc z w) - (arc x w + arc z y) = a-b := by
  by_cases he : x = z ∨ y = w
  · obtain ⟨f,hf⟩ := exists_across hp
    refine ⟨_,⟨_,hf,rfl⟩,_,⟨_,hf,rfl⟩,?_⟩
    rcases he with rfl|rfl <;> abel
  have ha := patch2 hx hy hz hw ⟨(not_or.mp he).1,(not_or.mp he).2⟩
  have hb := patch2 hx hw hz hy ⟨(not_or.mp he).1,Ne.symm (not_or.mp he).2⟩
  let s : Finset R := {x,y,z,w}
  have hs : ({x,w,z,y} : Finset R) = s := by
    ext
    simp only [s,mem_insert,mem_singleton]
    apply Iff.of_eq
    ac_rfl
  rw [hs] at hb
  have ht := sum_add_sum_compl s (vec p)
  rw [patch_zero ha,zero_add,show (∑ u, vec p u) = 0 from hp] at ht
  obtain ⟨v,hv⟩ := patch_exists ht
  have u := patch_join ha hv disjoint_compl_right
  have t := patch_join hb hv disjoint_compl_right
  rw [union_compl] at t
  change patch p (s ∪ sᶜ) _ at u
  rw [union_compl] at u
  exact ⟨_,patch_finish u,_,patch_finish t,by abel⟩

private def law {G : Type} [AddCommGroup G] (A : I → R → Bool) (v : R → R → G) : Prop :=
  (∀ x y, v y x = -v x y) ∧
  ∀ i x y z w, A i x = true → A i y = false → A i z = true → A i w = false →
    v x y + v z w = v x w + v z y

private theorem quotient_law [Fintype I] [Fintype R] [DecidableEq R] {k : ℕ} [NeZero k]
    {A : I → R → Bool} (hc : Fintype.card R = 2*k) (hg : good (tab A))
    (hz : charge (tab A) = 0) :
    law A (fun x y => QuotientAddGroup.mk' (returns (flows (tab A))) (arc x y)) := by
  refine ⟨fun x y => by dsimp only; rw [back x y,map_neg],?_⟩
  intro i x y z w hx hy hw ht
  have hv : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨u,hu,v,hv',he⟩ := four_switch hv hx hy hw ht
  dsimp only
  rw [← map_add,← map_add,← sub_eq_zero,← map_sub,he]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (local_sub hc hg hz i hu hv')

private theorem arc_sum [Fintype R] [DecidableEq R] {p : R → Bool} {f : R → R}
    (hf : across p f) :
    (∑ x, if p x then arc x (f x) else 0) = net p f := by
  funext a b
  simp only [Finset.sum_apply,ite_apply,arc,Pi.zero_apply]
  rw [net_eq hf]
  have h (x y : R) : (∑ z, if p z then (if x = z ∧ y = f z then (1:ℤ) else 0) else 0) =
      if p x = true ∧ f x = y then 1 else 0 := by
    rw [sum_eq_single x]
    · cases p x <;> simp [eq_comm]
    · intro j _ ne
      simp [Ne.symm ne]
    · simp
  rw [← h,← h,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by cases p i <;> simp [and_comm])

section Labels

variable {G : Type} [AddCommGroup G] {v : R → R → G} {A : I → R → Bool}

private theorem subtract_potential (hv : law A v) (f : R → G) :
    law A (fun x y => v x y - f x + f y) := by
  constructor
  · intro x y
    dsimp only
    rw [hv.1 x y]
    abel
  · intro i x y z w hx hy hz hw
    have he := hv.2 i x y z w hx hy hz hw
    dsimp only
    calc
      _ = (v x y + v z w) - f x - f z + f y + f w := by abel
      _ = _ := by rw [he]; abel

private theorem potential (hv : law A v) (i : I) (x y : R) (hx : A i x = true)
    (hy : A i y = false) :
    ∃ f : R → G, ∀ u w, A i u ≠ A i w → v u w - f u + f w = 0 := by
  let f := fun z => if A i z then v z y else v z x + v x y
  have h (u w : R) (hu : A i u = true) (hw : A i w = false) :
      v u w - f u + f w = 0 := by
    have he := hv.2 i u w x y hu hw hx hy
    simp only [f,hu,hw,↓reduceIte,Bool.false_eq_true,hv.1 x w]
    rw [show v u w = v u y + v x w - v x y by rw [← he]; abel]
    abel
  refine ⟨f,fun u w hu => ?_⟩
  cases he : A i u <;> cases hw : A i w
  · exact (hu (he.trans hw.symm)).elim
  · have eq := (subtract_potential hv f).1 w u
    dsimp only at eq
    rw [eq,h _ _ hw he,neg_zero]
  · exact h _ _ he hw
  · exact (hu (he.trans hw.symm)).elim


variable {a b i j : I} {x y u w : R}

private def insideEdge (A : I → R → Bool) (a i : I) (x y : R) :=
  A a x = A a y ∧ profile A a x i = false ∧ profile A a y i = true

private theorem internal_eq (hv : law A v)
    (h0 : ∀ u w, A a u ≠ A a w → v u w = 0)
    (ha : insideEdge A a i x y) (hb : insideEdge A a i u w)
    (hne : A a x ≠ A a u) : v x y = v u w := by
  obtain ⟨hxy,hx,hy⟩ := ha
  obtain ⟨huw,hu,hw⟩ := hb
  unfold profile at hx hy hu hw
  rw [← hxy] at hy
  rw [← huw] at hw
  have hxu := h0 x u hne
  have hwy := h0 w y (by rw [← huw,← hxy]; exact Ne.symm hne)
  cases ex : A a x
  · have eu : A a u = true := by revert hne; rw [ex]; cases A a u <;> decide
    simp [ex,eu] at hx hy hu hw
    have he := hv.2 i y x u w hy hx hu hw
    rw [h0 y w (by rw [← hxy,← huw]; exact hne),h0 u x (Ne.symm hne),
      hv.1 x y,zero_add,neg_add_eq_zero] at he
    exact he
  · have eu : A a u = false := by revert hne; rw [ex]; cases A a u <;> decide
    simp [ex,eu] at hx hy hu hw
    have he := hv.2 i x y w u hx hy hw hu
    rw [hxu,hwy,hv.1 u w,zero_add,← sub_eq_add_neg,sub_eq_zero] at he
    exact he

variable [Fintype R]

private theorem antipodal_profile (hA : ∀ t, valid (A t)) (a i : I) (x : R) :
    ∃ y, A a x ≠ A a y ∧ profile A a y i = profile A a x i := by
  let S := univ.filter (fun t => profile A a t i ≠ !(profile A a x i))
  have hx : x ∈ S := mem_filter.mpr ⟨mem_univ _,by simp⟩
  have hs : ∑ y ∈ S, vec (A a) y = 0 := cuts_zero hA _ _ _
  by_contra! hn
  have he (y) (hy : y ∈ S) : vec (A a) y = vec (A a) x := by
    have ht := Bool.not_eq_not.mp (mem_filter.mp hy).2
    exact congrArg sgn (by_contra fun h => hn _ (Ne.symm h) ht)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hs
  have hp := card_pos.mpr ⟨x,hx⟩
  unfold vec sgn at hs
  split at hs <;> simp only [mul_one,mul_neg_one] at hs <;> omega

private theorem inner_consistent (hv : law A v) (hA : ∀ t, valid (A t))
    (h0 : ∀ u w, A a u ≠ A a w → v u w = 0)
    (ha : insideEdge A a i x y) (hb : insideEdge A a i u w) :
    v x y = v u w := by
  by_cases hn : A a x = A a u
  · obtain ⟨r,hr,hr'⟩ := antipodal_profile hA a i x
    obtain ⟨s,hs,hs'⟩ := antipodal_profile hA a i y
    have eq : A a r = A a s := by
      rw [← ha.1] at hs
      exact (Bool.eq_not_iff.mpr (Ne.symm hr)).trans (Bool.eq_not_iff.mpr (Ne.symm hs)).symm
    have h : insideEdge A a i r s := ⟨eq,hr'.trans ha.2.1,hs'.trans ha.2.2⟩
    exact (internal_eq hv h0 ha h hr).trans (internal_eq hv h0 hb h (hn ▸ hr)).symm
  exact internal_eq hv h0 ha hb hn

private theorem parallel_patterns (hA : ∀ t, valid (A t)) (c : Bool)
    (ex : ∃ x, profile A a x i = false ∧ profile A a x j = c)
    (ey : ∃ y, profile A a y i = true ∧ profile A a y j = !c) :
    ∃ x y, insideEdge A a i x y ∧ profile A a x j = c ∧ profile A a y j = !c := by
  obtain ⟨x,hx,hx'⟩ := ex
  obtain ⟨y,hy,hy'⟩ := ey
  by_cases he : A a x = A a y
  · exact ⟨x,y,⟨he,hx,hy⟩,hx',hy'⟩
  let r := fun z => vec (A i) z - sgn c * vec (A j) z
  have hs : ∑ z, r z = 0 := by
    unfold r
    rw [sum_sub_distrib,← mul_sum, show (∑ z, vec (A i) z) = 0 from hA _,
      show (∑ z, vec (A j) z) = 0 from hA _,mul_zero,sub_zero]
  have nonneg : ∃ z, r z * sgn (A a x) < 0 := by
    by_contra! hn
    have ht : (∑ z, r z * sgn (A a x)) = 0 := by rw [← sum_mul,hs,zero_mul]
    have e := (sum_eq_zero_iff_of_nonneg (fun z _ => hn z)).mp ht x (mem_univ _)
    unfold profile at hx hx'
    unfold r vec at e
    revert hx hx' e
    cases A a x <;> cases A i x <;> cases A j x <;> cases c <;> decide
  obtain ⟨z,hz⟩ := nonneg
  have h : (A a z = A a x ∧ profile A a z i = true ∧ profile A a z j = !c) ∨
      (A a z = A a y ∧ profile A a z i = false ∧ profile A a z j = c) := by
    unfold profile
    unfold r vec at hz
    revert he hz
    cases A a x <;> cases A a y <;> cases A a z <;> cases A i z <;> cases A j z <;>
      cases c <;> decide
  rcases h with ⟨e,u,v⟩ | ⟨e,u,v⟩
  · exact ⟨x,z,⟨e.symm,hx,u⟩,hx',v⟩
  · exact ⟨z,y,⟨e,u,hy⟩,v,hy'⟩


private theorem common_generator (hv : law A v) (hA : ∀ t, valid (A t))
    (h0 : ∀ u w, A a u ≠ A a w → v u w = 0)
    (hc : crossing A a) :
    ∃ g, -g = g ∧ ∀ i x y, A i x ≠ A i y → A a x = A a y → v x y = g := by
  obtain ⟨b,c,hc⟩ := hc
  obtain ⟨r,s,hrs,hr,hs⟩ := parallel_patterns (a := a) (i := b) (j := c)
    hA false (hc _ _) (hc _ _)
  obtain ⟨t,u,htu,ht,hu⟩ := parallel_patterns (a := a) (i := b) (j := c)
    hA true (hc _ _) (hc _ _)
  have e : v r s = v t u := inner_consistent hv hA h0 hrs htu
  have e' : v r s = v u t := inner_consistent (a := a) (i := c) hv hA h0
    ⟨hrs.1,hr,hs⟩ ⟨htu.1.symm,hu,ht⟩
  have g2 : -v r s = v r s := by
    calc
      -v r s = -v t u := congrArg Neg.neg e
      _ = v u t := (hv.1 t u).symm
      _ = v r s := e'.symm
  have transport (j : I) (m n : R) (he : A a m = A a n) (hne : A j m ≠ A j n)
      (p q : R) (hpq : A a p = A a q) (hpq' : A j p ≠ A j q) (heq : v p q = v r s) :
      v m n = v r s := by
    have orient' (l k : R) (h : A a l = A a k) (ne : A j l ≠ A j k) :
        insideEdge A a j l k ∨ insideEdge A a j k l := by
      unfold insideEdge profile
      rw [← h]
      revert ne
      cases A a l <;> cases A j l <;> cases A j k <;> decide
    have step (l k) (h : insideEdge A a j l k) : v l k = v r s := by
      rcases orient' _ _ hpq hpq' with h'|h'
      · exact (inner_consistent hv hA h0 h h').trans heq
      rw [inner_consistent hv hA h0 h h',hv.1 p q,heq,g2]
    rcases orient' _ _ he hne with h|h
    · exact step _ _ h
    rw [hv.1 n m,step _ _ h,g2]
  have brs : A b r ≠ A b s := by
    obtain ⟨eq,h1,h2⟩ := hrs
    unfold profile at h1 h2
    intro hb
    rw [eq,hb,h2] at h1
    contradiction
  have both (x : R) : ∃ z, A a x = A a z ∧ A b x ≠ A b z := by
    have hside (u : R) : ∃ z, A a x = A a z ∧ profile A a z b = profile A a u b := by
      by_cases he : A a x = A a u
      · exact ⟨u,he,rfl⟩
      obtain ⟨z,hz,hz'⟩ := antipodal_profile hA a b u
      exact ⟨z,(Bool.eq_not_iff.mpr he).trans (Bool.eq_not_iff.mpr (Ne.symm hz)).symm,hz'⟩
    obtain ⟨y,hy,hy'⟩ := hside r
    obtain ⟨z,hz,hz'⟩ := hside s
    by_cases hxy : A b x = A b y
    · refine ⟨z,hz,fun he => ?_⟩
      have eh := hy'.trans hrs.2.1
      have eq := hz'.trans hrs.2.2
      unfold profile at eh eq
      rw [← hy,← hxy] at eh
      rw [← hz,← he,eh] at eq
      contradiction
    · exact ⟨y,hy,hxy⟩
  have hbase (x y) (h : A a x = A a y) (hne : A b x ≠ A b y) :
      v x y = v r s := transport b x y h hne r s hrs.1 brs rfl
  refine ⟨_,g2,?_⟩
  intro i x y hne h
  obtain ⟨z,hz,hn⟩ := both x
  by_cases hi : A i x = A i z
  · by_cases hb : A b x = A b y
    · have h' := h.symm.trans hz
      exact transport i _ _ h hne y z h' (by rwa [← hi,ne_comm])
        (hbase _ _ h' (by rwa [← hb]))
    · exact hbase _ _ h hb
  · exact transport i _ _ h hne x z hz hi (hbase _ _ hz hn)


private theorem flatten (hv : law A v) (hA : ∀ t, valid (A t)) (hc : crossing A a) :
    ∃ f : R → G, ∃ g : G, g+g = 0 ∧
      ∀ i x y, A i x ≠ A i y → v x y - f x + f y = g := by
  obtain ⟨b,c,hbc⟩ := hc
  obtain ⟨r,hr,_⟩ := hbc false false
  obtain ⟨s,hs,_⟩ := antipodal_profile hA a b r
  obtain ⟨x,y,hx,hy⟩ : ∃ x y, A a x = true ∧ A a y = false := by
    cases e : A a r
    · exact ⟨s,r,by revert hs; rw [e]; cases A a s <;> decide,e⟩
    · exact ⟨r,s,e,by revert hs; rw [e]; cases A a s <;> decide⟩
  obtain ⟨f,hf⟩ := potential hv a x y hx hy
  obtain ⟨g,he,hg⟩ := common_generator (subtract_potential hv f) hA hf
    (show crossing A a from ⟨b,c,hbc⟩)
  refine ⟨fun u => f u + if A a u then g else 0,g,by simpa only [he] using neg_add_cancel g,?_⟩
  intro i u w hne
  rw [show v u w - (f u + if A a u then g else 0) + (f w + if A a w then g else 0) =
    v u w - f u + f w - (if A a u then g else 0) + (if A a w then g else 0) by abel]
  by_cases eu : A a u = A a w
  · rw [hg _ _ _ hne eu,eu]; abel
  rw [hf _ _ eu]
  revert eu
  cases A a u <;> cases A a w <;> simp [he]

private theorem grading {p : R → Bool} {f : R → R} (hf : across p f) (d : R → G) :
    (∑ x, if p x then d x - d (f x) else 0) = ∑ x, vec p x • d x := by
  have eq : (∑ x, if p x then d (f x) else 0) = ∑ x, if p x then 0 else d x := by
    apply Fintype.sum_bijective f (show Function.Involutive f from fun x => (hf x).1).bijective
    intro x
    rw [(hf x).2]
    cases p x <;> simp
  calc
    _ = (∑ x, if p x then d x else 0) - ∑ x, if p x then d (f x) else 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by cases p x <;> simp
    _ = _ := by
      rw [eq,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by cases hx : p x <;> simp [vec,sgn,hx]

variable [Fintype I]

private theorem grade_zero {f : I → R → R} (hf : ∀ i, across (A i) (f i))
    (hz : charge (tab A) = 0) (d : R → G) :
    (∑ i, ∑ x, if A i x then d x - d (f i x) else 0) = 0 := by
  simp only [grading (hf _) d]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  have he := congrFun hz x
  rw [charge_tab,Finset.sum_apply,Pi.zero_apply] at he
  rw [← sum_smul,he,zero_smul]

private theorem sum_law (hv : law A v) (hA : ∀ t, valid (A t)) (hz : charge (tab A) = 0)
    (hc : crossing A a) {f : I → R → R} (hf : ∀ i, across (A i) (f i)) :
    (∑ i, ∑ x, if A i x then v x (f i x) else 0) = 0 := by
  obtain ⟨d,g,h2,he⟩ := flatten hv hA hc
  have h (i : I) : (∑ x, if A i x then v x (f i x) else 0) =
      (∑ x, if A i x then d x - d (f i x) else 0) + (Fintype.card R / 2) • g := by
    have hn : (univ.filter fun x => A i x = true).card = Fintype.card R / 2 := by
      have := (valid_iff _).mp (hA i)
      omega
    rw [← hn,← sum_const, sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have hne : A i x ≠ A i (f i x) := by rw [(hf i x).2]; simp
    rw [← he i x (f i x) hne]
    split <;> abel
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,grade_zero hf hz,
    zero_add,sum_const,card_univ,smul_comm]
  obtain ⟨b,c,hh⟩ := hc
  obtain ⟨x,_⟩ := hh false false
  rw [← (charge_iff _).mp hz x,mul_comm,mul_smul,two_smul,h2,smul_zero,smul_zero]

end Labels


section Cofinality

variable [Fintype I] [Fintype R] [DecidableEq R] {A : I → R → Bool}

private theorem cofinal_table [Nonempty I] [Nonempty R]
    (hg : good (tab A)) (hz : charge (tab A) = 0) :
    ∃ n : ℕ, ∀ m ≥ n, 0 ∈ m • flows (tab A) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  by_cases ht : crossing A i
  case neg => exact cofinal (laminar_solution hg hz ht) (AddSubgroup.zero_mem _)
  let k := (univ.filter fun x => A i x = true).card
  have hc : Fintype.card R = 2*k := ((good_iff A).mp hg i).symm
  have hpos := Fintype.card_pos (α := R)
  have : NeZero k := ⟨by omega⟩
  obtain ⟨v,hv⟩ := some_choice hg
  apply cofinal hv
  let Q := QuotientAddGroup.mk' (returns (flows (tab A)))
  suffices Q v = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  obtain ⟨f,hf,rfl⟩ := (mem_flows _ _).mp hv
  have hA (j : I) : valid (A j) := hg _ (Multiset.mem_map.mpr ⟨j,by simp,rfl⟩)
  have eq (j) : Q (net (A j) (f j)) =
      ∑ x, if A j x then Q (arc x (f j x)) else 0 := by
    rw [← arc_sum (hf j),map_sum]
    exact sum_congr rfl fun x _ => by rw [apply_ite Q,map_zero]
  rw [map_sum,sum_congr rfl (fun j _ => eq j)]
  exact sum_law (quotient_law hc hg hz) hA hz ht hf

omit [Fintype R] in
private theorem repeat_flow (A : I → R → Bool) (m : ℕ) :
    flows (tab (fun j : Fin m × I => A j.2)) = m • flows (tab A) := by
  have expr {J : Type} [Fintype J] (B : J → R → Bool) :
      flows (tab B) = ∑ i, choices (B i) := by
    rw [sum_eq_multiset_sum]
    simp [flows,tab]
  rw [expr,expr,Fintype.sum_prod_type]
  simp

end Cofinality

/-- Duplicating each column the same number t of times gives an exact
matching for every sufficiently large t. There is no congruence restriction
on t, even when the original table has no opposite columns or rows. -/
theorem all_large_multiplicities {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) :
    ∃ n₀, ∀ t : ℕ, n₀ ≤ t →
      ∃ f : Fin t × Fin n → Fin m → Fin m,
        (∀ i x, f i (f i x) = x ∧ A i.2 (f i x) = !(A i.2 x)) ∧
        ∀ x y, (univ.filter (fun i => A i.2 x = true ∧ f i x = y)).card =
               (univ.filter (fun i => A i.2 y = true ∧ f i y = x)).card := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨k,hk⟩ := cofinal_table (A := A) ((good_iff _).mpr (by simpa using hc))
    ((charge_iff _).mpr (by simpa using hr))
  refine ⟨k,fun t ht => (flows_iff (fun i : Fin t × Fin n => A i.2)).mp ?_⟩
  rw [repeat_flow]
  exact hk _ ht

/-! ### Absorbing an arbitrary balanced remainder

Use one cut of the repeated block as a common pivot. In each column
of the remainder choose a matching that also crosses this cut. These
paths see only a gradient in the quotient by the return subgroup of
the repeated block, hence their total can be absorbed.
-/

section Absorption

variable [Fintype R] [DecidableEq R]

private theorem cross_two {p q : R → Bool} (hp : valid p) (hq : valid q) :
    ∃ f, across p f ∧ across q f := by
  let B := fun i : Bool => if i then p else q
  have hb (i : Bool) : valid (B i) := by cases i; exact hq; exact hp
  have h : ¬crossing B false := by
    rintro ⟨i,j,h⟩
    obtain ⟨u,hu,hu'⟩ := h true true
    have hi : i = true := by cases i; simp [profile] at hu; rfl
    have hj : j = true := by cases j; simp [profile] at hu'; rfl
    obtain ⟨v,hv,hv'⟩ := h true false
    rw [hi] at hv
    rw [hj,hv] at hv'
    contradiction
  obtain ⟨f,hf⟩ := common_involution hb h
  exact ⟨f,hf true,hf false⟩

omit [DecidableEq R] in
private theorem both_signs [Nonempty R] {p : R → Bool} (hp : valid p) :
    ∃ x y, p x = true ∧ p y = false := by
  obtain ⟨f,hf⟩ := exists_across hp
  obtain ⟨x⟩ := ‹Nonempty R›
  cases e : p x
  · exact ⟨f x,x,by rw [(hf x).2,e]; rfl,e⟩
  · exact ⟨x,f x,e,by rw [(hf x).2,e]; rfl⟩

private theorem absorb_flow {J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty R]
    {A : I → R → Bool} {B : J → R → Bool} (ha : good (tab A)) (za : charge (tab A) = 0)
    (hb : good (tab B)) (zb : charge (tab B) = 0) :
    ∃ v ∈ flows (tab B), v ∈ returns (flows (tab A)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let k := (univ.filter fun x => A i x = true).card
  have hc : Fintype.card R = 2*k := ((good_iff _).mp ha i).symm
  have hpos := Fintype.card_pos (α := R)
  have : NeZero k := ⟨by omega⟩
  have hi : valid (A i) := ha _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  have ht (j : J) : valid (B j) := hb _ (Multiset.mem_map.mpr ⟨j,by simp,rfl⟩)
  choose f hf hg using fun j => cross_two (ht j) hi
  refine ⟨_,(mem_flows B _).mpr ⟨f,hf,rfl⟩,?_⟩
  let Q := QuotientAddGroup.mk' (returns (flows (tab A)))
  obtain ⟨x,y,hx,hy⟩ := both_signs hi
  obtain ⟨d,hd⟩ := potential (quotient_law hc ha za) i x y hx hy
  have eq (j : J) : Q (net (B j) (f j)) =
      ∑ u, if B j u then d u - d (f j u) else 0 := by
    rw [← arc_sum (hf j),map_sum]
    apply sum_congr rfl
    intro u _
    have hne : A i u ≠ A i (f j u) := by rw [(hg j u).2]; simp
    have h : Q (arc u (f j u)) - d u + d (f j u) = 0 := hd _ _ hne
    have he : Q (arc u (f j u)) = d u - d (f j u) := by
      apply sub_eq_zero.mp
      rw [show Q (arc u (f j u)) - (d u - d (f j u)) = Q (arc u (f j u)) - d u + d (f j u) by abel]
      exact h
    rw [apply_ite Q,he,map_zero]
  suffices Q (∑ i, net (B i) (f i)) = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  rw [map_sum,sum_congr rfl (fun j _ => eq j),grade_zero hf zb]

omit [Fintype R] in
private theorem flows_mul (n : ℕ) (S : Multiset (R → Bool)) :
    flows (n • S) = n • flows S := by
  rw [flows,Multiset.map_nsmul,Multiset.sum_nsmul,flows]

private theorem absorb [Nonempty R] {S T : Multiset (R → Bool)} (hne : S ≠ 0)
    (hs : good S) (zs : charge S = 0) (ht : good T) (zt : charge T = 0) :
    ∃ n : ℕ, ∀ m ≥ n, 0 ∈ flows (T + m • S) := by
  have : Nonempty (Fin S.card) := ⟨⟨0,Multiset.card_pos.mpr hne⟩⟩
  obtain ⟨A,hA⟩ := as_table S
  obtain ⟨B,hB⟩ := as_table T
  rw [← hA] at hs zs ⊢
  rw [← hB] at ht zt ⊢
  obtain ⟨v,hv,u,_,_,hw⟩ := absorb_flow hs zs ht zt
  obtain ⟨b,hb⟩ := cofinal_table hs zs
  refine ⟨u+b,fun m hm => ?_⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show u ≤ m by omega)
  rw [ha,flows_add,flows_mul,add_smul]
  exact Set.mem_add.mpr ⟨_,hv,-v,Set.mem_add.mpr ⟨_,hw,_,hb a (by omega),add_zero _⟩,add_neg_cancel _⟩

end Absorption

/-! ### A width threshold at every fixed height

Pass to a chain of hypothetical counterexamples with the same residues
modulo the half-height. Dickson's lemma applied a second time, to
successive differences, supplies arbitrarily many copies of one fixed
nonempty balanced block. The remainder is an exact multiple of the
half-height and is dealt with by the cyclic factorizations.
-/

section Dickson

variable {α : Type} [Finite α] [DecidableEq α]

private theorem increasing_subseq (f : ℕ → Multiset α) :
    ∃ g : ℕ ↪o ℕ, Monotone fun i => f (g i) := by
  obtain ⟨g,hg⟩ := WellQuasiOrdered.exists_monotone_subseq
    (WellQuasiOrderedLE.wqo (α := α → ℕ)) (fun i a => (f i).count a)
  exact ⟨g,fun i j hij => Multiset.le_iff_count.mpr (hg i j hij)⟩

private theorem monochrome {β : Type} [Finite β] (f : ℕ → β) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ i j, f (h i) = f (h j) := by
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber f
  have hh : (Set.ofPred (fun n => f n = y)).Infinite := Set.infinite_coe_iff.mp hy
  exact ⟨_, Nat.nth_strictMono hh, fun i j =>
    (show f _ = y from Nat.nth_mem_of_infinite hh i).trans
      (show f _ = y from Nat.nth_mem_of_infinite hh j).symm⟩

private theorem residue_chain {P : Multiset α → Prop} (k : ℕ) [NeZero k]
    (h : ∀ n : ℕ, ∃ s : Multiset α, n ≤ s.card ∧ P s) :
    ∃ S : ℕ → Multiset α, StrictMono S ∧ (∀ i, P (S i)) ∧
      ∀ i j a, (S i).count a ≡ (S j).count a [MOD k] := by
  choose f hf hp using h
  obtain ⟨g,hg,he⟩ := monochrome (fun n a =>
    (⟨(f n).count a % k,Nat.mod_lt _ (NeZero.pos k)⟩ : Fin k))
  obtain ⟨u,hu⟩ := increasing_subseq (fun n => f (g n))
  let B := fun n => f (g (u n))
  have hB (n) : n ≤ (B n).card := (u.strictMono.id_le n).trans
    ((hg.id_le _).trans (hf _))
  let r := Nat.rec (motive := fun _ => ℕ) 0 (fun _ t => (B t).card + 1)
  refine ⟨fun i => B (r i),?_,fun i => hp _,fun i j a => ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro i
    have ht : r i < r (i+1) := Nat.lt_succ_of_le (hB (r i))
    have heq : (B (r i)).card < (B (r (i+1))).card := hB (r (i+1))
    exact lt_of_le_of_ne (hu ht.le) (fun e => heq.ne (congrArg Multiset.card e))
  · exact congrArg Fin.val (congrFun (he (u (r i)) (u (r j))) a)

private theorem repeated_difference {S : ℕ → Multiset α} (hs : StrictMono S) :
    ∃ U : Multiset α, U ≠ 0 ∧ (∃ i, S i + U = S (i+1)) ∧
      ∀ n : ℕ, ∃ j, S 0 + n • U ≤ S j := by
  let D := fun i => S (i+1) - S i
  have sum (i : ℕ) : S i + D i = S (i+1) :=
    (add_comm _ _).trans (Multiset.sub_add_cancel (hs.monotone (Nat.le_succ i)))
  obtain ⟨g,hg⟩ := increasing_subseq D
  refine ⟨D (g 0),?_,⟨_,sum _⟩,fun n => ⟨g n,?_⟩⟩
  · intro h0
    have e := sum (g 0)
    rw [h0,add_zero] at e
    exact (hs (Nat.lt_succ_self _)).ne e
  · induction n with
    | zero => simpa using hs.monotone (Nat.zero_le (g 0))
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      calc
        _ ≤ S (g n) + D (g n) := add_le_add ih (hg (Nat.zero_le n))
        _ = S (g n + 1) := sum _
        _ ≤ S (g (n+1)) := hs.monotone (g.strictMono (Nat.lt_succ_self _))

private theorem divisible_multiset {s : Multiset α} {k : ℕ} (h : ∀ a, k ∣ s.count a) :
    ∃ t : Multiset α, s = k • t := by
  let v := fun a => s.count a / k
  let f : α →₀ ℕ := Finsupp.equivFunOnFinite.symm v
  refine ⟨Finsupp.toMultiset f, Multiset.ext.mpr fun a => ?_⟩
  rw [Multiset.count_nsmul,Finsupp.count_toMultiset]
  have hf : f a = v a := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply v) a
  rw [hf]
  exact (Nat.mul_div_cancel' (h a)).symm

end Dickson

section Wide

variable [Fintype R] [DecidableEq R] {k : ℕ} [NeZero k]

omit [Fintype R] [DecidableEq R] in
private theorem charge_mul (m : ℕ) (S : Multiset (R → Bool)) :
    charge (m • S) = m • charge S := by
  simp [charge,Multiset.map_nsmul,Multiset.sum_nsmul]

private theorem k_copies (hc : Fintype.card R = 2*k) (S : Multiset (R → Bool))
    (hg : good (k • S)) (hz : charge (k • S) = 0) : 0 ∈ flows (k • S) := by
  have ht : good S := fun a ha => hg _ (Multiset.mem_nsmul.mpr ⟨NeZero.ne k,ha⟩)
  have he : charge S = 0 := by
    funext x
    have hh := congrFun hz x
    rw [charge_mul,Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast NeZero.ne k)
  obtain ⟨A,hA⟩ := as_table S
  rw [← hA] at ht he ⊢
  obtain ⟨v,hv⟩ := some_choice ht
  have hneg := rotate_table hc ht he hv
  rw [flows_mul]
  have eq : k = (k - 1) + 1 := by have := NeZero.pos k; omega
  nth_rw 1 [eq]
  rw [add_smul,one_smul]
  exact Set.mem_add.mpr ⟨_,hneg,_,hv,neg_add_cancel _⟩

private theorem wide [Nonempty R] (hc : Fintype.card R = 2*k) :
    ∃ n : ℕ, ∀ S : Multiset (R → Bool), n ≤ S.card → good S → charge S = 0 → 0 ∈ flows S := by
  classical
  by_contra! hh
  let bad := fun S : Multiset (R → Bool) => good S ∧ charge S = 0 ∧ 0 ∉ flows S
  obtain ⟨S,hs,hb,hr⟩ := residue_chain (P := bad) k hh
  obtain ⟨U,hne,⟨i,hi⟩,hu⟩ := repeated_difference hs
  have hz := (hb (i+1)).2.1
  have hg := (hb (i+1)).1
  rw [← hi,charge_add,(hb i).2.1,zero_add] at hz
  rw [← hi,good_add] at hg
  obtain ⟨c,ht⟩ := absorb hne hg.2 hz (hb 0).1 (hb 0).2.1
  let n := k * c
  have hcn : c ≤ n := Nat.le_mul_of_pos_left _ (NeZero.pos _)
  obtain ⟨j,hj⟩ := hu n
  obtain ⟨V,hV⟩ := Multiset.le_iff_exists_add.mp hj
  have hdiv (a) : k ∣ V.count a := by
    have he := hr 0 j a
    rw [hV,Multiset.count_add,Multiset.count_add,Multiset.count_nsmul] at he
    unfold n at he
    rw [mul_assoc,add_assoc,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at he
    exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr he
  obtain ⟨T,rfl⟩ := divisible_multiset hdiv
  obtain ⟨hg',hz',hn⟩ := hb j
  rw [hV,good_add] at hg'
  rw [hV,charge_add,charge_add,(hb 0).2.1,charge_mul,hz,smul_zero,zero_add,zero_add] at hz'
  rw [hV] at hn
  exact hn (merge (ht n hcn) (k_copies hc T hg'.2 hz'))

end Wide

/-- At each fixed positive even height, every sufficiently wide balanced
table has an exact integral solution. The argument here is qualitative. -/
theorem all_large_widths (m : ℕ) (hm : 0 < m) (em : Even m) :
    ∃ n₀, ∀ n : ℕ, n₀ ≤ n → ∀ A : Fin n → Fin m → Bool,
      (∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m) →
      (∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) →
      ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
        ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
               (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  obtain ⟨k,hk⟩ := em
  have : NeZero k := ⟨by omega⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨n₀,h⟩ := wide (k := k) (R := Fin m) (by rw [Fintype.card_fin]; omega)
  exact ⟨n₀,fun n hn A hc hr => (flows_iff _).mp (h _ (by simpa using hn)
    ((good_iff _).mpr (by simpa using hc)) ((charge_iff _).mpr (by simpa using hr)))⟩

/-! ### Odd cuts of the fractional rectangle cover

Here i,j index rows, x,y index positions. For i,j with r disagreements
of either sign put weight 1/(k*r) on each alternating rectangle between
the two rows, where the table has 2*k rows. Count row pairs twice.
The odd-set calculation is entirely rational.
-/

namespace OddCut

private def z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem zxor (a b : Bool) : z (a ^^ b) = z a + z b := by cases a <;> cases b <;> decide

private def parity [Fintype R] (a : R → Bool) := ∑ x, z (a x)

private def total [Fintype I] [Fintype R] (S : I → R → Bool) := ∑ i, parity (S i)

private def bits [Fintype R] (a : R → Bool) : Finset R := univ.filter fun x => a x = true

private theorem parity_card [Fintype R] (a : R → Bool) :
    parity a = ((bits a).card : ZMod 2) := by simp [parity,z,bits,sum_boole]

private theorem odd_of_bit {n : ℕ} (h : (n : ZMod 2) = 1) : Odd n := by
  rw [Nat.odd_iff,← ZMod.val_natCast, h]
  rfl

private theorem twice_zero (u : ZMod 2) : u + u = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem parity_xor [Fintype R] (a b : R → Bool) :
    parity (fun x => a x ^^ b x) = parity a + parity b := by
  simp only [parity,zxor,sum_add_distrib]

private theorem total_xor [Fintype I] [Fintype R] (S T : I → R → Bool) :
    total (fun i x => S i x ^^ T i x) = total S + total T := by
  simp only [total,parity_xor,sum_add_distrib]

private theorem parity_const [Fintype R] (hn : Even (Fintype.card R)) (b : Bool) :
    parity (fun _ : R => b) = 0 := by
  rw [parity,sum_const,card_univ]
  obtain ⟨k,hk⟩ := hn
  rw [hk,add_smul,twice_zero]

private def well [Fintype I] [Fintype R] (M : I → R → Bool) (k : ℕ) : Prop :=
  Fintype.card I = 2*k ∧ Even (Fintype.card R) ∧
  (∀ i, 2*(bits (M i)).card = Fintype.card R) ∧
  ∀ x, (bits (fun i => M i x)).card = k

private def plus [Fintype R] (M : I → R → Bool) (i j : I) : Finset R :=
  univ.filter (fun x => M i x = true ∧ M j x = false)

private def xorAt (S : I → R → Bool) (i j : I) (x : R) := S i x ^^ S j x

private def flags [Fintype R] (M S : I → R → Bool) (i j : I) : ℕ :=
  ((plus M i j).filter (fun x => xorAt S i j x = true)).card

private def cost (r a b : ℕ) : ℚ := (a : ℚ) + b - 2*a*b/r

private def wt [Fintype R] (M S : I → R → Bool) (i j : I) : ℚ :=
  cost (plus M i j).card (flags M S i j) (flags M S j i)

section Counts

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {k : ℕ}

private theorem well.minus (h : well M k) (x : R) :
    (univ.filter (fun i => M i x = false)).card = k := by
  have he := card_filter_add_card_filter_not (s := univ) (fun i => M i x = true)
  have hh := h.2.2.2 x
  unfold bits at hh
  simp only [Bool.not_eq_true,card_univ,hh,h.1] at he
  omega

private theorem well.same (h : well M k) (i j : I) :
    (plus M i j).card = (plus M j i).card := by
  classical
  have eq (u v : I) : plus M u v = bits (M u) \ bits (M v) := by
    ext; simp [plus,bits]
  have ha := card_sdiff_add_card_inter (bits (M i)) (bits (M j))
  have hb := card_sdiff_add_card_inter (bits (M j)) (bits (M i))
  rw [inter_comm] at hb
  have hi := h.2.2.1 i
  have hj := h.2.2.1 j
  rw [eq,eq]
  omega

private theorem well.symm (h : well M k) (S : I → R → Bool) (i j) :
    wt M S j i = wt M S i j := by
  rw [wt,wt,h.same i j]
  unfold cost
  ring

private theorem well.par (h : well M k) (i j) : parity (M i) = parity (M j) := by
  rw [parity_card,parity_card]
  congr 1
  have hi := h.2.2.1 i
  have hj := h.2.2.1 j
  omega

private theorem well.total_zero (h : well M k) : total M = 0 := by
  rw [total,show (fun i => parity (M i)) = fun _ : I => ((Fintype.card R / 2 : ℕ) : ZMod 2) by
    funext i
    rw [parity_card]
    exact congrArg Nat.cast (by have := h.2.2.1 i; omega)]
  rw [sum_const,card_univ,h.1,two_mul,add_smul,twice_zero]

private theorem well.col_count (h : well M k) (x : R) (b : Bool) :
    (univ.filter (fun i => M i x = b)).card = k := by
  cases b
  · exact h.minus _
  · exact h.2.2.2 _

private theorem well.bounds (h : well M k) (S : I → R → Bool) (i j) :
    flags M S i j ≤ (plus M i j).card ∧ flags M S j i ≤ (plus M i j).card :=
  ⟨card_filter_le _ _,(card_filter_le _ _).trans (h.same j i).le⟩

end Counts

section Scalar

variable {r a b : ℕ}

private theorem flip_cost (ha : a ≤ r) (hb : b ≤ r) :
    cost r (r-a) (r-b) = cost r a b := by
  by_cases hr : r = 0
  · subst r
    simp [show a = 0 by omega,show b = 0 by omega]
  unfold cost
  rw [Nat.cast_sub ha,Nat.cast_sub hb]
  field_simp
  ring

private theorem cost_abs (ha : a ≤ r) (hb : b ≤ r) :
    |(a : ℚ) - b| ≤ cost r a b := by
  by_cases hr : r = 0
  · subst r
    simp [show a = 0 by omega,show b = 0 by omega,cost]
  have h : (0 : ℚ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr
  have ha' : (a : ℚ) ≤ r := by exact_mod_cast ha
  have hb' : (b : ℚ) ≤ r := by exact_mod_cast hb
  rw [abs_le]
  unfold cost
  constructor <;> field_simp <;> nlinarith

private theorem cost_gap (ha : a ≤ r) (hb : b ≤ r) (h1 : 0 < a + b)
    (h2 : a+b < r+r) : 1 ≤ cost r a b := by
  by_cases he : a = b
  · subst b
    have hp : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    have h : (1 : ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hl : (a : ℚ) + 1 ≤ r := by exact_mod_cast (show a + 1 ≤ r by omega)
    unfold cost
    field_simp
    nlinarith
  apply le_trans _ (cost_abs ha hb)
  rcases lt_or_gt_of_ne he with h|h
  · have hh : (a : ℚ) + 1 ≤ b := by exact_mod_cast h
    exact (le_abs.mpr (Or.inr (by linarith)))
  · have hh : (b : ℚ) + 1 ≤ a := by exact_mod_cast h
    exact (le_abs.mpr (Or.inl (by linarith)))

end Scalar

private def calm (M S : I → R → Bool) (i j : I) :=
  ∃ b : Bool, ∀ x, M i x ≠ M j x → xorAt S i j x = b

private theorem calm.symm {M S : I → R → Bool} {i j} (h : calm M S i j) :
    calm M S j i := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun x hx => (Bool.xor_comm _ _).trans (hb x hx.symm)⟩

private theorem calm.const {M S : I → R → Bool} {i j} (h : calm M S i j)
    {x y : R} (hx : M i x ≠ M j x) (hy : M i y ≠ M j y) :
    xorAt S i j x = xorAt S i j y := by
  obtain ⟨b,hb⟩ := h
  exact (hb _ hx).trans (hb _ hy).symm

private theorem xor_symm (S : I → R → Bool) (i j : I) (x : R) :
    xorAt S j i x = xorAt S i j x := Bool.xor_comm _ _

private theorem bool_swap (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_add (S T : I → R → Bool) (i j : I) (x : R) :
    xorAt (fun u v => S u v ^^ T u v) i j x = (xorAt S i j x ^^ xorAt T i j x) :=
  bool_swap _ _ _ _

section Bad
variable [Fintype I] [Fintype R] {M S T : I → R → Bool} {k : ℕ} {i j : I}

omit [Fintype I] in
private theorem flags_flip (h : ∀ x, M i x ≠ M j x →
    xorAt T i j x = !(xorAt S i j x)) :
    flags M T i j = (plus M i j).card - flags M S i j := by
  let p := fun x => xorAt S i j x = true
  have eq : ((plus M i j).filter (fun x => xorAt T i j x = true)) =
      (plus M i j).filter (fun x => ¬p x) := by
    apply filter_congr
    intro x hx
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    rw [h x (by simp [ha,hb])]
    simp [p]
  have e := card_filter_add_card_filter_not (s := plus M i j) p
  unfold flags
  rw [eq]
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact e)

omit [Fintype I] in
private theorem flags_same (h : ∀ x, M i x ≠ M j x → xorAt T i j x = xorAt S i j x) :
    flags M T i j = flags M S i j := by
  unfold flags
  congr 1
  apply filter_congr
  intro x hx
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  rw [h x (by simp [ha,hb])]

private theorem wt_toggle (hm : well M k) (h : calm M T i j) :
    wt M (fun u v => S u v ^^ T u v) i j = wt M S i j := by
  obtain ⟨b,hb⟩ := h
  have he (x) (hx : M j x ≠ M i x) : xorAt T j i x = b :=
    (xor_symm _ _ _ _).trans (hb _ hx.symm)
  unfold wt
  cases b
  · rw [flags_same (S := S) (fun x hx => by rw [xor_add,hb x hx,Bool.xor_false]),
      flags_same (S := S) (i := j) (j := i) (fun x hx => by rw [xor_add,he x hx,Bool.xor_false])]
  · rw [flags_flip (S := S) (fun x hx => by rw [xor_add,hb x hx,Bool.xor_true]),
      flags_flip (S := S) (i := j) (j := i) (fun x hx => by rw [xor_add,he x hx,Bool.xor_true]),
      hm.same j i]
    exact flip_cost (hm.bounds S i j).1 (hm.bounds S i j).2

private theorem well.nonneg (hm : well M k) (S : I → R → Bool) (i j) : 0 ≤ wt M S i j :=
  (abs_nonneg _).trans (cost_abs (hm.bounds S i j).1 (hm.bounds S i j).2)

omit [Fintype I] in
private theorem flag_const (h : ∀ x, M i x ≠ M j x → xorAt S i j x = false) :
    flags M S i j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
  rw [h _ (by simp [ha,hb])] at hx'
  contradiction

private theorem calm_zero (hm : well M k) (h : calm M S i j) : wt M S i j = 0 := by
  have e := wt_toggle (S := S) hm h
  rw [← e]
  have he (u v : I) : flags M (fun i x => S i x ^^ S i x) u v = 0 :=
    flag_const (by simp [xorAt])
  rw [wt,he,he]
  simp [cost]

omit [Fintype I] in
private theorem fixed_flag (h : flags M S i j = 0) (x : R)
    (hi : M i x = true) (hj : M j x = false) : xorAt S i j x = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  have hn : 0 < flags M S i j :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,hj⟩,e⟩⟩
  omega

omit [Fintype I] in
private theorem full_flag (h : flags M S i j = (plus M i j).card) (x : R)
    (hi : M i x = true) (hj : M j x = false) : xorAt S i j x = true := by
  have he : (plus M i j).filter (fun x => xorAt S i j x = true) = plus M i j :=
    eq_of_subset_of_card_le (filter_subset _ _) h.ge
  exact (mem_filter.mp (he.symm ▸ (show x ∈ plus M i j from
    mem_filter.mpr ⟨mem_univ _,hi,hj⟩) :
    x ∈ (plus M i j).filter (fun u => xorAt S i j u = true))).2

private theorem cost_small (hm : well M k) (h : wt M S i j < 1) : calm M S i j := by
  obtain ⟨ha,hb⟩ := hm.bounds S i j
  by_cases h0 : flags M S i j + flags M S j i = 0
  · refine ⟨false, fun x hx => ?_⟩
    cases ei : M i x <;> cases ej : M j x
    · exact (hx (ei.trans ej.symm)).elim
    · rw [xor_symm S j i]; exact fixed_flag (by omega) x ej ei
    · exact fixed_flag (by omega) x ei ej
    · exact (hx (ei.trans ej.symm)).elim
  have h1 : flags M S i j + flags M S j i ≥ (plus M i j).card + (plus M i j).card :=
    le_of_not_gt fun ht => h.not_ge (cost_gap ha hb (by omega) ht)
  have hh := hm.same i j
  refine ⟨true,fun x hx => ?_⟩
  cases ei : M i x <;> cases ej : M j x
  · exact (hx (ei.trans ej.symm)).elim
  · rw [xor_symm S j i]; exact full_flag (by omega) x ej ei
  · exact full_flag (by omega) x ei ej
  · exact (hx (ei.trans ej.symm)).elim

end Bad

/-! ### Normalizing a hypothetical odd cut of weight below one -/

private def nbr [Fintype I] [Fintype R] (M S : I → R → Bool) (i : I) : Finset I :=
  univ.filter (fun j => 1 ≤ wt M S i j)

private def deg [Fintype I] [Fintype R] (M S : I → R → Bool) (i : I) := (nbr M S i).card

private def sparse [Fintype I] [Fintype R] (M S : I → R → Bool) (k : ℕ) :=
  well M k ∧ total S = 1 ∧ (∑ i, ∑ j, wt M S i j) < 2*(k : ℚ)

private def rooted (M S : I → R → Bool) (h : I) :=
  (∀ x, S h x = false) ∧ (∀ i x, M i x ≠ M h x → S i x = false)

section Normalize

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {k : ℕ} {i j h : I}

private theorem well.edge (hm : well M k) (S : I → R → Bool) (i j) :
    j ∈ nbr M S i ↔ ¬ calm M S i j := by
  simp only [nbr,mem_filter,mem_univ,true_and]
  exact ⟨fun h e => by rw [calm_zero hm e] at h; norm_num at h,
    fun h => le_of_not_gt (fun e => h (cost_small hm e))⟩

private theorem edge_symm (hm : well M k) {i j} :
    j ∈ nbr M S i ↔ i ∈ nbr M S j := by
  simp only [nbr,mem_filter,mem_univ,true_and,hm.symm S i j]

private theorem clean (hm : well M k) (h0 : deg M S i = 0) (j : I) : calm M S i j := by
  by_contra hn
  have : 0 < deg M S i := card_pos.mpr ⟨j,(hm.edge _ _ _).mpr hn⟩
  omega

private theorem degree_le (hm : well M k) (S : I → R → Bool) (i) :
    (deg M S i : ℚ) ≤ ∑ j, wt M S i j := by
  have h : (deg M S i : ℚ) = ∑ _j ∈ nbr M S i, (1 : ℚ) := by simp [deg]
  rw [h]
  exact (sum_le_sum (fun j hj => (mem_filter.mp hj).2 : ∀ j ∈ nbr M S i,
    (1 : ℚ) ≤ wt M S i j)).trans (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun j _ _ => hm.nonneg _ _ _))

private theorem sparse.thin (H : sparse M S k) : ∑ i, deg M S i < 2*k := by
  have h := lt_of_le_of_lt (sum_le_sum (fun i _ => degree_le H.1 S i)) H.2.2
  exact_mod_cast h

private theorem sparse.isolated (H : sparse M S k) : ∃ i, deg M S i = 0 := by
  by_contra! hn
  have he : ∑ _i : I, 1 ≤ ∑ i, deg M S i :=
    sum_le_sum (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
  simp [H.1.1] at he
  exact H.thin.not_ge he

private theorem sparse.flip (H : sparse M S k) (T : I → R → Bool)
    (hT : ∀ i j, calm M T i j) (hz : total T = 0) :
    sparse M (fun i x => S i x ^^ T i x) k ∧
      deg M (fun i x => S i x ^^ T i x) = deg M S := by
  have eq : wt M (fun i x => S i x ^^ T i x) = wt M S :=
    funext fun i => funext fun j => wt_toggle H.1 (hT i j)
  exact ⟨⟨H.1,by rw [total_xor,H.2.1,hz,add_zero],by rw [eq]; exact H.2.2⟩,
    by funext i; simp only [deg,nbr,eq]⟩

private theorem sparse.rowFlip (H : sparse M S k) (f : I → Bool) :
    sparse M (fun i x => S i x ^^ f i) k ∧ deg M (fun i x => S i x ^^ f i) = deg M S := by
  apply H.flip (fun i _ => f i)
  · exact fun i j => ⟨_,fun _ _ => rfl⟩
  · simp only [total,parity_const H.1.2.1,sum_const_zero]

private theorem sparse.colFlip (H : sparse M S k) (f : R → Bool) :
    sparse M (fun i x => S i x ^^ f x) k ∧ deg M (fun i x => S i x ^^ f x) = deg M S := by
  apply H.flip (fun _ x => f x)
  · exact fun i j => ⟨false,fun x _ => Bool.xor_self _⟩
  · rw [total,sum_const,card_univ,H.1.1,two_mul,add_smul,twice_zero]

private theorem root_exists (H : sparse M S k) :
    ∃ T h, sparse M T k ∧ deg M T h = 0 ∧ rooted M T h := by
  obtain ⟨a,ha⟩ := H.isolated
  let T := fun i x => S i x ^^ S a x
  obtain ⟨ht,hd⟩ := H.colFlip (S a)
  have ht0 (x) : T a x = false := Bool.xor_self _
  have ht1 : deg M T a = 0 := by rw [← ha]; exact congrFun hd a
  have ex (i) : ∃ b, ∀ x, M i x ≠ M a x → T i x = b := by
    obtain ⟨b,hb⟩ := (clean H.1 ht1 i).symm
    refine ⟨b,fun x hx => ?_⟩
    simpa only [xorAt,ht0,Bool.xor_false] using hb x hx
  choose f hf using ex
  classical
  let g := fun i => if i = a then false else f i
  obtain ⟨hv,hg⟩ := ht.rowFlip g
  refine ⟨_,a,hv,by rw [hg];exact ht1,fun x => ?_,fun i x hx => ?_⟩
  · simp [g]
  · have ne : i ≠ a := by rintro rfl; contradiction
    change (T i x ^^ g i) = false
    simp [g,ne,hf i x hx]


private theorem common_opposites (hm : well M k) (x y : R) (b c : Bool)
    (D : Finset I) (hd : ∀ j ∈ D, M j x = b ∧ M j y = c) :
    D.card ≤ (univ.filter (fun j => M j x ≠ b ∧ M j y ≠ c)).card := by
  classical
  let U := univ.filter (fun j => M j x ≠ b)
  let V := univ.filter (fun j => M j y ≠ c)
  have h1 : U.card = k := by simpa [U,Bool.eq_not_iff] using hm.col_count x (!b)
  have h2 : V.card = k := by simpa [V,Bool.eq_not_iff] using hm.col_count y (!c)
  have hs : D ⊆ (U ∪ V)ᶜ := by
    intro j hj
    simp [U,V,(hd _ hj).1,(hd _ hj).2]
  rw [filter_and]
  change D.card ≤ (U ∩ V).card
  have he := card_le_card hs
  rw [card_compl,hm.1] at he
  have := card_union_add_card_inter U V
  omega

private theorem split_bound (hm : well M k) (hh : deg M S h = 0)
    (zero : ∀ x, S h x = false) {x y : R} (hx : M i x = M h x)
    (hy : M i y = M h y) (hne : S i x ≠ S i y)
    (D : Finset I) (hd : ∀ j ∈ D, M j x = M h x ∧ M j y = M h y) :
    D.card ≤ deg M S i := by
  refine (common_opposites hm x y _ _ D hd).trans (card_le_card ?_)
  intro l hl
  obtain ⟨h1,h2⟩ := (mem_filter.mp hl).2
  apply (hm.edge _ _ _).mpr
  intro he
  have he1 := ((clean hm hh l).symm).const h1 h2
  have he2 := he.symm.const (show M l x ≠ M i x by rwa [hx]) (show M l y ≠ M i y by rwa [hy])
  simp only [xorAt,zero,Bool.xor_false] at he1 he2
  rw [he1] at he2
  exact hne (by revert he2; cases S l y <;> simp)

private theorem agree_const (hm : well M k) (hh : deg M S h = 0)
    (zero : ∀ x, S h x = false) (hi : deg M S i ≤ 1)
    {x y : R} (hx : M i x = M h x) (hy : M i y = M h y) : S i x = S i y := by
  classical
  by_cases he : i = h
  · subst i; rw [zero,zero]
  by_contra hn
  have hl := split_bound hm hh zero hx hy hn ({i,h} : Finset I)
    (by intro j hj; simp at hj; rcases hj with rfl|rfl <;> simp [hx,hy])
  rw [card_pair he] at hl
  omega

private theorem parity_agree (hm : well M k) (hr : rooted M S h)
    (hh : ∀ x y, M i x = M h x → M i y = M h y → S i x = S i y) :
    parity (S i) = 0 := by
  by_cases he : ∃ x, S i x = true
  case neg =>
    push Not at he
    exact sum_eq_zero fun x _ => by simp [z,he x]
  obtain ⟨x,hx⟩ := he
  have ex : M i x = M h x := by
    by_contra hn
    rw [hr.2 i x hn] at hx
    contradiction
  have eq : S i = fun y => (M i y ^^ M h y) ^^ true := by
    funext y
    by_cases hy : M i y = M h y
    · rw [hh y x hy ex,hx,hy]; simp
    · rw [hr.2 i y hy,Bool.xor_iff_ne.mpr hy]; decide
  rw [eq, parity_xor _ (fun _ => true),parity_const hm.2.1 true,
    parity_xor (M i) (M h),hm.par i h,twice_zero,add_zero]

private theorem sparse.max_deg (H : sparse M S k) (i : I) :
    deg M S i ≤ (univ.filter (fun j => deg M S j = 0)).card := by
  classical
  let Z := univ.filter (fun j => deg M S j = 0)
  by_cases h : deg M S i = 0
  · rw [h]; exact Nat.zero_le _
  have hm : i ∈ Zᶜ := by simp [Z,h]
  have hle : ∑ _ ∈ Zᶜ.erase i, 1 ≤ ∑ j ∈ Zᶜ.erase i, deg M S j := by
    apply sum_le_sum
    intro j hj
    have : j ∈ Zᶜ := mem_of_mem_erase hj
    simp [Z] at this
    omega
  have ht := H.thin
  rw [← sum_add_sum_compl Z,← add_sum_erase _ _ hm] at ht
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hm,card_compl,H.1.1] at hle
  change deg M S i ≤ Z.card
  omega

private theorem other_clean (H : sparse M S k) (hh : deg M S h = 0) (hr : rooted M S h) :
    ∃ j, deg M S j = 0 ∧ (∃ x, M j x = M h x) ∧ (∃ y, M j y ≠ M h y) := by
  classical
  have ex : ∃ i, parity (S i) ≠ 0 := by
    by_contra! hn
    have he : total S = 0 := sum_eq_zero fun _ _ => hn _
    exact zero_ne_one (he.symm.trans H.2.1)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨x,y,hx,hy,hne⟩ : ∃ x y, M i x = M h x ∧ M i y = M h y ∧ S i x ≠ S i y := by
    by_contra! hn
    exact hi (parity_agree H.1 hr hn)
  let Z := univ.filter (fun j => deg M S j = 0)
  have hi' : i ∉ Z := by
    intro he
    exact hne (agree_const H.1 hh hr.1 ((mem_filter.mp he).2.le.trans (Nat.zero_le 1)) hx hy)
  have ex' : ∃ j ∈ Z, ∃ y, M j y ≠ M h y := by
    by_contra! hn
    have hl := split_bound H.1 hh hr.1 hx hy hne (insert i Z) (by
      intro j hj
      rcases mem_insert.mp hj with rfl|e
      · exact ⟨hx,hy⟩
      exact ⟨hn j e x,hn j e y⟩)
    rw [card_insert_of_notMem hi'] at hl
    exact (Nat.not_succ_le_self _) (hl.trans (H.max_deg i))
  obtain ⟨j,hj,y',hy'⟩ := ex'
  have hj' := (mem_filter.mp hj).2
  refine ⟨j,hj',?_,y',hy'⟩
  by_contra! hn
  have hi1 : M i x ≠ M j x := by rw [hx]; exact (hn _).symm
  have hi2 : M i y ≠ M j y := by rw [hy]; exact (hn _).symm
  have he := (clean H.1 hj' i).symm.const hi1 hi2
  exact hne (by simpa [xorAt,hr.2 j x (hn x),hr.2 j y (hn y)] using he)


private theorem second_zero (H : sparse M S k) (hh : deg M S h = 0) (hr : rooted M S h)
    (hj : deg M S j = 0) :
    ∃ T, sparse M T k ∧ rooted M T h ∧ (∀ x, T j x = false) ∧ deg M T = deg M S := by
  classical
  by_cases he : ∃ x, S j x = true
  case neg =>
    push Not at he
    exact ⟨S,H,hr,fun x => Bool.eq_false_iff.mpr (he x),rfl⟩
  obtain ⟨x,hx⟩ := he
  have hne : j ≠ h := by rintro rfl; rw [hr.1] at hx; contradiction
  have ex : M j x = M h x := by
    by_contra hn
    rw [hr.2 j x hn] at hx
    contradiction
  let b := fun i => if i = h then false else true
  have heM : ∀ i j, calm M M i j := fun _ _ => ⟨true,fun _ => Bool.xor_iff_ne.mpr⟩
  obtain ⟨h1,e1⟩ := H.flip M heM H.1.total_zero
  obtain ⟨h2,e2⟩ := h1.colFlip (M h)
  obtain ⟨h3,e3⟩ := h2.rowFlip b
  refine ⟨_,h3,⟨?_,?_⟩,?_,e3.trans (e2.trans e1)⟩
  · intro y
    simp [b,hr.1]
  · intro i y hiy
    have ine : i ≠ h := by rintro rfl; contradiction
    simp [hr.2 i y hiy,b,ine,Bool.xor_iff_ne.mpr hiy]
  · intro y
    by_cases hy : M j y = M h y
    · have ht := agree_const H.1 hh hr.1 (i := j) (by omega) hy ex
      simp [ht,hx,hy,b,hne]
    · simp [hr.2 j y hy,b,hne,Bool.xor_iff_ne.mpr hy]

private theorem two_bits (a b c d : Bool) (h : a ≠ b) (h' : c ≠ d)
    (x y : Bool) (h1 : x = a → y = c) (h2 : x = b → y = d) : (x ^^ y) = (a ^^ c) := by
  revert h h' h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;> decide

private theorem low_rule (hm : well M k) (hh : deg M S h = 0)
    (hz : ∀ x, S h x = false) (hi : deg M S i ≤ 1)
    {x y : R} (he : (M i x ^^ M h x) = (M i y ^^ M h y)) : S i x = S i y := by
  cases e : M i x ^^ M h x
  · rw [e] at he
    exact agree_const hm hh hz hi (by simpa using e) (by simpa using he.symm)
  · rw [e] at he
    have t := (clean hm hh i).symm.const (Bool.xor_iff_ne.mp e) (Bool.xor_iff_ne.mp he.symm)
    simpa [xorAt,hz] using t

private theorem low_same (hm : well M k) (hh : deg M S h = 0) (hr : rooted M S h)
    (hj : deg M S j = 0) (hz : ∀ x, S j x = false)
    (ha : ∃ x, M j x = M h x) (hb : ∃ x, M j x ≠ M h x)
    (hi : deg M S i ≤ 1) (x y : R) : S i x = S i y := by
  by_contra hn
  let A := fun t => M i t ^^ M h t
  let B := fun t => M i t ^^ M j t
  have hs {u v} (e : S i u ≠ S i v) : A u ≠ A v ∧ B u ≠ B v :=
    ⟨fun h => e (low_rule hm hh hr.1 hi h),fun h => e (low_rule hm hj hz hi h)⟩
  have h0 (t : R) : (A t ^^ B t) = (M h t ^^ M j t) := by
    unfold A B
    rw [bool_swap, Bool.xor_self,Bool.false_xor]
  have ht (t : R) : (M h t ^^ M j t) = (A x ^^ B x) := by
    rw [← h0]
    apply two_bits _ _ _ _ (hs hn).1 (hs hn).2
    · intro e
      have hne : S i t ≠ S i y := by rw [low_rule hm hh hr.1 hi e]; exact hn
      exact (Bool.eq_not_iff.mpr (hs hne).2).trans (Bool.eq_not_iff.mpr (hs hn).2).symm
    · intro e
      have hne : S i x ≠ S i t := by rw [low_rule hm hh hr.1 hi e]; exact hn
      exact (Bool.eq_not_iff.mpr (Ne.symm (hs hne).2)).trans
        (Bool.eq_not_iff.mpr (Ne.symm (hs hn).2)).symm
  obtain ⟨r,h1⟩ := ha
  obtain ⟨s,h2⟩ := hb
  have he := (ht r).trans (ht s).symm
  rw [h1,Bool.xor_self,Bool.xor_iff_ne.mpr (Ne.symm h2)] at he
  contradiction

private def normalizedMarks (M S : I → R → Bool) : Prop :=
  (∀ i j x, M i x ≠ M j x → S i x = true → S j x = false) ∧
  ∀ i x, S i x = true → 2 ≤ deg M S i

private theorem normalize (H : sparse M S k) :
    ∃ T, sparse M T k ∧ normalizedMarks M T := by
  classical
  obtain ⟨U,u,hu,hu0,hr⟩ := root_exists H
  obtain ⟨v,hv0,ha,hb⟩ := other_clean hu hu0 hr
  obtain ⟨T,ht,hr',hv,he⟩ := second_zero hu hu0 hr hv0
  have low (i) (h : deg M T i ≤ 1) := low_same ht.1 (he ▸ hu0) hr'
    (he ▸ hv0) hv ha hb h
  let f := fun i => decide (deg M T i ≤ 1 ∧ ∃ x, T i x = true)
  obtain ⟨hf,hd⟩ := ht.rowFlip f
  have hit (i x) (e : (T i x ^^ f i) = true) : T i x = true ∧ 2 ≤ deg M T i := by
    by_cases hl : deg M T i ≤ 1
    · have hx : (∃ y, T i y = true) ↔ T i x = true :=
        ⟨by rintro ⟨y,hy⟩; rwa [low i hl x y],fun h => ⟨x,h⟩⟩
      simp [f,hl,hx] at e
    · simp [f,hl] at e
      exact ⟨e,by omega⟩
  refine ⟨_,hf,?_,?_⟩
  · intro i j x hne hi
    apply Bool.eq_false_iff.mpr
    intro hj
    have h1 : M i x = M u x := by
      by_contra h
      exact Bool.false_ne_true ((hr'.2 i x h).symm.trans (hit i x hi).1)
    have h2 : M j x = M u x := by
      by_contra h
      exact Bool.false_ne_true ((hr'.2 j x h).symm.trans (hit j x hj).1)
    exact hne (h1.trans h2.symm)
  · intro i x hi
    rw [hd]
    exact (hit i x hi).2

end Normalize

/-! ### Mutual support and odd classes -/

private def active [Fintype I] [Fintype R] (S : I → R → Bool) :=
  univ.filter fun i => (bits (S i)).Nonempty

private def shifted (M S : I → R → Bool) (i : I) := fun x => M i x ^^ S i x

private def hit (M S : I → R → Bool) (i j : I) :=
  ∃ x, M i x ≠ M j x ∧ S i x = true

section Mutual

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {k : ℕ} {i j h : I}

private theorem active_iff : i ∈ active S ↔ ∃ x, S i x = true := by
  simp [active,bits,Finset.Nonempty]

private theorem inactive (he : i ∉ active S) (x) : S i x = false :=
  Bool.eq_false_iff.mpr (fun hx => he (active_iff.mpr ⟨x,hx⟩))

private theorem normalizedMarks.degree (h : normalizedMarks M S) (hi : i ∈ active S) :
    2 ≤ deg M S i := by
  obtain ⟨x,hx⟩ := active_iff.mp hi
  exact h.2 _ _ hx

private theorem few_active (H : sparse M S k) (h : normalizedMarks M S) :
    (active S).card < k := by
  have le : (∑ _ ∈ active S, 2) ≤ ∑ i, deg M S i :=
    (sum_le_sum (fun i hi => h.degree (i := i) hi)).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => Nat.zero_le _)
  rw [sum_const,smul_eq_mul] at le
  have := H.thin
  omega


private theorem friendly (H : sparse M S k) (h : normalizedMarks M S)
    (hi : i ∈ active S) (hj : j ∈ active S) (ne : i ≠ j) (x : R)
    (hx : M i x = M j x ∨ j ∈ nbr M S i) :
    ∃ l, l ∉ active S ∧ M l x ≠ M i x ∧ calm M S i l ∧ calm M S j l := by
  classical
  let A := active S
  let Z := univ.filter (fun l => M l x ≠ M i x)
  let B := Z \ A
  let U : Finset I := {i,j}
  have h2 : U.card = 2 := card_pair ne
  have hu : U ⊆ A := by
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact hi
    rw [mem_singleton] at hl
    exact hl.symm ▸ hj
  have hdis : Disjoint A B := disjoint_sdiff
  have hZ : Z.card = k := by simpa [Z,Bool.eq_not_iff] using H.1.col_count x (!M i x)
  have excl : i ∉ Z := by simp [Z]
  have lower : k ≤ B.card + A.card - 1 := by
    have hle : insert i (Z ∩ A) ⊆ A := insert_subset hi inter_subset_right
    have hcard := card_le_card hle
    rw [card_insert_of_notMem (by simp [excl])] at hcard
    have eq : B.card + (Z ∩ A).card = k := (card_sdiff_add_card_inter Z A).trans hZ
    omega
  by_contra! hn
  have mem (l) (hl : l ∈ B) : l ∈ nbr M S i ∨ l ∈ nbr M S j := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hl
    rw [H.1.edge,H.1.edge]
    exact or_iff_not_imp_left.mpr (fun h' => hn l h2 (mem_filter.mp h1).2 (not_not.mp h'))
  have eB : B ⊆ nbr M S i ∪ nbr M S j :=
    fun l hl => mem_union.mpr (mem _ hl)
  have ge : B.card ≤ ∑ l ∈ B, deg M S l := by
    have hle (l) (hl : l ∈ B) : 1 ≤ deg M S l := by
      apply card_pos.mpr
      rcases mem _ hl with t|t
      · exact ⟨i,(edge_symm H.1).mp t⟩
      · exact ⟨j,(edge_symm H.1).mp t⟩
    simpa using sum_le_sum hle
  have gA : 2 * (A.card - 2) ≤ ∑ l ∈ A \ U, deg M S l := by
    have le : (∑ _l ∈ A \ U, 2) ≤ ∑ l ∈ A \ U, deg M S l :=
      sum_le_sum (fun l hl => h.degree (mem_sdiff.mp hl).1)
    rwa [sum_const,smul_eq_mul,card_sdiff_of_subset hu,h2,mul_comm] at le
  have htot : ∑ l ∈ A ∪ B, deg M S l < 2*k :=
    lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)) H.thin
  rw [sum_union hdis,← sum_sdiff hu,show (∑ l ∈ U, deg M S l) = deg M S i + deg M S j by
    simp [U,ne]] at htot
  have hu' := card_le_card hu
  have hle : (nbr M S i ∪ nbr M S j).card ≤ deg M S i + deg M S j := card_union_le _ _
  have hle' := card_le_card eB
  rcases hx with h0|h0
  · have hjZ : j ∉ Z := by simp [Z,h0]
    have hd : Disjoint U (Z ∩ A) := by simp [U,hjZ,excl]
    have hle'': U ∪ (Z ∩ A) ⊆ A := union_subset hu inter_subset_right
    have hcard := card_le_card hle''
    rw [card_union_of_disjoint hd] at hcard
    have eq : B.card + (Z ∩ A).card = k := (card_sdiff_add_card_inter Z A).trans hZ
    omega
  · have ht : U ⊆ nbr M S i ∪ nbr M S j := by
      have he := (edge_symm H.1).mp h0
      exact insert_subset (mem_union_right _ he) (singleton_subset_iff.mpr (mem_union_left _ h0))
    have hcard := card_le_card (union_subset ht eB)
    rw [card_union_of_disjoint (hdis.mono_left hu)] at hcard
    omega


private theorem const_zero_row {l : I} (hl : l ∉ active S) (h : calm M S i l) :
    ∃ b, ∀ x, M i x ≠ M l x → S i x = b := by
  obtain ⟨b,hb⟩ := h
  exact ⟨b,fun x hx => by simpa [xorAt,inactive hl] using hb x hx⟩

private theorem force_one {l : I} {a b : Bool}
    (h : normalizedMarks M S) (hx : hit M S i j)
    (ha : ∀ x, M i x ≠ M l x → S i x = a)
    (hb : ∀ x, M j x ≠ M l x → S j x = b)
    (he : b = true) : a = true := by
  obtain ⟨x,hx,hm⟩ := hx
  by_cases e : M i x = M l x
  · have hh := hb x (by rwa [← e, ne_comm])
    rw [h.1 i j x hx hm,he] at hh
    contradiction
  exact (ha _ e).symm.trans hm

private theorem mutual_support (H : sparse M S k) (h : normalizedMarks M S)
    (hx : hit M S i j) (hy : hit M S j i) : shifted M S i = shifted M S j := by
  have hx' := hx
  have hy' := hy
  obtain ⟨x,hx0,hx1⟩ := hx
  obtain ⟨y,_,hy1⟩ := hy
  have hi := active_iff.mpr (show ∃ z, S i z = true from ⟨x,hx1⟩)
  have hj := active_iff.mpr (show ∃ z, S j z = true from ⟨y,hy1⟩)
  have ne : i ≠ j := by rintro rfl; exact hx0 rfl
  funext z
  by_cases h0 : M i z = M j z
  · obtain ⟨l,hl,hop,hil,hjl⟩ := friendly H h hi hj ne z (Or.inl h0)
    obtain ⟨a,ha⟩ := const_zero_row hl hil
    obtain ⟨b,hb⟩ := const_zero_row hl hjl
    have he : a = b := by
      have h1 := force_one h hx' ha hb
      have h2 := force_one h hy' hb ha
      revert h1 h2
      cases a <;> cases b <;> decide
    unfold shifted
    rw [ha z (Ne.symm hop),hb z (by rw [← h0]; exact Ne.symm hop),he,h0]
  have hmark : S i z ≠ S j z := by
    intro he
    have ei : S i z = false := by
      apply Bool.eq_false_iff.mpr
      intro t
      rw [h.1 i j z h0 t,t] at he
      contradiction
    have ej := he.symm.trans ei
    have bad : j ∈ nbr M S i := by
      apply (H.1.edge _ _ _).mpr
      intro hc
      have h1 := hc.const hx0 h0
      rw [xorAt,xorAt,h.1 i j x hx0 hx1,hx1,ei,ej] at h1
      contradiction
    obtain ⟨l,hl,hop,hil,hjl⟩ := friendly H h hi hj ne x (Or.inr bad)
    obtain ⟨a,ha⟩ := const_zero_row hl hil
    obtain ⟨b,hb⟩ := const_zero_row hl hjl
    have ha' := (ha x (Ne.symm hop)).symm.trans hx1
    have hb' := force_one h hy' hb ha ha'
    by_cases e : M i z = M l z
    · rw [hb z (by rwa [← e, ne_comm]),hb'] at ej; contradiction
    · rw [ha z e,ha'] at ei; contradiction
  unfold shifted
  revert h0 hmark
  cases M i z <;> cases M j z <;> cases S i z <;> cases S j z <;> decide

end Mutual

private def groupAt [Fintype I] [Fintype R] (M S : I → R → Bool) (B : R → Bool) :=
  univ.filter fun i => ∀ x, shifted M S i x = B x

private def diffset [Fintype R] (M : I → R → Bool) (B : R → Bool) (i : I) :=
  bits (fun x => M i x ^^ B x)

private def gap [DecidableEq R] (P : I → Finset R) (i j : I) := (P i \ P j).card

private def load [Fintype I] [DecidableEq I] (W : I → I → ℚ) (C : Finset I) (i : I) :=
  ∑ j ∈ Cᶜ, W i j

section OddClass

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {B : R → Bool}
  {k : ℕ} {i j : I}

private theorem same_shift (hi : i ∈ groupAt M S B) (x) :
    B x = (M i x ^^ S i x) := ((mem_filter.mp hi).2 x).symm

omit [Fintype I] in
private theorem diff_mem {x : R} : x ∈ diffset M B i ↔ M i x ≠ B x := by
  simp [diffset,bits]

private theorem mark_set (hi : i ∈ groupAt M S B) :
    diffset M B i = bits (S i) := by
  ext x
  rw [diff_mem,same_shift hi]
  simp [bits]
  cases M i x <;> cases S i x <;> decide

private theorem selected_class (H : sparse M S k) :
    ∃ B : R → Bool, Odd (groupAt M S B).card ∧ ∀ l, Odd (diffset M B l).card := by
  classical
  have he := sum_fiberwise univ (shifted M S) (fun i => parity (S i))
  have ht : (∑ B, ∑ i ∈ groupAt M S B, parity (S i)) = 1 := by
    rw [← H.2.1,total,← he]
    apply sum_congr rfl
    intro b _
    simp [groupAt,funext_iff]
  obtain ⟨B,_,hB⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  obtain ⟨i,hi,hpi⟩ := exists_ne_zero_of_sum_ne_zero hB
  have hp (l : I) : ((diffset M B l).card : ZMod 2) = 1 := by
    have eq : ((diffset M B l).card : ZMod 2) = ((diffset M B i).card : ZMod 2) := by
      unfold diffset
      rw [← parity_card,← parity_card,parity_xor,parity_xor,H.1.par l i]
    rw [eq,mark_set hi,← parity_card]
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hpi
  have one (l) (hl : l ∈ groupAt M S B) : parity (S l) = 1 := by
    rw [parity_card,← mark_set hl]
    exact hp _
  rw [sum_congr rfl one,sum_const,nsmul_eq_mul,mul_one] at hB
  exact ⟨B,odd_of_bit ((show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ hB),
    fun l => odd_of_bit (hp l)⟩

private theorem internal_zero (hm : well M k) (hi : i ∈ groupAt M S B)
    (hj : j ∈ groupAt M S B) : wt M S i j = 0 := by
  apply calm_zero hm
  refine ⟨true,fun x hne => ?_⟩
  have e := (same_shift hi x).symm.trans (same_shift hj x)
  unfold xorAt
  revert e hne
  cases M i x <;> cases M j x <;> cases S i x <;> cases S j x <;> decide

private theorem no_mutual (H : sparse M S k) (h : normalizedMarks M S)
    (hi : i ∈ groupAt M S B) (hj : j ∉ groupAt M S B) (hx : hit M S i j) :
    ∀ x, M i x ≠ M j x → S j x = false := by
  intro x he
  apply Bool.eq_false_iff.mpr
  intro ht
  have e := mutual_support H h hx (show hit M S j i from ⟨x,Ne.symm he,ht⟩)
  exact hj (mem_filter.mpr ⟨mem_univ _, fun y => (congrFun e.symm y).trans
    ((mem_filter.mp hi).2 _)⟩)

private theorem occurrence [DecidableEq R] (hm : well M k) (B : R → Bool) (x : R) :
    (univ.filter (fun i => x ∈ diffset M B i)).card = k := by
  simpa only [diff_mem,Bool.eq_not_iff] using hm.col_count x (!B x)

variable [DecidableEq R]

private theorem gap_plus (hm : well M k) (B : R → Bool) (i j) :
    gap (diffset M B) i j + gap (diffset M B) j i = 2*(plus M i j).card := by
  let P := diffset M B
  have eq : (P i \ P j) ∪ (P j \ P i) = plus M i j ∪ plus M j i := by
    ext x
    simp only [mem_union,P,mem_sdiff,diff_mem,plus,mem_filter,mem_univ,true_and]
    cases M i x <;> cases M j x <;> cases B x <;> decide
  have hd : Disjoint (plus M i j) (plus M j i) := by
    rw [disjoint_left]
    intro x hx hy
    have t := (mem_filter.mp hx).2.1
    rw [(mem_filter.mp hy).2.2] at t
    contradiction
  have hd' : Disjoint (P i \ P j) (P j \ P i) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  unfold gap
  rw [← card_union_of_disjoint hd',eq,card_union_of_disjoint hd,hm.same j i,two_mul]

private theorem gap_cell (hi : i ∈ groupAt M S B) (j : I) (x : R) :
    x ∈ (diffset M B i \ diffset M B j) ↔ S i x = true ∧ M i x ≠ M j x := by
  simp only [mem_sdiff,diff_mem,same_shift hi]
  cases M i x <;> cases M j x <;> cases S i x <;> decide

private theorem ext_counts (H : sparse M S k) (h : normalizedMarks M S)
    (hi : i ∈ groupAt M S B) (hj : j ∉ groupAt M S B) (hx : hit M S i j) :
    gap (diffset M B) i j = flags M S i j + flags M S j i := by
  let U := (plus M i j).filter (fun x => xorAt S i j x = true)
  let V := (plus M j i).filter (fun x => xorAt S j i x = true)
  have hd : Disjoint U V := by
    rw [disjoint_left]
    intro x ha hb
    have t := (mem_filter.mp (mem_filter.mp ha).1).2.1
    rw [(mem_filter.mp (mem_filter.mp hb).1).2.2] at t
    contradiction
  change _ = U.card + V.card
  rw [← card_union_of_disjoint hd]
  apply congrArg Finset.card
  ext x
  have hj' := no_mutual H h hi hj hx x
  rw [mem_union, gap_cell hi]
  unfold U V plus
  simp only [mem_filter,mem_univ,true_and]
  unfold xorAt
  revert hj'
  cases M i x <;> cases M j x <;> cases S i x <;> cases S j x <;> decide


private theorem gap_pos (hi : i ∈ groupAt M S B) (j : I)
    (hg : 0 < gap (diffset M B) i j) : hit M S i j := by
  obtain ⟨x,hx⟩ := card_pos.mp hg
  exact ⟨x, ((gap_cell hi j x).mp hx).2, ((gap_cell hi j x).mp hx).1⟩

private theorem ext_cost (H : sparse M S k) (h : normalizedMarks M S)
    (hi : i ∈ groupAt M S B) (hj : j ∉ groupAt M S B) :
    let s := gap (diffset M B) i j
    let t := gap (diffset M B) j i
    ((s:ℚ)*t ≤ wt M S i j * (s+(t:ℚ))) ∧
      (0 < s → 0 < t → 1 ≤ wt M S i j) := by
  let s := gap (diffset M B) i j
  let t := gap (diffset M B) j i
  let a := flags M S i j
  let b := flags M S j i
  let r := (plus M i j).card
  have he : s + t = 2*r := gap_plus H.1 _ _ _
  by_cases hs : 0 < s
  · have hcnt : s = a+b := ext_counts H h hi hj (gap_pos hi _ hs)
    constructor
    · change (s:ℚ)*t ≤ cost r a b * (s+(t:ℚ))
      have rpos : (0:ℚ) < r := by exact_mod_cast (show 0 < r by omega)
      have e : (s:ℚ) + t = 2*r := by exact_mod_cast he
      have h1 : (s:ℚ) = a+b := by exact_mod_cast hcnt
      rw [e,show (t:ℚ) = 2*r - s by linarith,h1,cost]
      field_simp
      nlinarith [sq_nonneg ((a:ℚ)-b)]
    · intro _ ht
      have hh : a+b < r+r := by change 0 < t at ht; omega
      exact cost_gap (H.1.bounds S i j).1 (H.1.bounds S i j).2
        (show a+b > 0 by omega) hh
  · have hz : gap (diffset M B) i j = 0 := Nat.eq_zero_of_not_pos hs
    simp only [hz,Nat.cast_zero, zero_mul, zero_add, lt_self_iff_false,
      false_implies,and_true]
    exact mul_nonneg (H.1.nonneg _ _ _) (by positivity)

variable [DecidableEq I]

omit [DecidableEq R] in
private theorem load_lower (H : sparse M S k) (h : normalizedMarks M S)
    (ho : ∀ l, Odd (diffset M B l).card) (hi : i ∈ groupAt M S B) :
    2 ≤ load (wt M S) (groupAt M S B) i := by
  have hact : i ∈ active S := mem_filter.mpr ⟨mem_univ _,card_pos.mp
    (by rw [← mark_set hi]; exact (ho i).pos)⟩
  have hl := (Nat.cast_le (α := ℚ)).mpr (h.degree hact)
  have hu := degree_le H.1 S i
  let C := groupAt M S B
  rw [← sum_add_sum_compl C, sum_eq_zero (fun j hj => internal_zero H.1 hi hj),
    zero_add] at hu
  exact le_trans (by simpa using hl) hu

omit [DecidableEq R] in
private theorem load_upper (H : sparse M S k) (C : Finset I) :
    (∑ i ∈ C, load (wt M S) C i) < k := by
  have le (D : Finset I) (i) : ∑ j ∈ D, wt M S i j ≤ ∑ j, wt M S i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => H.1.nonneg _ _ _
  have h1 := sum_le_sum (s := C) (fun i _ => le Cᶜ i)
  have h2 := sum_le_sum (s := Cᶜ) (fun i _ => le C i)
  have hh := H.2.2
  rw [← sum_add_sum_compl C] at hh
  have he : (∑ i ∈ Cᶜ, ∑ j ∈ C, wt M S i j) = ∑ i ∈ C, load (wt M S) C i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => H.1.symm S i j
  rw [he] at h2
  unfold load at h2 ⊢
  linarith only [h1,h2,hh]

end OddClass

section Singleton

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {B : R → Bool}
  {k : ℕ} {i j : I}

private def signed (M S : I → R → Bool) (i : I) (x : R) : ℤ :=
  if S i x then sgn (M i x) else 0

private def directed (M S : I → R → Bool) (i j : I) : ℤ :=
  ∑ x, if M i x ≠ M j x then signed M S i x else 0

private theorem directed_eq (H : sparse M S k) (h : normalizedMarks M S)
    (hi : i ∈ groupAt M S B) (hj : j ∉ groupAt M S B) (hx : hit M S i j) :
    directed M S i j = (flags M S i j : ℤ) - flags M S j i := by
  have e (u v : I) : (flags M S u v : ℤ) =
      ∑ x, if M u x = true ∧ M v x = false ∧ (S u x ^^ S v x) = true then (1:ℤ) else 0 := by
    rw [flags,plus,filter_filter,sum_boole]
    simp [xorAt,and_assoc]
  rw [directed,e,e,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have h0 := no_mutual H h hi hj hx x
  unfold signed
  revert h0
  cases M i x <;> cases M j x <;> cases S i x <;> cases S j x <;> decide

private theorem directed_sum (hm : well M k) (S : I → R → Bool) (i) :
    (∑ j, directed M S i j) = k * ∑ x, signed M S i x := by
  unfold directed
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  have ht : (univ.filter fun j => M i x ≠ M j x).card = k := by
    simpa only [Bool.eq_not_iff, ne_comm (a := M i x)] using hm.col_count x (!(M i x))
  rw [← sum_filter,sum_const,ht,nsmul_eq_mul]

omit [Fintype I] in
private theorem signed_ne (h : parity (S i) = 1) (M : I → R → Bool) :
    (∑ x, signed M S i x) ≠ 0 := by
  have eq (x) : ((signed M S i x : ℤ) : ZMod 2) = z (S i x) := by
    unfold signed
    cases M i x <;> cases S i x <;> decide
  intro he
  have t := congrArg (fun m : ℤ => (m : ZMod 2)) he
  simp only [Int.cast_sum,eq,Int.cast_zero] at t
  exact one_ne_zero (h.symm.trans t)

private theorem not_singleton [DecidableEq I] (H : sparse M S k) (h : normalizedMarks M S)
    (ho : ∀ l, Odd (diffset M B l).card) : (groupAt M S B).card ≠ 1 := by
  intro he
  obtain ⟨a,hA⟩ := card_eq_one.mp he
  have hi : a ∈ groupAt M S B := by simp [hA]
  have hle (j) : |(directed M S a j : ℚ)| ≤ wt M S a j := by
    by_cases hj : hit M S a j
    · have hn : j ∉ groupAt M S B := by
        rw [hA,mem_singleton]
        rintro rfl
        obtain ⟨x,hx,_⟩ := hj
        contradiction
      rw [directed_eq H h hi hn hj,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
      exact cost_abs (H.1.bounds S a j).1 (H.1.bounds S a j).2
    have hz : directed M S a j = 0 := by
      unfold directed
      apply sum_eq_zero
      intro x _
      split
      next ht => simp [signed,show S a x ≠ true from fun e => hj ⟨x,ht,e⟩]
      next => rfl
    rw [hz,Int.cast_zero,abs_zero]
    exact H.1.nonneg _ _ _
  have h1 := (abs_sum_le_sum_abs (fun j => (directed M S a j : ℚ)) univ).trans
    (sum_le_sum (fun j _ => hle j))
  rw [← Int.cast_sum,directed_sum H.1, Int.cast_mul, Int.cast_natCast,abs_mul,
    abs_of_nonneg (show 0 ≤ (k:ℚ) by positivity)] at h1
  have ht := load_upper H (groupAt M S B)
  have hz : wt M S a a = 0 := internal_zero H.1 hi hi
  have hh : (∑ j, wt M S a j) = load (wt M S) {a} a := by
    rw [← sum_add_sum_compl {a},sum_singleton,hz,zero_add]; rfl
  rw [hA,sum_singleton] at ht
  rw [hh] at h1
  have hodd := ho a
  rw [mark_set hi,Nat.odd_iff] at hodd
  have hp : parity (S a) = 1 := by
    rw [parity_card]
    apply ZMod.val_injective
    rw [ZMod.val_natCast,hodd]
    rfl
  have hne := signed_ne hp M
  have hab : (1:ℚ) ≤ |((∑ x, signed M S a x : ℤ) : ℚ)| := by
    have ht : (1:ℤ) ≤ |∑ x, signed M S a x| := by
      rw [le_abs]; omega
    exact_mod_cast ht
  linarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ (k:ℚ) by positivity)]

end Singleton

/-! ### Directional estimates on the odd class

For a row i in the class and an exterior row j, let s,t be the two set
differences of their profiles relative to the class. L and its counterpart
for complements sum the proportions s/(s+t) and t/(s+t). -/

private def ratio (s t : ℕ) : ℚ := if s+t = 0 then 1/2 else (s:ℚ)/(s+(t:ℚ))

private theorem ratio_add (s t : ℕ) : ratio s t + ratio t s = 1 := by
  by_cases h : s+t = 0
  · simp only [ratio,h,Nat.add_comm t s,if_pos]; norm_num
  · have hp : (s:ℚ) + t ≠ 0 := by exact_mod_cast h
    simp only [ratio,Nat.add_comm t s,h,↓reduceIte]
    rw [add_comm (t:ℚ),← add_div,div_self hp]

private theorem one_term {s t a b : ℕ} {w : ℚ} (hb : 0 < b)
    (he : t + a = s + b) (hn : 0 ≤ w)
    (hw : (s:ℚ)*t ≤ w * (s+(t:ℚ))) :
    (s:ℚ) ≤ ((a:ℚ)-1) * ratio s t + 2*w := by
  unfold ratio
  split
  next h =>
    have eq : a = b := by omega
    have hp : (1:ℚ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    rw [show s=0 by omega,Nat.cast_zero]
    linarith
  next h =>
    have hp : (0:ℚ) < (s:ℚ)+t := by exact_mod_cast (show 0 < s+t by omega)
    have ht : (t:ℚ)+a ≥ s+1 := by exact_mod_cast (show t+a ≥ s+1 by omega)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ (s:ℚ) by positivity)]

private def paid [Fintype I] [DecidableEq I] [DecidableEq R]
    (C : Finset I) (P : I → Finset R) (W : I → I → ℚ) : Prop :=
  ∀ i ∈ C, ∀ j ∉ C, ((gap P i j:ℚ)*gap P j i ≤ W i j *
    ((gap P i j:ℚ)+gap P j i)) ∧ (0 < gap P i j → 0 < gap P j i → 1 ≤ W i j)

private def reg [Fintype I] [DecidableEq R] (P : I → Finset R) (k : ℕ) : Prop :=
  ∀ x, (univ.filter (fun i => x ∈ P i)).card = k

private def part [Fintype I] [DecidableEq I] [DecidableEq R]
    (C : Finset I) (P : I → Finset R) (i : I) : ℚ :=
  ∑ j ∈ Cᶜ, ratio (gap P i j) (gap P j i)

section Profiles

variable [Fintype I] [Fintype R] [DecidableEq I] [DecidableEq R] {k : ℕ}
  {C : Finset I} {P : I → Finset R} {W : I → I → ℚ} {i j : I}

omit [Fintype I] [Fintype R] [DecidableEq I] in
private theorem gap_rel (P : I → Finset R) (i j : I) :
    gap P j i + (P i).card = gap P i j + (P j).card := by
  have h1 := card_sdiff_add_card_inter (P j) (P i)
  have h2 := card_sdiff_add_card_inter (P i) (P j)
  rw [inter_comm] at h1
  unfold gap
  omega

omit [Fintype I] [DecidableEq I] in
private theorem gap_flip (P : I → Finset R) (i j : I) :
    gap (fun a => (P a)ᶜ) i j = gap P j i := by
  simp [gap,sdiff_eq_inter_compl,inter_comm]

omit [DecidableEq I] in
private theorem reg_flip (hc : Fintype.card I = 2*k) (h : reg P k) :
    reg (fun a => (P a)ᶜ) k := by
  intro x
  have he := card_filter_add_card_filter_not (s := univ) (fun i => x ∈ P i)
  rw [h x,card_univ,hc] at he
  simp only [mem_compl]
  omega


private theorem paid_flip (h : paid C P W) : paid C (fun a => (P a)ᶜ) W := by
  intro i hi j hj
  have ht := h i hi j hj
  rw [gap_flip,gap_flip,mul_comm (gap P j i : ℚ),add_comm (gap P j i : ℚ)]
  exact ⟨ht.1,fun h1 h2 => ht.2 h2 h1⟩

private theorem part_add (hc : Fintype.card I = 2*k) (C : Finset I) (P : I → Finset R) (i : I) :
    part C P i + part C (fun a => (P a)ᶜ) i = 2*(k:ℚ) - C.card := by
  have hh := card_le_univ C
  rw [hc] at hh
  simp only [part, gap_flip, ← sum_add_distrib, ratio_add, sum_const, nsmul_eq_mul,
    mul_one,card_compl,hc,Nat.cast_sub hh,Nat.cast_mul,Nat.cast_ofNat]

omit [Fintype R] [DecidableEq I] in
private theorem gap_total (hc : Fintype.card I = 2*k) (h : reg P k) (i : I) :
    ∑ j, (gap P i j : ℚ) = (k:ℚ)*(P i).card := by
  have eq (j : I) : (gap P i j : ℚ) =
      ∑ x ∈ P i, if x ∉ P j then (1:ℚ) else 0 := by
    rw [sum_boole,gap,sdiff_eq_filter]
  have ht (x : R) : (univ.filter fun j => x ∉ P j).card = k := by
    have he := card_filter_add_card_filter_not (s := univ) (fun j => x ∈ P j)
    rw [h x,card_univ,hc] at he
    omega
  rw [sum_congr rfl (fun j _ => eq j),sum_comm]
  simp only [sum_boole,ht,sum_const,nsmul_eq_mul,mul_comm]

omit [Fintype R] in
private theorem gap_exterior (hc : Fintype.card I = 2*k) (h : reg P k)
    (hi : i ∈ C) : ((k:ℚ)-C.card+1)*(P i).card ≤ ∑ j ∈ Cᶜ, (gap P i j : ℚ) := by
  have hh := gap_total hc h i
  rw [← sum_add_sum_compl C,← add_sum_erase _ _ hi] at hh
  have hi0 : gap P i i = 0 := by simp [gap]
  rw [hi0,Nat.cast_zero,zero_add] at hh
  have le : ∑ j ∈ C.erase i, (gap P i j : ℚ) ≤ ∑ _ ∈ C.erase i, ((P i).card:ℚ) :=
    sum_le_sum fun j _ => Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hp : 1 ≤ C.card := card_pos.mpr ⟨i,hi⟩
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub hp,Nat.cast_one] at le
  linarith


omit [Fintype R] in
private theorem gap_bound (hp : ∀ j, Odd (P j).card) (hw : ∀ i j, 0 ≤ W i j)
    (h : paid C P W) (hi : i ∈ C) :
    ∑ j ∈ Cᶜ, (gap P i j:ℚ) ≤ ((P i).card-1:ℚ) * part C P i + 2 * load W C i := by
  unfold part load
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun j hj => one_term (hp j).pos (gap_rel P i j)
    (hw i j) (h i hi j (mem_compl.mp hj)).1

omit [Fintype R] in
private theorem single_bound (hp : ∀ j, Odd (P j).card) (hw : ∀ i j, 0 ≤ W i j)
    (h : paid C P W) (hi : i ∈ C) (he : (P i).card = 1) :
    ∑ j ∈ Cᶜ, (gap P i j:ℚ) ≤ load W C i := by
  apply sum_le_sum
  intro j hj
  have hle : gap P i j ≤ (P i).card := card_le_card sdiff_subset
  by_cases hz : gap P i j = 0
  · rw [hz,Nat.cast_zero]; exact hw _ _
  have ht := gap_rel P i j
  have hp' := (hp j).pos
  rw [show gap P i j = 1 by omega,Nat.cast_one]
  exact (h i hi j (mem_compl.mp hj)).2 (by omega) (by omega)

omit [Fintype R] in
private theorem part_lower (hc : Fintype.card I = 2*k)
    (hreg : reg P k) (hp : ∀ j, Odd (P j).card)
    (hw : ∀ i j, 0 ≤ W i j) (h : paid C P W)
    (hi : i ∈ C) (hc' : C.card + 3 ≤ k)
    (hlo : 2 ≤ load W C i) (hup : load W C i < (k:ℚ) - C.card + 1) :
    (k:ℚ) - C.card + 3 - load W C i ≤ part C P i := by
  have lo := gap_exterior hc hreg hi
  have hne : (P i).card ≠ 1 := by
    intro he
    have t := (lo.trans (single_bound hp hw h hi he))
    rw [he,Nat.cast_one,mul_one] at t
    exact hup.not_ge t
  have ho : (3:ℚ) ≤ (P i).card := by
    have := hp i
    rw [Nat.odd_iff] at this
    exact_mod_cast (show 3 ≤ (P i).card by omega)
  have ht : (C.card:ℚ)+3 ≤ k := by exact_mod_cast hc'
  have hs := lo.trans (gap_bound hp hw h hi)
  by_contra! he
  have hlt := mul_lt_mul_of_pos_left he (show 0 < ((P i).card:ℚ)-1 by linarith)
  nlinarith only [hlt,hs,ht,mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr hlo)]

omit [Fintype I] [DecidableEq I] in
private theorem interaction (C : Finset I) (P : I → Finset R) :
    (∑ i ∈ C, ∑ j ∈ C, (P i).card * ((P j).card : ℚ)) ≤
      Fintype.card R * (∑ i ∈ C, ∑ j ∈ C, ((P i ∩ P j).card : ℚ)) := by
  let u (i : I) (x : R) := if x ∈ P i then (1:ℚ) else 0
  let f := fun x => ∑ i ∈ C, u i x
  have eq : ∑ x, f x = ∑ i ∈ C, ((P i).card : ℚ) := by
    unfold f
    rw [sum_comm]
    simp [u]
  have e' : ∑ x, f x ^ 2 = ∑ i ∈ C, ∑ j ∈ C, ((P i ∩ P j).card : ℚ) := by
    unfold f
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    have hw (x) : u i x * u j x = if x ∈ P i ∩ P j then 1 else 0 := by
      by_cases hi : x ∈ P i <;> by_cases hj : x ∈ P j <;> simp [u,hi,hj]
    simp only [hw,sum_boole,filter_mem_eq_inter,univ_inter]
  have hh := sq_sum_le_card_mul_sum_sq (s := univ) (f := f)
  rw [card_univ,eq,e',pow_two,sum_mul_sum] at hh
  exact hh


omit [Fintype I] [Fintype R] [DecidableEq I] in
private theorem interaction_row (C : Finset I) (P : I → Finset R) (i : I) (n : ℚ) :
    (n - (P i).card) * (∑ j ∈ C, (gap P i j:ℚ)) +
      (P i).card * (∑ j ∈ C, (gap P j i:ℚ)) =
    C.card * (P i).card * (n - (P i).card) +
      (∑ j ∈ C, (P i).card * ((P j).card:ℚ)) -
      n * (∑ j ∈ C, ((P i ∩ P j).card:ℚ)) := by
  rw [mul_assoc (C.card:ℚ), ← nsmul_eq_mul C.card, ← sum_const]
  simp only [mul_sum]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j _
  have h (a b) : (gap P a b:ℚ) + ((P a ∩ P b).card:ℚ) = (P a).card := by
    exact_mod_cast (card_sdiff_add_card_inter (P a) (P b))
  have t := h j i
  rw [inter_comm] at t
  rw [show (gap P i j:ℚ) = (P i).card - ((P i ∩ P j).card:ℚ) by linarith [h i j],
    show (gap P j i:ℚ) = (P j).card - ((P i ∩ P j).card:ℚ) by linarith only [t]]
  ring

private theorem estimate_row (hc : Fintype.card I = 2*k)
    (hreg : reg P k) (hp : ∀ j, Odd (P j).card) (hq : ∀ j, Odd (P j)ᶜ.card)
    (hw : ∀ i j, 0 ≤ W i j) (h : paid C P W) (hi : i ∈ C)
    (hc' : C.card + 3 ≤ k)
    (hlo : 2 ≤ load W C i) (hup : load W C i < (k:ℚ) - C.card + 1) :
    (Fintype.card R:ℚ) * ((k:ℚ) - C.card + 3 - 3 * load W C i) ≤
      (∑ j ∈ C, (P i).card * ((P j).card:ℚ)) -
      (Fintype.card R:ℚ) * (∑ j ∈ C, ((P i ∩ P j).card:ℚ)) := by
  let Q := fun j => (P j)ᶜ
  let p : ℚ := (P i).card
  let q : ℚ := (Q i).card
  let n : ℚ := Fintype.card R
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hq0 : 0 ≤ q := by unfold q; positivity
  let d : ℚ := k - (C.card:ℚ) + 3
  let E := load W C i
  let L := part C P i
  let F := part C Q i
  have e : q = n - p := by
    unfold n p q Q
    rw [card_compl,Nat.cast_sub (card_le_univ _)]
  have H : L+F = 2*(k:ℚ)-C.card := part_add hc C P i
  have hl : d - E ≤ L := part_lower hc hreg hp hw h hi hc' hlo hup
  have hf : d - E ≤ F := part_lower hc (reg_flip hc hreg) hq hw (paid_flip h) hi hc' hlo hup
  have hp' : (k:ℚ)*p - ∑ j ∈ C, (gap P i j:ℚ) ≤ (p-1)*L+2*E := by
    have ht := gap_total hc hreg i
    rw [← sum_add_sum_compl C] at ht
    rw [show (k:ℚ)*p - ∑ j ∈ C, (gap P i j:ℚ) = ∑ j ∈ Cᶜ, (gap P i j:ℚ) by
      unfold p; linarith only [ht]]
    exact gap_bound hp hw h hi
  have hq' : (k:ℚ)*q - ∑ j ∈ C, (gap P j i:ℚ) ≤ (q-1)*F+2*E := by
    have ht := gap_total hc (reg_flip hc hreg) i
    rw [← sum_add_sum_compl C] at ht
    have ht' := gap_bound hq hw (paid_flip h) hi
    simp only [gap_flip] at ht ht'
    change _ ≤ (q-1)*F+2*E at ht'
    unfold q at *
    unfold Q at *
    linarith only [ht,ht']
  have hrow : q * (∑ j ∈ C, (gap P i j:ℚ)) + p * (∑ j ∈ C, (gap P j i:ℚ)) =
      C.card * p * q + (∑ j ∈ C, (P i).card * ((P j).card:ℚ)) -
        n * (∑ j ∈ C, ((P i ∩ P j).card:ℚ)) := by
    rw [e]; exact interaction_row C P i n
  have hs : q*L + p*F ≤ 2*(p+q)*E +
      ((∑ j ∈ C, (P i).card * ((P j).card:ℚ)) -
        n * (∑ j ∈ C, ((P i ∩ P j).card:ℚ))) := by
    linarith only [mul_le_mul_of_nonneg_left hp' hq0, mul_le_mul_of_nonneg_left hq' hp0,
      hrow,congrArg (fun s => p*q*s) H]
  change n*(d-3*E) ≤ _
  nth_rw 1 [show n = p+q by linarith only [e]]
  linarith only [mul_le_mul_of_nonneg_left hl hq0, mul_le_mul_of_nonneg_left hf hp0,hs]


private theorem aggregate (hc : Fintype.card I = 2*k) (hreg : reg P k)
    (hp : ∀ j, Odd (P j).card) (hq : ∀ j, Odd (P j)ᶜ.card)
    (hw : ∀ i j, 0 ≤ W i j) (h : paid C P W) (hc3 : 3 ≤ C.card)
    (hlo : ∀ i ∈ C, 2 ≤ load W C i) :
    (k:ℚ) ≤ ∑ i ∈ C, load W C i := by
  by_contra! hm
  have bound (D : Finset I) (hd : D ⊆ C) :
      2 * (D.card:ℚ) ≤ ∑ j ∈ D, load W C j := by
    have ht := sum_le_sum (s := D) (fun j hj => hlo _ (hd hj))
    rwa [sum_const,nsmul_eq_mul,mul_comm] at ht
  have hck : 2 * C.card < k := by exact_mod_cast lt_of_le_of_lt (bound C Subset.rfl) hm
  have hup (i) (hi : i ∈ C) : load W C i < (k:ℚ) - C.card + 1 := by
    have h1 := bound (C.erase i) (erase_subset _ _)
    have h2 : 1 ≤ C.card := by omega
    rw [card_erase_of_mem hi,Nat.cast_sub h2,Nat.cast_one] at h1
    rw [← add_sum_erase _ _ hi] at hm
    have h3 : (1:ℚ) ≤ C.card := by exact_mod_cast h2
    linarith
  have le := sum_le_sum (s := C) fun i hi =>
    estimate_row hc hreg hp hq hw h hi (by omega) (hlo i hi) (hup i hi)
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    ← mul_sum] at le
  have hn : (0:ℚ) < Fintype.card R := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < C.card by omega)
    exact_mod_cast lt_of_lt_of_le (hp i).pos (card_le_univ _)
  have aux : 0 < (C.card:ℚ)*((k:ℚ)-C.card+3) - 3*∑ i ∈ C, load W C i := by
    have h1 : (3:ℚ) ≤ C.card := by exact_mod_cast hc3
    have h2 : (C.card:ℚ) ≤ k := by exact_mod_cast (show C.card ≤ k by omega)
    nlinarith only [hm,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  exact (not_lt_of_ge (le.trans (sub_nonpos.mpr (interaction C P)))) (mul_pos hn aux)

end Profiles

private theorem odd_weight [Fintype I] [Fintype R] {M S : I → R → Bool} {k : ℕ}
    (hm : well M k) (ho : total S = 1) : 2*(k:ℚ) ≤ ∑ i, ∑ j, wt M S i j := by
  classical
  by_contra! hh
  obtain ⟨T,H,h⟩ := normalize (show sparse M S k from ⟨hm,ho,hh⟩)
  obtain ⟨B,hB,hp⟩ := selected_class H
  let C := groupAt M T B
  have h3 : 3 ≤ C.card := by
    have hne := not_singleton H h hp
    rw [Nat.odd_iff] at hB
    unfold C
    omega
  have hq (i : I) : Odd (diffset M B i)ᶜ.card := by
    have he := hm.2.1
    have ht := hp i
    rw [Nat.even_iff] at he
    rw [Nat.odd_iff] at ht
    have hcard := card_le_univ (diffset M B i)
    rw [Nat.odd_iff,card_compl]
    omega
  have hd : paid C (diffset M B) (wt M T) := fun _ hi _ hj => ext_cost H h hi hj
  exact (load_upper H C).not_ge (aggregate hm.1 (occurrence hm B) hp hq
    (hm.nonneg T) hd h3 (fun _ hi => load_lower H h hp hi))


/-! ### Actual rectangle weights -/

private def qbit (b : Bool) : ℚ := if b then 1 else 0

private theorem unequal (a b : Bool) :
    (if a ≠ b then (1:ℚ) else 0) = qbit a + qbit b - 2*qbit a*qbit b := by
  cases a <;> cases b <;> norm_num [qbit]

section Rectangles

variable [Fintype I] [Fintype R] {M S : I → R → Bool} {k : ℕ}

private theorem pair_cut (hm : well M k) (i j : I) (S : I → R → Bool) :
    (∑ x ∈ plus M i j, ∑ y ∈ plus M j i,
      if xorAt S i j x ≠ xorAt S i j y then (1:ℚ)/((k:ℚ)*(plus M i j).card) else 0) =
      wt M S i j / k := by
  have he (x y : R) :
      (if xorAt S i j x ≠ xorAt S i j y then (1:ℚ)/((k:ℚ)*(plus M i j).card) else 0) =
        (qbit (xorAt S i j x) + qbit (xorAt S j i y) -
          2 * qbit (xorAt S i j x) * qbit (xorAt S j i y)) / ((k:ℚ)*(plus M i j).card) := by
    rw [xor_symm S i j y,← unequal]
    split <;> simp
  have hflag (u v : I) : (∑ x ∈ plus M u v, qbit (xorAt S u v x)) = (flags M S u v:ℚ) := by
    unfold qbit
    rw [sum_boole,flags]
  simp only [he,← sum_div,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← sum_mul,hflag,hm.same j i]
  rw [wt,cost]
  obtain ⟨ha,hb⟩ := hm.bounds S i j
  by_cases h0 : (plus M i j).card = 0
  · rw [show flags M S i j = 0 by omega, show flags M S j i = 0 by omega]
    simp
  by_cases hk : k = 0
  · simp [hk]
  field_simp

private theorem cell_margin [DecidableEq R] (hm : well M k) (hk : 0 < k) (i : I) (x : R) :
    (∑ j, ((∑ _y ∈ plus M j i, if x ∈ plus M i j then
      (1:ℚ)/((k:ℚ)*(plus M i j).card) else 0) +
      ∑ _y ∈ plus M i j, if x ∈ plus M j i then
        (1:ℚ)/((k:ℚ)*(plus M j i).card) else 0)) = 1 := by
  have half (a b : I) : (∑ _y ∈ plus M b a, if x ∈ plus M a b then
      (1:ℚ)/((k:ℚ)*(plus M a b).card) else 0) =
      if M a x = true ∧ M b x = false then 1/(k:ℚ) else 0 := by
    by_cases hx : x ∈ plus M a b
    · have hpos : 0 < (plus M a b).card := card_pos.mpr ⟨x,hx⟩
      rw [if_pos (mem_filter.mp hx).2]
      simp only [if_pos hx, sum_const,nsmul_eq_mul,hm.same b a]
      field_simp
    · have hn : ¬(M a x = true ∧ M b x = false) :=
        fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩)
      simp [hx,hn]
  rw [sum_add_distrib]
  simp only [half]
  have hq : (k:ℚ) ≠ 0 := by positivity
  cases M i x
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, and_true,sum_const_zero,zero_add]
    rw [← sum_filter,sum_const,hm.col_count x true,nsmul_eq_mul]
    field_simp
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte, true_and,sum_const_zero,add_zero]
    rw [← sum_filter,sum_const,hm.col_count x false,nsmul_eq_mul]
    field_simp

private theorem cut_margin (hm : well M k) (hk : 0 < k) (hs : total S = 1) :
    2 ≤ ∑ i, ∑ j, ∑ x ∈ plus M i j, ∑ y ∈ plus M j i,
      if xorAt S i j x ≠ xorAt S i j y then (1:ℚ)/((k:ℚ)*(plus M i j).card) else 0 := by
  simp only [pair_cut hm,← sum_div]
  exact (le_div_iff₀ (by positivity : (0:ℚ) < k)).mpr (odd_weight hm hs)

end Rectangles

/-- The canonical rectangle cover has unit margins and satisfies every
odd cut inequality. Each directed rectangle is indexed twice in the cut
sum, by (i,j,x,y) and (j,i,y,x), hence the lower bound of two. -/
theorem edmonds_odd_cuts {I R : Type} [Fintype I] [Fintype R] [DecidableEq R]
    (k : ℕ) (hk : 0 < k) (hc : Fintype.card I = 2*k) (hn : Even (Fintype.card R))
    (M : I → R → Bool)
    (hr : ∀ i, 2*(univ.filter fun x => M i x = true).card = Fintype.card R)
    (hv : ∀ x, (univ.filter fun i => M i x = true).card = k) :
    let D := fun i j => univ.filter (fun x => M i x = true ∧ M j x = false)
    let w := fun i j => (1:ℚ)/((k:ℚ)*(D i j).card)
    (∀ i x, (∑ j, ((∑ _y ∈ D j i, if x ∈ D i j then w i j else 0) +
      ∑ _y ∈ D i j, if x ∈ D j i then w j i else 0)) = 1) ∧
    ∀ S : I → R → Bool, Odd (∑ i, (univ.filter fun x => S i x = true).card) →
      2 ≤ ∑ i, ∑ j, ∑ x ∈ D i j, ∑ y ∈ D j i,
        if (S i x ^^ S j x) ≠ (S i y ^^ S j y) then w i j else 0 := by
  have hm : well M k := ⟨hc,hn,hr,hv⟩
  refine ⟨cell_margin hm hk,?_⟩
  intro S hs
  apply cut_margin (S := S) hm hk
  unfold total
  simp only [parity_card, ← Nat.cast_sum]
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  exact Nat.odd_iff.mp hs

end OddCut

/-! ### Four exceptional rows

The ordinary chains can also interchange the targets of two paths in
one of their two copies. A useful finite reduction therefore keeps the
balanced exceptional columns as individual tokens. There are six such
types and sixteen paired types, four of the latter having zero charge.
-/

namespace Quartet

private def traded [DecidableEq R] (x y z w : R) :=
  arc x y + arc z w + arc x w + arc z y

private theorem transpose_two [Fintype R] [DecidableEq R] {k : ℕ}
    {x y z w : R} {C D : Set (R → R → ℤ)}
    (hc : Fintype.card R = 2*k+2) (hx : rich k x y C) (hz : rich k z w D)
    (ne : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) :
    traded x y z w ∈ C + D := by
  obtain ⟨xy,xz,xw,yz,yw,zw⟩ := ne
  by_cases h1 : bend x y w z ∈ C
  · refine Set.mem_add.mpr ⟨_,h1,_,hz.1,?_⟩
    unfold bend twice traded
    rw [back z w]
    abel
  by_cases h2 : bend z w y x ∈ D
  · refine Set.mem_add.mpr ⟨_,hx.1,_,h2,?_⟩
    unfold bend twice traded
    rw [back x y]
    abel
  obtain ⟨s,hs,ps⟩ := hx.2.2 z ⟨xz.symm,yz.symm⟩
  obtain ⟨t,ht,pt⟩ := hz.2.2 x ⟨xz,xw⟩
  have hn : ¬ Disjoint s t := by
    intro hd
    let U : Finset R := {x,y,z,w}
    have d : Disjoint (s ∪ t) U := by
      refine disjoint_left.mpr ?_
      intro a ha
      rcases mem_union.mp ha with e|e
      · obtain ⟨⟨ax,ay⟩,az,h⟩ := ps _ e
        have aw : a ≠ w := by rintro rfl; contradiction
        simp [U,ax,ay,az,aw]
      · obtain ⟨⟨az,aw⟩,ax,h⟩ := pt _ e
        have ay : a ≠ y := by rintro rfl; contradiction
        simp [U,ax,ay,az,aw]
    have h4 : U.card = 4 := by simp [U,xy,xz,xw,yz,yw,zw]
    have hl := card_le_univ ((s ∪ t) ∪ U)
    rw [card_union_of_disjoint d,card_union_of_disjoint hd,h4,hc] at hl
    omega
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp hn
  refine Set.mem_add.mpr ⟨_,(ps a ha).2.2,_,(pt a hb).2.2,?_⟩
  unfold bend traded
  rw [back x a,back z a]
  abel

private def kinds : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21,22,25,26,28]

private def display (d : ℕ) : List (Fin 4 → Bool) :=
  if d < 16 then [fun i => decide (i.val = d/4), fun i => decide (i.val ≠ d%4)]
  else [fun i => bit (d-16) i.val]

private def value (d : ℕ) (i : Fin 4) := ((display d).map (fun a => sgn (a i))).sum

private def unpack (u : ℕ) : List ℕ :=
  if u < 32 then [u] else [(u-32)/16,(u-32)%16]

private def keys (W : List ℕ) := W.flatMap unpack

private def layout (W : List ℕ) := (keys W).flatMap display

private def demand [DecidableEq R] (u : ℕ) (t : ℕ → R) :=
  if u < 16 then twice (t 0) (t 1)
  else if u < 32 then 0
  else traded (t 0) (t 1) (t 2) (t 3)

private def stride (u : ℕ) := if u < 16 then 2 else if u < 32 then 1 else 4

private def plan [DecidableEq R] : List ℕ → (ℕ → R) → R → R → ℤ
  | [], _ => 0
  | u::W, t => demand u t + plan W (fun i => t (i + stride u))

private def decode (W : List ℕ) (i : Fin 4) (x : Fin (layout W).length) :=
  (layout W).get x i

private def proofTest (W : List ℕ) (p : ℕ) : Bool :=
  if hn : 0 < (layout W).length then
    have : NeZero (layout W).length := ⟨hn.ne'⟩
    let n := (layout W).length
    let g := fun (i : Fin 4) (x : Fin n) => Fin.ofNat n (p / 16^(n*i.val+x.val) % 16)
    let v := fun i => net (decode W i) (g i)
    decide ((∀ i x, g i (g i x) = x ∧ decode W i (g i x) = !(decode W i x)) ∧
      ∀ x y, v 0 x y + v 1 x y + v 2 x y + v 3 x y + plan W (Fin.ofNat n) x y = 0)
  else false

private theorem proof_sound {W : List ℕ} {p : ℕ} (h : proofTest W p = true) :
    ∃ t : ℕ → Fin (layout W).length,
      (∀ i : Fin (layout W).length, t i.val = i) ∧
      ∃ g : Fin 4 → Fin (layout W).length → Fin (layout W).length, (∀ i, across (decode W i) (g i)) ∧
        (∑ i, net (decode W i) (g i)) + plan W t = 0 := by
  unfold proofTest at h
  split at h
  next hn =>
    have : NeZero (layout W).length := ⟨hn.ne'⟩
    simp only [decide_eq_true_eq] at h
    let n := (layout W).length
    let g := fun (i : Fin 4) (x : Fin n) => Fin.ofNat n (p / 16^(n*i.val+x.val) % 16)
    refine ⟨Fin.ofNat _,?_,g,h.1,?_⟩
    · intro i
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    · funext x y
      rw [Fin.sum_univ_four]
      exact h.2 x y
  next => contradiction


private abbrev Sample := List ℕ × ℕ
private abbrev Node := List ℕ × ℕ × ℕ

private def sampleOK (s : Sample) :=
  !s.1.isEmpty && (s.1.all fun t => t < 288) && proofTest s.1 s.2

private def score (d t : ℕ) := value t (Fin.ofNat 4 (d/4)) + value t (Fin.ofNat 4 (d%4))

private def stepOK (E : List Sample) (D : List Node) (L : List ℕ) (idx : ℕ) :=
  if idx < 160 then E[idx]?.any fun s => decide ((keys s.1).Subperm L)
  else D[idx-160]?.any fun d => decide (d.1.Perm L)

private def stateOK (E : List Sample) (D : List Node) (s : Node) :=
  let t := s.1
  let d := s.2.1
  (t.isEmpty || decide (0 < (t.map (score d)).sum)) &&
    kinds.all (fun a => (!t.isEmpty && decide (0 ≤ score d a)) ||
      stepOK E D (a::t) (s.2.2 / 512^a % 512))

private theorem step_sound {E : List Sample} {D : List Node} {L : List ℕ} {idx : ℕ}
    (h : stepOK E D L idx = true) :
    (∃ s ∈ E, (↑(keys s.1) : Multiset ℕ) ≤ ↑L) ∨
    ∃ d ∈ D, (↑d.1 : Multiset ℕ) = ↑L := by
  unfold stepOK at h
  split at h
  · obtain ⟨s,hs,he⟩ := (Option.any_eq_true _ _).mp h
    exact Or.inl ⟨s,List.mem_of_getElem? hs,Multiset.coe_le.mpr (of_decide_eq_true he)⟩
  · obtain ⟨s,hs,he⟩ := (Option.any_eq_true _ _).mp h
    exact Or.inr ⟨s,List.mem_of_getElem? hs,Multiset.coe_eq_coe.mpr (of_decide_eq_true he)⟩

private theorem state_sound {E : List Sample} {D : List Node}
    (h : D.all (stateOK E D) = true) (start : ∃ d ∈ D, d.1 = [])
    (M : Multiset ℕ) (hn : M ≠ 0) (ht : ∀ t ∈ M, t ∈ kinds)
    (hz : ∀ i, (M.map (fun t => value t i)).sum = 0) :
    ∃ s ∈ E, (↑(keys s.1) : Multiset ℕ) ≤ M := by
  suffices ∀ (U : Multiset ℕ) (d : Node), d ∈ D → M = ↑d.1 + U →
      ∃ s ∈ E, (↑(keys s.1) : Multiset ℕ) ≤ M by
    obtain ⟨d,hd,he⟩ := start
    exact this M d hd (by rw [he]; simp)
  intro U
  induction U using Multiset.strongInductionOn with
  | _ U ih =>
    intro d hd he
    have ok := List.all_eq_true.mp h _ hd
    simp only [stateOK,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,
      decide_eq_true_eq,List.all_eq_true,Bool.not_eq_eq_eq_not,
      Bool.not_true] at ok
    obtain ⟨a,ha,hl⟩ : ∃ a ∈ U, d.1 = [] ∨ score d.2.1 a < 0 := by
      rcases ok.1 with emp|pos
      · rw [emp] at he
        simp only [Multiset.coe_nil,zero_add] at he
        obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (show U ≠ 0 by rwa [← he])
        exact ⟨a,ha,Or.inl emp⟩
      · have hsum : (M.map (score d.2.1)).sum = 0 := by
          unfold score
          rw [Multiset.sum_map_add,hz,hz,zero_add]
        rw [he,Multiset.map_add,Multiset.sum_add,Multiset.map_coe,Multiset.sum_coe] at hsum
        by_contra! hne
        have h0 : 0 ≤ (U.map (score d.2.1)).sum := by
          apply Multiset.sum_nonneg
          intro x hx
          obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hx
          exact (hne b hb).2
        omega
    have ha' : a ∈ M := he.symm ▸ Multiset.mem_add.mpr (Or.inr ha)
    have ho := (ok.2 a (ht a ha')).resolve_left (by
      rintro ⟨h1,h2⟩
      rcases hl with h'|h'
      · simp [h'] at h1
      · exact h'.not_ge h2)
    obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.add_cons] at he
    have hm : M = ↑(a::d.1) + V := by
      change M = (a ::ₘ (↑d.1 : Multiset ℕ)) + V
      rwa [Multiset.cons_add]
    rcases step_sound ho with ⟨s,hs,hsub⟩|⟨u,hu,eq⟩
    · exact ⟨_,hs,hsub.trans (hm.symm ▸ Multiset.le_add_right _ _)⟩
    · exact ih V (Multiset.lt_iff_cons_le.mpr ⟨a,le_rfl⟩) u hu (by rwa [eq])


/- Each token holds its actual labels and the bundle of ordinary columns
used by the corresponding path. The order of equal tokens never matters. -/

private structure Packet (R : Type) where
  code : ℕ
  x : R
  y : R
  cols : Multiset (R → Bool)

private def names (d : Packet R) := if d.code < 16 then [d.x,d.y] else [d.x]

private def item [DecidableEq R] (H : Fin 4 → R → Bool) (k : ℕ) (d : Packet R) : Prop :=
  d.code ∈ kinds ∧ (names d).map (fun x i => H i x) = display d.code ∧
  (if d.code < 16 then rich k d.x d.y (flows d.cols) else d.cols = 0)

private def labels (s : List (Packet R)) := s.flatMap names

private def supplyOf (s : List (Packet R)) := (s.map Packet.cols).sum

private def reads (F : ℕ → R) (l : List R) := ∀ i x, l[i]? = some x → F i = x

private theorem skip_read {F : ℕ → R} {x : R} {l : List R} (h : reads F (x :: l)) :
    F 0 = x ∧ reads (fun i => F (i+1)) l := ⟨h 0 _ rfl, fun i y hy => h (i+1) y hy⟩

section Lift

variable [Fintype R] [DecidableEq R] {H : Fin 4 → R → Bool} {k : ℕ}

private theorem plan_actual (hc : Fintype.card R = 2*k+2)
    (W : List ℕ) (hu : ∀ u ∈ W, u < 288) (s : List (Packet R))
    (hs : ∀ d ∈ s, item H k d) (he : s.map Packet.code = keys W)
    (hn : (labels s).Nodup) (F : ℕ → R) (hf : reads F (labels s)) :
    plan W F ∈ flows (supplyOf s) := by
  induction W generalizing s F with
  | nil => simp [plan]; simp [keys] at he; simp [he,supplyOf]
  | cons u W ih =>
    have hu' := hu u (List.mem_cons_self ..)
    have hv (v) (h : v ∈ W) := hu v (List.mem_cons_of_mem _ h)
    simp only [keys,List.flatMap_cons,unpack] at he
    rw [plan]
    cases s with
    | nil => split at he <;> simp at he
    | cons a s =>
      have ha := hs a (by simp)
      have ht (d) (h : d ∈ s) := hs d (List.mem_cons_of_mem _ h)
      by_cases h32 : u < 32
      · simp only [if_pos h32,List.cons_append,List.nil_append,List.map_cons,
          List.cons.injEq] at he
        have e : a.code = u := he.1
        change _ ∈ flows (a.cols + supplyOf s)
        rw [flows_add]
        apply Set.add_mem_add
        · by_cases h16 : u < 16
          · have h1 : rich k a.x a.y (flows a.cols) := by
              simpa only [e,if_pos h16] using ha.2.2
            have h2 : reads F (a.x :: a.y :: labels s) := by
              simpa only [labels,List.flatMap_cons,names,e,if_pos h16,List.cons_append,
                List.nil_append] using hf
            rw [demand,if_pos h16,(skip_read h2).1,(skip_read (skip_read h2).2).1]
            exact h1.1
          · have h1 : a.cols = 0 := by simpa only [e,if_neg h16] using ha.2.2
            simp [demand,h16,h32,h1]
        · have hnd : (labels s).Nodup := (List.nodup_append.mp
            (show (names a ++ labels s).Nodup from hn)).2.1
          refine ih hv _ ht he.2 hnd _ ?_
          by_cases h16 : u < 16
          · have h2 : reads F (a.x :: a.y :: labels s) := by
              simpa only [labels,List.flatMap_cons,names,e,if_pos h16,List.cons_append,
                List.nil_append] using hf
            simpa only [stride,if_pos h16] using (skip_read (skip_read h2).2).2
          · have h2 : reads F (a.x :: labels s) := by
              simpa only [labels,List.flatMap_cons,names,e,if_neg h16,List.cons_append,
                List.nil_append] using hf
            simpa only [stride,if_neg h16,if_pos h32] using (skip_read h2).2
      · cases s with
        | nil => simp [h32] at he
        | cons b s =>
          simp only [if_neg h32,List.cons_append,List.nil_append,List.map_cons,
            List.cons.injEq] at he
          have h1 : a.code < 16 := by rw [he.1]; omega
          have h2 : b.code < 16 := by rw [he.2.1]; omega
          have hb := ht b (by simp)
          have h3 : rich k a.x a.y (flows a.cols) := by simpa only [if_pos h1] using ha.2.2
          have h4 : rich k b.x b.y (flows b.cols) := by simpa only [if_pos h2] using hb.2.2
          have el : labels (a :: b :: s) = a.x :: a.y :: b.x :: b.y :: labels s := by
            simp [labels,names,h1,h2]
          rw [el] at hf hn
          have hf0 := skip_read hf
          have hf1 := skip_read hf0.2
          have hf2 := skip_read hf1.2
          have hf3 := skip_read hf2.2
          simp only [List.nodup_cons,List.mem_cons,not_or] at hn
          change _ ∈ flows (a.cols + (b.cols + supplyOf s))
          rw [← add_assoc,flows_add,flows_add]
          apply Set.add_mem_add
          · have h16 : ¬u < 16 := by omega
            rw [demand,if_neg h16,if_neg h32,hf0.1,hf1.1,hf2.1,hf3.1]
            apply transpose_two hc h3 h4
            tauto
          · have h16 : ¬u < 16 := by omega
            simp only [stride,if_neg h16,if_neg h32]
            exact ih hv _ (fun d h => ht d (List.mem_cons_of_mem _ h))
              he.2.2 hn.2.2.2.2 _ hf3.2


omit [Fintype R] in
private theorem push_arc {X : Type} [Fintype X] [DecidableEq X] (p : X → R) (x y) :
    pushFlow p (arc x y) = arc (p x) (p y) := by
  funext a b
  have hit (i j : X) : (∑ u : X, ∑ v : X, if p u = a ∧ p v = b then
      (if u = i ∧ v = j then (1:ℤ) else 0) else 0) =
      if a = p i ∧ b = p j then 1 else 0 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [sum_eq_single_of_mem j (mem_univ _)]
      · simp [eq_comm]
      · exact fun v _ hv => by simp [hv]
    · exact fun u _ hu => by simp [hu]
  change (∑ u : X, ∑ v : X, if p u = a ∧ p v = b then arc x y u v else 0) = _
  unfold arc
  rw [← hit,← hit,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  split <;> simp

omit [Fintype R] in
private theorem push_plan {X : Type} [Fintype X] [DecidableEq X] (p : X → R)
    (W : List ℕ) (t : ℕ → X) : pushFlow p (plan W t) = plan W (p ∘ t) := by
  induction W generalizing t with
  | nil => simp [plan]
  | cons u W ih =>
    rw [plan,plan,map_add,ih]
    congr 1
    simp only [demand, twice,traded,Function.comp_apply]
    split
    · simp only [map_add,push_arc]
    split
    · exact map_zero _
    simp only [map_add,push_arc]

private def fits (H : Fin 4 → R → Bool) (s : Finset R) (S : Multiset (R → Bool)) :=
  ∃ v ∈ flows S, ∃ w : Fin 4 → R → R → ℤ, (∀ i, patch (H i) s (w i)) ∧ (∑ i, w i) + v = 0

omit [Fintype R] in
private theorem fits.add {s t : Finset R} {S T : Multiset (R → Bool)}
    (hs : fits H s S) (ht : fits H t T) (hd : Disjoint s t) :
    fits H (s ∪ t) (S + T) := by
  obtain ⟨a,ha,u,hu,he⟩ := hs
  obtain ⟨b,hb,v,hv,hf⟩ := ht
  rw [fits,flows_add]
  refine ⟨_,Set.add_mem_add ha hb,fun i => u i + v i,fun i => patch_join (hu i) (hv i) hd,?_⟩
  rw [sum_add_distrib, add_add_add_comm,he,hf,zero_add]

omit [Fintype R] [DecidableEq R] in
private theorem cover_list {X : Type} (l : List R) (H : R → X) (v : List X)
    (he : l.map H = v) (hn : l.Nodup)
    (t : ℕ → Fin v.length) (ht : ∀ i : Fin v.length, t i.val = i) :
    ∃ p : Fin v.length → R, Function.Injective p ∧ (∀ i, H (p i) = v.get i) ∧
      reads (p ∘ t) l ∧ ∀ x, (∃ i, p i = x) ↔ x ∈ l := by
  subst v
  let e := finCongr (List.length_map (f := H) (as := l))
  refine ⟨l.get ∘ e, (List.nodup_iff_injective_get.mp hn).comp e.injective, ?_, ?_, ?_⟩
  · intro i
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  · intro i x hx
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hx
    have hi' : i < (l.map H).length := by simpa using hi
    rw [Function.comp_apply,show t i = ⟨i,hi'⟩ from ht ⟨i,hi'⟩]
    exact he
  · intro x
    rw [List.mem_iff_get]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨e i,hi⟩
    · rintro ⟨i,hi⟩; exact ⟨e.symm i,by simpa using hi⟩

private theorem fit_sample (hc : Fintype.card R = 2*k+2) {w : Sample}
    (hw : sampleOK w = true) {s : List (Packet R)}
    (hs : ∀ d ∈ s, item H k d) (he : s.map Packet.code = keys w.1)
    (hn : (labels s).Nodup) : fits H (labels s).toFinset (supplyOf s) := by
  simp only [sampleOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
  obtain ⟨t,ht,g,hg,eq⟩ := proof_sound hw.2
  have lay : (labels s).map (fun x i => H i x) = layout w.1 := by
    rw [layout,← he,labels,List.map_flatMap,List.flatMap_map]
    exact List.flatMap_congr (by intro d hd; exact (hs d hd).2.1)
  obtain ⟨p,hp,hp',hr,hmm⟩ := cover_list _ _ _ lay hn t ht
  have plan' := plan_actual hc _ hw.1.2 s hs he hn _ hr
  have hset : univ.image p = (labels s).toFinset := by ext x; simp [hmm x]
  refine ⟨_,plan',fun i => pushFlow p (net (decode w.1 i) (g i)),fun i => ?_,?_⟩
  · rw [← hset]
    exact push_patch (p' := decode w.1 i) p hp.injOn (fun j _ => congrFun (hp' j) i)
      ⟨g i,fun x _ => ⟨mem_univ _,hg i x⟩,by simp⟩
  · rw [← map_sum,← push_plan,← map_add,eq,map_zero]

end Lift


private theorem realize_order {M : Multiset (Packet R)} {L : List ℕ}
    (hs : (↑L : Multiset ℕ) ≤ M.map Packet.code) :
    ∃ a b : List (Packet R), a.map Packet.code = L ∧ M = ↑(a++b) := by
  induction L generalizing M with
  | nil => exact ⟨[],M.toList,rfl,by simp⟩
  | cons x l ih =>
    change x ::ₘ (↑l : Multiset ℕ) ≤ M.map Packet.code at hs
    have hm : x ∈ M.map Packet.code := Multiset.mem_of_le hs (Multiset.mem_cons_self _ _)
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hm
    obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem hd
    rw [Multiset.map_cons,Multiset.cons_le_cons_iff] at hs
    obtain ⟨a,b,he,ht⟩ := ih hs
    exact ⟨d::a,b,by rw [List.map_cons,he],by rw [ht]; rfl⟩

section Removal

variable [Fintype R] [DecidableEq R] {H : Fin 4 → R → Bool} {k : ℕ}

omit [Fintype R] in
private theorem charge_list (s : List (Packet R))
    (hs : ∀ t ∈ s, item H k t) (i : Fin 4) :
    (s.map (fun t => value t.code i)).sum = ((labels s).map (vec (H i))).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have h := (hs a (by simp)).2.1
    have ht := ih fun d hd => hs d (List.mem_cons_of_mem _ hd)
    have eq : labels (a::s) = names a ++ labels s := List.flatMap_cons
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ht]
    unfold value
    rw [← h,List.map_map]
    rfl

private theorem solve_words (hc : Fintype.card R = 2*k+2)
    (E : List Sample) (D : List Node)
    (hE : E.all sampleOK = true) (hD : D.all (stateOK E D) = true)
    (start : ∃ d ∈ D, d.1 = [])
    (s : List (Packet R)) (hs : ∀ d ∈ s, item H k d)
    (hn : (labels s).Nodup) (hz : ∀ i, ∑ x ∈ (labels s).toFinset, vec (H i) x = 0) :
    fits H (labels s).toFinset (supplyOf s) := by
  induction s using WellFounded.induction (measure List.length).wf with
  | h s ih =>
    by_cases he : s = []
    · subst s
      exact ⟨0,by simp [supplyOf],fun _ => 0,fun i => patch_empty _,by simp⟩
    let M := (↑s : Multiset (Packet R)).map Packet.code
    have hne : M ≠ 0 := by simpa [M] using he
    have hk (a) (ha : a ∈ M) : a ∈ kinds := by
      obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp ha
      exact (hs d hd).1
    have hv (i : Fin 4) : (M.map (fun t => value t i)).sum = 0 := by
      unfold M
      rw [Multiset.map_map,Multiset.map_coe,Multiset.sum_coe]
      exact (charge_list s hs i).trans ((List.sum_toFinset _ hn).symm.trans (hz i))
    obtain ⟨w,hw,hle⟩ := state_sound hD start M hne hk hv
    obtain ⟨a,b,eq,hab⟩ := realize_order hle
    have hp : s.Perm (a++b) := Multiset.coe_eq_coe.mp hab
    have hL : (labels s).Perm (labels a ++ labels b) := by
      have e : (labels s).Perm (labels (a++b)) := hp.flatMap (fun _ _ => .refl _)
      simpa only [labels,List.flatMap_append] using e
    have hset : (labels s).toFinset = (labels a).toFinset ∪ (labels b).toFinset := by
      rw [← List.toFinset_append]
      ext x
      simp only [List.mem_toFinset,hL.mem_iff]
    obtain ⟨ha,hb,dis⟩ := List.nodup_append.mp (hL.nodup_iff.mp hn)
    have hd : Disjoint (labels a).toFinset (labels b).toFinset :=
      disjoint_left.mpr fun x h1 h2 => dis x (List.mem_toFinset.mp h1) x (List.mem_toFinset.mp h2) rfl
    have hw' := List.all_eq_true.mp hE w hw
    have hfa := fit_sample (H := H) hc hw'
      (fun d hm => hs _ (hp.mem_iff.mpr (List.mem_append_left b hm))) eq ha
    have hz' (i) : ∑ x ∈ (labels b).toFinset, vec (H i) x = 0 := by
      obtain ⟨v,_,w,hw,_⟩ := hfa
      have ht := hz i
      rwa [hset,sum_union hd,patch_zero (hw i),zero_add] at ht
    have ha' : a ≠ [] := by
      intro h0
      rw [h0,List.map_nil] at eq
      have hem : w.1 ≠ [] := by
        have h1 := (Bool.and_eq_true _ _ ▸ hw' : _ ∧ _).1
        simp only [Bool.and_eq_true] at h1
        exact fun e => by simp [e] at h1
      obtain ⟨u,U,e⟩ := List.exists_cons_of_ne_nil hem
      rw [e,keys,List.flatMap_cons,unpack] at eq
      split at eq <;> simp at eq
    have smaller : b.length < s.length := by
      have heq := hp.length_eq
      rw [List.length_append] at heq
      have := List.length_pos_of_ne_nil ha'
      omega
    have hfb := ih b smaller
      (fun d hm => hs d (hp.mem_iff.mpr (List.mem_append_right a hm))) hb hz'
    have heq : supplyOf s = supplyOf a + supplyOf b := by
      rw [supplyOf,(hp.map Packet.cols).sum_eq,List.map_append,List.sum_append]
      rfl
    rw [hset,heq]
    exact hfa.add hfb hd

end Removal


private def totalSign (u : Fin 4 → Bool) : ℤ :=
  sgn (u 0) + sgn (u 1) + sgn (u 2) + sgn (u 3)

private theorem spread (u : Fin 4 → Bool) (h : ∃ i j, u i ≠ u j) :
    totalSign u = -2 ∨ totalSign u = 0 ∨ totalSign u = 2 := by
  have e : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
  have k : ∀ a b c d : Bool, let v := ![a,b,c,d]
      (∃ i j, v i ≠ v j) → totalSign v = -2 ∨ totalSign v = 0 ∨ totalSign v = 2 := by
    decide +kernel
  have t := k (u 0) (u 1) (u 2) (u 3)
  rw [e] at t
  exact t h

private theorem one_type (u : Fin 4 → Bool) (hu : totalSign u = 0) :
    ∃ d ∈ kinds, ¬ d < 16 ∧ [u] = display d := by
  have e : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
  have k : ∀ a b c d : Bool, let v := ![a,b,c,d]
      totalSign v = 0 → ∃ t ∈ kinds, ¬ t < 16 ∧ [v] = display t := by decide +kernel
  have t := k (u 0) (u 1) (u 2) (u 3)
  rw [e] at t
  exact t hu

set_option maxHeartbeats 2000000 in
private theorem two_type (u v : Fin 4 → Bool) (hu : totalSign u = -2) (hv : totalSign v = 2) :
    ∃ d ∈ kinds, d < 16 ∧ [u,v] = display d := by
  have e : ![u 0,u 1,u 2,u 3] = u := by funext i; fin_cases i <;> rfl
  have f : ![v 0,v 1,v 2,v 3] = v := by funext i; fin_cases i <;> rfl
  have k : ∀ a b c d p q r s : Bool,
      totalSign ![a,b,c,d] = -2 → totalSign ![p,q,r,s] = 2 →
        ∃ t ∈ kinds, t < 16 ∧ [![a,b,c,d],![p,q,r,s]] = display t := by decide +kernel
  have t := k (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) (v 3)
  rw [e,f] at t
  exact t hu hv

private def mass (H : Fin 4 → R → Bool) (x : R) : ℤ := totalSign (fun i => H i x)

section Collections

variable [Fintype R] [DecidableEq R] {H : Fin 4 → R → Bool}
  {k : ℕ} {S : Multiset (R → Bool)}

private theorem gather (hvar : ∀ x, ∃ i j, H i x ≠ H j x)
    (hS : Routed k S) (s : Finset R)
    (he : ∀ x, charge S x = if x ∈ s then -mass H x else 0) :
    ∃ (b : Multiset (R → Bool)) (L : List (Packet R)), S = b + supplyOf L ∧ 0 ∈ flows b ∧
      (∀ d ∈ L, item H k d) ∧ (labels L).Nodup ∧ (labels L).toFinset = s := by
  have hm (x : R) : mass H x = -2 ∨ mass H x = 0 ∨ mass H x = 2 :=
    spread _ (hvar x)
  induction s using Finset.strongInductionOn generalizing S with
  | _ s ih =>
    by_cases hpos : ∃ x, 0 < charge S x
    · obtain ⟨x,hx⟩ := hpos
      obtain ⟨U,T,y,eq,ht,hy,hu,hri⟩ := route hS hx
      have ne : x ≠ y := by rintro rfl; omega
      have xs : x ∈ s := by by_contra hh; rw [he,if_neg hh] at hx; omega
      have ys : y ∈ s := by by_contra hh; rw [he,if_neg hh] at hy; omega
      rw [he,if_pos xs] at hx
      rw [he,if_pos ys] at hy
      have xh : mass H x = -2 := by have := hm x; omega
      have yh : mass H y = 2 := by have := hm y; omega
      let t := (s.erase x).erase y
      have hh (z : R) : charge T z = if z ∈ t then -mass H z else 0 := by
        have hz := he z
        rw [eq,charge_add,hu,Pi.add_apply,delta] at hz
        by_cases ex : z = x
        · subst z
          simp [xs,ne,xh] at hz
          simp [t]; omega
        by_cases ey : z = y
        · subst z
          simp [ys,ne.symm,yh] at hz
          simp [t]; omega
        simp [t,ex,ey] at hz ⊢
        exact hz
      obtain ⟨b,L,hT,hb,hL,hn,hl⟩ := ih t
        (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset xs)) ht hh
      obtain ⟨d,hd,hs,hd'⟩ := two_type (fun i => H i x) (fun i => H i y) xh yh
      let D : Packet R := ⟨d,x,y,U⟩
      have hw : item H k D := by
        refine ⟨hd,?_,?_⟩
        · simpa only [names,D,if_pos hs,List.map_cons,List.map_nil] using hd'
        · simpa only [D,if_pos hs] using hri
      have el : labels (D::L) = x::y::labels L := by simp [labels,D,names,hs]
      have xn : x ∉ labels L := by rw [← List.mem_toFinset,hl]; simp [t]
      have yn : y ∉ labels L := by rw [← List.mem_toFinset,hl]; simp [t]
      refine ⟨b,D::L,?_,hb,by simp [hw]; exact hL,?_,?_⟩
      · change S = b + (U + supplyOf L)
        rw [eq,hT,add_left_comm]
      · rw [el]; simp [hn,xn,yn,ne]
      · rw [el,List.toFinset_cons,List.toFinset_cons,hl,insert_erase
          (mem_erase.mpr ⟨ne.symm,ys⟩),insert_erase xs]
    push Not at hpos
    have hz : charge S = 0 := by
      funext u
      exact (sum_eq_zero_iff_of_nonpos (fun i _ => hpos i)).mp (total_zero hS) u (mem_univ u)
    by_cases hs : s = ∅
    · exact ⟨S,[],by simp [supplyOf],hS.balanced hz,by simp,by simp [labels],by simp [labels,hs]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hs
    have hzero (z) (ht : z ∈ s) : mass H z = 0 := by
      have := he z
      simpa [hz,ht] using this.symm
    have hh (z) : charge S z = if z ∈ s.erase x then -mass H z else 0 := by
      rw [hz,Pi.zero_apply]
      split
      next h => rw [hzero z (mem_of_mem_erase h),neg_zero]
      next => rfl
    obtain ⟨b,L,hT,hb,hL,hn,hl⟩ := ih _ (erase_ssubset hx) hS hh
    obtain ⟨d,hd,hs',hd'⟩ := one_type (fun i => H i x) (hzero x hx)
    let D : Packet R := ⟨d,x,x,0⟩
    have hw : item H k D := by
      refine ⟨hd,?_,?_⟩
      · simpa only [names,D,if_neg hs',List.map_cons,List.map_nil] using hd'
      · simp [D,hs']
    have el : labels (D::L) = x::labels L := by simp [labels,D,names,hs']
    have xn : x ∉ labels L := by rw [← List.mem_toFinset,hl]; simp
    exact ⟨b,D::L,by simpa [supplyOf,D] using hT,hb,by simp [hw]; exact hL,by simp [el,xn,hn],
      by rw [el,List.toFinset_cons,hl,insert_erase hx]⟩


private theorem four_exceptional (hc : Fintype.card R = 2*k+2)
    (E : List Sample) (D : List Node)
    (hE : E.all sampleOK = true) (hD : D.all (stateOK E D) = true)
    (start : ∃ d ∈ D, d.1 = [])
    (hg : good (tab H)) (hvar : ∀ x, ∃ i j, H i x ≠ H j x)
    (hS : Routed k S) (hz : charge (tab H + S) = 0) :
    0 ∈ flows (tab H + S) := by
  have he (x) : charge S x = if x ∈ univ then -mass H x else 0 := by
    rw [charge_add,charge_tab,Fin.sum_univ_four,add_eq_zero_iff_neg_eq] at hz
    rw [if_pos (mem_univ _),← hz]
    rfl
  obtain ⟨b,L,hL,hb,hs,hn,ht⟩ := gather hvar hS univ he
  have bal (i) : ∑ x ∈ (labels L).toFinset, vec (H i) x = 0 := by
    rw [ht]
    exact hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  obtain ⟨v,hv,w,hw,eq⟩ := solve_words hc E D hE hD start L hs hn bal
  rw [ht] at hw
  have hi : (∑ i, w i) ∈ flows (tab H) := by
    have he' : flows (tab H) = ∑ i, choices (H i) := by
      rw [sum_eq_multiset_sum]; simp [flows,tab]
    rw [he',Set.mem_fintype_sum]
    exact ⟨w,fun i => patch_finish (hw i),rfl⟩
  rw [hL,flows_add,flows_add]
  exact Set.mem_add.mpr ⟨_,hi,_,Set.mem_add.mpr ⟨_,hb,_,hv,zero_add _⟩,eq⟩

end Collections

private theorem via_four {J : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq R]
    {k : ℕ} (hc : Fintype.card R = 2*k+2)
    (E : List Sample) (D : List Node)
    (hE : E.all sampleOK = true) (hD : D.all (stateOK E D) = true)
    (start : ∃ d ∈ D, d.1 = [])
    (A : I → R → Bool) (hg : good (tab A)) (hz : charge (tab A) = 0)
    (e : (Fin 4 ⊕ (J ⊕ J)) ≃ I)
    (hvar : ∀ x, ∃ i j, A (e (.inl i)) x ≠ A (e (.inl j)) x)
    (hp : ∀ i, (common (A (e (.inr (.inl i)))) (A (e (.inr (.inr i)))) true).card ≤ 1) :
    0 ∈ flows (tab A) := by
  let H := fun i => A (e (.inl i))
  let B := fun i => A (e (.inr i))
  have expr {Y : Type} [Fintype Y] (G : Y → R → Bool) :
      tab G = ∑ i, ({G i} : Multiset (R → Bool)) := by
    rw [tab, ← Multiset.sum_map_singleton (univ.val.map G), Multiset.map_map]
    rfl
  have eq : tab A = tab H + tab B := by
    rw [expr,expr,expr,← e.sum_comp,Fintype.sum_sum_type]
  rw [eq] at hz ⊢
  have hv (i) := hg (A i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  apply four_exceptional hc E D hE hD start ((good_add _ _).mp (eq ▸ hg)).1 hvar _ hz
  rw [tab_pairs B (Equiv.refl _)]
  exact routed_sum _ _ fun i _ => routed_pair hc (hv _) (hv _) (hp i)

private def fourData : List Sample := [
  ([0],16843009),
  ([54,60,22,22],553978834314107098846946106029083349701915935015),
  ([55,56,26,26],276334593897360479476510225443951860208756035880),
  ([1,76,22,22],89262823918453473838673904979780257142),
  ([1,88,26,26],89262823918453473838673904979780257142),
  ([1,4],2522335753777844274),
  ([54,139,28,28],642738239264434750772219426761347981890269057320),
  ([54,7,28,28],106925684653673432797549902419760345382),
  ([1,136],21396783454334123843173695570),
  ([54,220],85190731272460749007737007217003819302),
  ([1,139,26,28],112268552654944045537546474131089997922),
  ([1,140,21,22],69319536198149962232196409544445141877),
  ([1,141,22,22],89262823918453473838664372213969658742),
  ([54,22,28],352123907403509445270126885),
  ([55,158,28,28],275579330378411541598018930469666621296235352360),
  ([55,174],89096592142251824863574516626144846117),
  ([1,152,25,26],66822061692185802391411818520730018677),
  ([1,153,26,26],89262823918453473838664372213969658742),
  ([1,156],10915397223014629207306354770),
  ([1,158,22,28],69319536208731297977117589392648781922),
  ([55,26,28],14953374743354445792619286820),
  ([56,174,19,19],555400681042259995413126545177833267091841974565),
  ([56,12,19,19],108249722724802343284394681945186918692),
  ([1,174,19,22],112268552664321461166838555874538423667),
  ([56,19,26],352123907403509445270126885),
  ([60,220,19,19],218549309701649099976500341806830491576601739555),
  ([1,220,19,26],69319536198149962232196409544445141877),
  ([1,11,26,26],15575805910671705960120066900),
  ([60,19,22],10219367627104487338771022115),
  ([1,14,22,22],15575805910671705960120066900),
  ([1,22,26],2522335753777844274),
  ([68,75,28,28],642646597182335910986203468269504314394072531240),
  ([73,76,22,22],553978834314096714213772124918012873304995103015),
  ([2,84,28,28],89262823902705696598121497689380308342),
  ([68,109,21,21],555400681042250297688121562113830386412135350565),
  ([2,105],21396783412847544638092936515),
  ([68,221],85190731287837758037241784052541124902),
  ([2,107,25,28],49696913369962266525651832866267489652),
  ([68,12,21,21],108249722724182921725494775865618227492),
  ([2,109,21,22],112268552644458509826668823026185143667),
  ([68,21,28],352123865916915100680405285),
  ([2,139,28,28],109595229645989425473359521049754280822),
  ([73,153,26,26],549693084008522993696167285913673980899104231720),
  ([71,188],85357813949919783667610075793881113462),
  ([2,153,26,28],46883337509047677208684237412867515252),
  ([76,156,21,21],218549309701232776890775686784055663293402251555),
  ([2,156,21,28],69319536188166428282374409263077794677),
  ([2,7,28,28],15575805279974985361660060500),
  ([2,8],2522315073825869874),
  ([73,11,26,26],106925684663629618158016910720852390182),
  ([2,188,19,22],69319536188166428282374409263077794677),
  ([2,190,22,22],89262823902664753680715017865379783542),
  ([73,22,26],352123865916915100680405285),
  ([75,221,26,26],275579330378411541587537543613617319117345624360),
  ([2,220],10915396302789950071710629970),
  ([2,221,22,26],69319536197840450682298474256407937122),
  ([75,26,28],14953374740914057889996362020),
  ([76,21,22],10219366960878589922712551715),
  ([2,13,22,22],15575805279974985361660060500),
  ([2,22,28],2522315073825869874),
  ([84,94,28,28],458181976107704770295177110325987484686931411240),
  ([88,93,26,26],189944422658179898692342789149941859399894565155),
  ([84,105,25,25],373382172956746264616332305890865635471751872805),
  ([84,8,25,25],44222942189800294003425274290502656292),
  ([84,190],21626635655674542519334269759794925862),
  ([3,105,25,26],24284503239203259247980824103492126067),
  ([3,109],10219367627104489811562530115),
  ([3,110,21,28],26781977745748907685633568890564183667),
  ([84,25,28],352123865916915100680405285),
  ([88,136,25,25],207822738373035234679734846858020884976012427555),
  ([86,173],87848598836465155935402106532054180692),
  ([3,136,25,28],23943109869211072211814263853085500277),
  ([93,141,22,22],591082820980156272332252494210159911709002010920),
  ([3,141,22,28],25423543144139214192850331089005192052),
  ([3,6,28,28],4994470168002972566925878100),
  ([3,158,28,28],21450787183310329446558260977744552822),
  ([3,173,19,26],26781977745126476171503856433271998067),
  ([3,174],10219367002365186740093781315),
  ([88,25,26],10219366960878589922712551715),
  ([94,190,22,22],578247782798357299784484676765839885732455747880),
  ([3,190,22,26],25423543144794300871201484020044014452),
  ([3,9,26,26],4994470168002972566925878100),
  ([3,221,26,26],21450787183310329446558260977744552822),
  ([3,12],1167033741231591474),
  ([93,14,22,22],109583552227017623446914762893884223782),
  ([93,22,26],5575958134174368139400204580),
  ([94,22,28],21355840777609914579705418020),
  ([3,26,28],1167033741231591474),
  ([4,141,21,21],89262823918453473838664372213969658742),
  ([4,153,25,25],89262823918453473838664372213969658742),
  ([105,190,19,19],555400681042259995413126856296184916806939773315),
  ([105,13,19,19],108249722724802343288009763755703732067),
  ([4,190,19,21],112268552664321461166838555874538423667),
  ([105,19,25],352123907403476717117965635),
  ([109,221,19,19],189944422658611795103318085717996744813880609155),
  ([4,221,19,25],69319536198149962232196409544445141877),
  ([4,11,25,25],15575805910671705960120066900),
  ([109,19,21],10219367627104526903470523715),
  ([4,14,21,21],15575805910671705960120066900),
  ([4,21,25],2522335753777844274),
  ([5],16843009),
  ([136,141,21,21],553978834314096714213771972552661541690712491265),
  ([136,11,25,25],106925684663629618157872790194165741057),
  ([6,173,19,21],69319536188166428280194857757665752577),
  ([6,174,21,21],89262823902664753677048452754344207617),
  ([136,21,25],352123865916879899734525185),
  ([6,9],2522315073510318849),
  ([139,220,25,25],275579330378411541587537221641655246220727689985),
  ([6,220,21,25],69319536197840450682081489351863575297),
  ([6,221],10915396302789895222045516545),
  ([139,25,28],14953374740914034998409241345),
  ([6,12,21,21],15575805279974947769206068225),
  ([141,21,22],10219366960878589777254097665),
  ([6,21,28],2522315073510318849),
  ([153,156,25,25],469599948455082402499380314651023316205559096065),
  ([158,174,21,21],578247782798357299784484427029093820001568629505),
  ([7,174,21,25],25423543144794300870200203255247890177),
  ([7,8,25,25],4994470168002934974471885825),
  ([7,188,19,25],26781977745126476166734231557809513217),
  ([7,190],10219367002365147029935825665),
  ([153,25,26],10219366960878589777254097665),
  ([7,220,25,25],21450787183310329441789473943027140097),
  ([156,14,21,21],109583552227017623446770642367197574657),
  ([156,21,25],5575958134174365928079381505),
  ([7,13],1167033740916040449),
  ([158,21,28],21355840777609891688118297345),
  ([7,25,28],1167033740916040449),
  ([8,190,19,19],89262823902664753680715017865379783542),
  ([8,13,19,19],15575805279974985361660060500),
  ([174,19,21],10219367624664139000847598915),
  ([8,19,25],2522315073825869874),
  ([9,12,19,19],15575805279974947769206068225),
  ([190,19,22],10219367624664099290689643265),
  ([9,19,26],2522315073510318849),
  ([10],16843009),
  ([220,13,19,19],109583552217061278153032552241659475457),
  ([220,19,25],5575958134174365928079381505),
  ([221,19,26],21355840777609891688118297345),
  ([11,14],1167013060964066049),
  ([11,25,26],1167013060964066049),
  ([12,19,21],1167033741231591474),
  ([13,19,22],1167033740916040449),
  ([14,21,22],1167013060964066049),
  ([15],16843009),
  ([19,28],16843009),
  ([21,26],16843009),
  ([22,25],16843009)]

private def fourStates : List Node := [
  ([],0,1288191888691457499083480836642953758338245456451964764259129464358088628322816),
  ([1],2,5024471340463530437252502267737689927219923843864029943904849682935840768),
  ([2],1,1346083037383800771799012700725996928794294369846888398982296612862987813781504),
  ([3],1,1375031059693129820654905446978168905757612497850922525694665192934910589927424),
  ([4],6,10460459306854448240330801853780067227047046154788799638846230371240448),
  ([6],1,1432927104311787918366690939482512859684248856082334957806431530306330270105600),
  ([7],1,1461875126621116967222583685734684836647554224665876557048032866466427022868480),
  ([8],6,11107498026866063595402810215869561204157094113693972857925602704987648),
  ([9],2,5797466931304073581445194924312719159880103014818793428740195577097093120),
  ([11],2,5907894872852722602044151018109145527108930504484085274266956347778007040),
  ([12],7,168697109138517045528086840883711326770198193515117636839424),
  ([13],3,87176388901050222448151443509644977452618667648729327016607744),
  ([14],3,87979857923179717585922424555766120380476457562416754722865152),
  ([19],1,1042128803135845758812138865078191170679466986264267028439941691451077216436224),
  ([21],2,4003012881138526996712158400120693988445145725918571632971217546927669248),
  ([22],6,7872304426807986820042768405428398671600353218099519440005653666579968),
  ([25],3,58653238615453145057281616370598214812061575301924977593286656),
  ([26],7,113772468953883588844523683431278075765119976535342249503744),
  ([28],11,431014370868531241413285101386026324580772753206411264),
  ([1,6],1,1693459305095749358069725655752060652354112314788675189836918793352899159130112),
  ([1,12],3,95211079122345173825861253971363466971377380595178460078407680),
  ([1,14],3,96416282655539416532517725540557224043878768207621802879352832),
  ([1,26],3,12052035331942427066564715692712739067989287847168475444281344),
  ([2,9],2,6791318405241914766835799768480613887586047663189203625219247748228841472),
  ([2,12],3,100031893255122144652487140248271598573442259544279121649467392),
  ([2,13],3,101237096788316387359143611817652334109455248687531277707902976),
  ([2,28],3,23702336152820106564243940862193773838960609734679514090307584),
  ([3,8],2,7122602229887861828632668049869896817392042727298910017841638019329687552),
  ([3,9],2,7205423186049348594081885120217236690739742667899658103171704344637603840),
  ([3,13],2,7288244142210835359531102190564561251380931166269550342174843113769533440),
  ([3,28],2,2401807728683116198027295040072427571327912934911380124566454664301641728),
  ([2,4],1,1830962411065062340135216200449877542929873251056392535977833770737082405224448),
  ([4,13],7,211852183569300475779457893203758395258390664193214246816256),
  ([4,14],7,214206096720070481065896314154430165520886578603915112090112),
  ([4,25],7,77679133975410174452467894287131319639963094077870333495808),
  ([6,8],6,15043650240270057005424194418580649564909885863700443273991784629276672),
  ([6,12],7,220483198455457161829732103667640623189821109497733838917632),
  ([6,13],3,113690866631323561994593818033206341087467539526421004031098880),
  ([6,28],7,88664062012336865789180525782814929652128103967007082402816),
  ([7,8],6,15475009386944467242138866659973618798936502664871949897594278068238848),
  ([7,9],2,8006025762277053993424316800241359648337488167644221765332977317872402432),
  ([7,12],6,15744608853615973640085536810844240458631525282176684840664603933287424),
  ([7,28],6,6793906560121961228256087801953978286759184037740812307893779158419968),
  ([1,8],2,6680890463693265746236843674684180969920358871243856402968274693297012736),
  ([8,13],11,885973984563091996238419375071273645467704551737917440),
  ([8,14],7,233822039643153858452883156101954183517497420099297917132288),
  ([8,25],11,389110195922979592942549049862385843286987281851744256),
  ([4,9],6,14827970666932851887066858297883980600588912042594566615448865276168704),
  ([9,12],11,897946605976106752944343961220886954740649858643787776),
  ([9,14],3,120922087830489018234532647448759953732615163537561795422060544),
  ([9,26],11,398089661982740660471992489474594710713378494771363840),
  ([4,11],6,14881890560267153166656192328046620568797834366028108824037990866618880),
  ([6,11],1,2055309583962362468768384983904210364395560429411757863261774732406227669614592),
  ([11,12],6,16445567466961890274746879203093764963241270301542405982097888922687488),
  ([11,26],6,7494865173467877862917430194203248078054236772602388257299137991140864),
  ([12,21],11,419041749455516484707360515236415522479754359233052672),
  ([11,13],2,8475344513858812330969880198876198995450274230514385903069203496156790784),
  ([13,22],11,422034904808770173883841661773816763816211718419251200),
  ([7,14],1,2127679639735685090908116849534640306803856665699979434098182491435702201352192),
  ([14,22],7,111418555803113583558085262349404698074908045849314048729088),
  ([8,19],6,7009586133459166346613423922651780251793065026513855348979704912834560),
  ([9,19],2,3671729056492579934915290118731404338037740563196171408041292764901539840),
  ([12,19],7,109849280369266913367126315107057507773457349192864025966592),
  ([13,19],3,56644566060129407212854163755228172011043022297466009374687232),
  ([4,21],6,5338069440095826679344068987253156006367366386705119171704017555294720),
  ([6,21],1,817781630238545630178970081623858349213772859317630662218617190659445695184896),
  ([14,21],3,57046300571194154781739654278198740282364198469074236957786112),
  ([1,22],2,828209561614867654492170703473263471313059230185301329180222250494722048),
  ([2,22],1,426983329062603470624418007219536660208975019941537451722207620644134149160960),
  ([7,25],1,911862702743865038960621506943417274344521827035272565842316273075118334279680),
  ([11,25],2,3837370968815553465813724259426037891403453519769544568653909729887649792),
  ([3,26],1,629619485227906812615667230984740498952199433078322055115423153094764263374848),
  ([1,6,12],3,131768919629237202594440891571981037834559617475055711804194816),
  ([1,6,13],3,132170654140301950163326382095129711015202557371012151779524608),
  ([1,6,28],3,5222548643841718395511376800318574632575754340377243930329088),
  ([1,8,12],11,993727577280224806591740650417778777417588012155404288),
  ([1,11,12],2,9220733119312193220012833832002117744324405037564882024302009644033769472),
  ([1,12,22],11,83808349891103296941472103047282705408569181468360704),
  ([1,7,14],1,2431633873983640103894990685182446064918690286853720764671500920797206696427520),
  ([1,8,14],3,135786264739884678283295796802915707806133476658657233960173568),
  ([1,14,22],3,11650300820877679497679225169560896761301006127959298025717760),
  ([1,7,26],1,144740111546645244279463731260859884816608089707320163190046652468910650032128),
  ([1,8,26],11,71835728478088540235547516897673879072736160967032832),
  ([1,11,26],2,745388605453380889042953633125930488714767738293305767306022155395792896),
  ([2,9,12],3,138196671806273163696608739941374210383342689855338327729766400),
  ([2,9,14],3,138598406317337911265494230464512742359183527214921688436178944),
  ([2,9,26],3,20890194575366873582045507200655051212158101598240884769423360),
  ([2,4,12],7,273053925489320613226856839943760139931422028698649857362432),
  ([2,7,12],1,2532951952066291774890615297065047984290301630851797335544386384539837232316416),
  ([2,12,22],7,44724349864630100442329999674582021161855371247100570541568),
  ([2,4,13],3,141410547894791144247692664126045126732985788871447143663009792),
  ([2,11,13],2,9745265841668276067857875277535171678620148642979130347523302936553717760),
  ([2,13,22],3,23300601641755358995358450339171231893040157303249914797490176),
  ([2,4,28],7,31385508676933403819178947341680223545943983712823219849728),
  ([2,7,28],1,340139262134616324056739768463020729319001296570748466910999832160260075814912),
  ([2,11,28],2,1545991181681086288385385313150065441108231184040711124475831377773723648),
  ([3,4,8],6,19357241707014159372570916832486656225365662986361752459033701022435840),
  ([3,6,8],1,2612559013416946659244320349258520920939415686698518555795893662626724462985216),
  ([3,8,26],6,4205751680075499807968054353581672968217431862781248165514702435298304),
  ([3,4,9],2,10048942680927060874505004535475354503313620438449147658542907315026132992),
  ([3,9,14],2,10104156651701385384804482582373596313181340110845886369923396202250895360),
  ([3,9,26],2,2236165816360142667128860899377787382457667612806261562881791060904771584),
  ([3,6,13],1,2663218052458272494742132655199821880625270652579079816195451629435102253023232),
  ([3,13,14],3,148240034582891852918746003018559717974453739922483979736842240),
  ([3,13,26],3,34147433440503543355266694462484220666349676422097154888171520),
  ([3,4,28],6,3666552746732487012074714051866241927277533909507697308677634901412352),
  ([3,6,28],1,535538412722587403834015805665181573821434850501433926459111282780647788118016),
  ([3,14,28],3,34549167951568290924152184985422463846010165508637486064074752),
  ([4,9,13],11,1116446946763626062827467658451300609454904314174373888),
  ([4,11,13],6,20219960000362979846000261315276524888295433638711974037764171805755904),
  ([4,13,21],11,290336069265607850118671214128087070042329752281284608),
  ([3,4,14],1,2684929069190269281384052214888950863347708762500545912976419638447179758043136),
  ([4,9,14],7,297377694713944001186720524011932001826516546544420824025600),
  ([4,14,21],7,76894496258486839356988420521762721378772950786922373974528),
  ([3,4,25],1,492116379258593830550176686286923608376408427894978499269868625141461579464704),
  ([4,9,25],11,278363447852593093412746627978477654293391907540959232),
  ([4,11,25],6,5176309760092922840576066896719571138559406524048818706284239912700416),
  ([6,8,13],7,301300883298560676664117892383055201977625322017238414266368),
  ([6,8,14],7,302085521015484011759597366079337093982947442769499554582528),
  ([6,8,25],7,82386960276950185025344736424891269147779562699639368978432),
  ([6,11,12],6,20920918613708896480661603707538991255132639018359738983663993890542080),
  ([6,12,21],7,87094786578490195598221578494198494860198673385191781894656),
  ([4,6,13],7,295808419280097330995761576637748493863535761003331847195136),
  ([6,13,22],7,87879424295413530693701051993994543830145236905504324882944),
  ([6,11,28],6,5931188266773140754826743319156076600590386719427180684170386671834624),
  ([1,7,8],2,9386375031635166750911267972696755891398225489636815383902023153541447680),
  ([7,8,14],6,21190518080380402878608273858430797984470982151732330690685185298537984),
  ([7,8,25],6,6308627520113249711952081530396046923215008665105800524767850383217664),
  ([4,7,9],6,20597399253703088803125599526493141838108610924305062779143687689210368),
  ([7,9,12],6,21298357867049005437786941918755652235623176679291117663652381557793792),
  ([7,9,26],6,6470387200116153550720083620894855365122747246893802799045396000320000),
  ([7,12,14],7,310716535901640697809871576536247666737159491485996949709824),
  ([7,12,25],7,96510439181570216743975262633447470344274746712789274862592),
  ([1,7,28],2,552139707743245102994780468982190619920751410570413534906874866530516992),
  ([7,14,28],7,98079714615416886934934209825087966891692200804816569671680),
  ([3,8,13],2,9993728710152736364205526488577139405611704059721790821420542518456483840),
  ([8,13,19],11,383123885216472214589586756787578446790562409252651008),
  ([8,9,14],11,1197262141301475670592458614961180149192938577276698624),
  ([8,14,21],11,386117040569725903766067903324983949036670345656926208),
  ([3,8,25],2,2153344860198655901679643829030438491627244267336231700448485064023474176),
  ([9,12,19],11,392103351276233282119030196399789857705907935815139328),
  ([9,14,22],11,395096506629486971295511342937190185892504861975773184),
  ([2,4,11],1,2576373985530285348174454416443305949735263157860485564405883521800048706846720),
  ([6,8,11],6,20866998720374595201072269677364951993785364729514657838701786668470272),
  ([11,12,13],11,1212227918067744116474864347648194933485118707125977088),
  ([11,12,25],11,407069128042501728001435929086804545567012843509252096),
  ([2,11,26],1,405272312330606683982498447530407677486503616039058720327229074535046151405568),
  ([11,13,26],11,410062283395755417177917075624204970184684986456866816),
  ([2,12,21],3,22898867130690611426472959815895793652377973135493829276729344),
  ([7,12,21],6,6632146880119057389488085711440537703073845102023884925496667626021888),
  ([3,13,22],2,2346593757908791687727816993174220044908660547064835350429430119110017024),
  ([3,14,22],1,622382479650574550401694044421697504711387505154164541781824992946474054582272),
  ([1,8,19],2,662567649291894123593736562778629067273880826631612181098031838404804608),
  ([8,14,19],7,101218265483110227316852104536692479516054001948605177605632),
  ([4,9,19],6,5014550080090019001808064806220422081977748057568384831447497444166144),
  ([9,14,19],3,53028955460546679092884749047345833776538490797983717436424192),
  ([1,12,19],3,11248566309812931928793734646647372766970085562095354846904320),
  ([11,12,19],6,7333105493464974024149428103681146577055362271286587894049004697891328),
  ([4,13,19],7,76109858541563504261508947016262230200689519584323764750848),
  ([11,13,19],2,3782156998041228955514246212527821687816296503358024144963795471497691136),
  ([2,4,21],1,289480223093290488558927462521719769633237548312360059128652323691696360521728),
  ([6,8,21],6,5661588800101634356880073168306938422223738331803769409735959311814656),
  ([6,13,21],3,44994265239251727715174938585621639830148654755880190710120448),
  ([7,14,21],1,904625697166532776746648320380374280103692486743599111109290218113511129612288),
  ([1,6,22],1,94081072505319408781651425319558925130836633484245469241351531111300395433984),
  ([2,9,22],2,1435563240132437267786429219353650643575611979612412915456630346823499776),
  ([7,9,25],2,3312838246459470617968682813892982340705133033256152140861481843500777472),
  ([6,11,25],1,796070613506548843537050521934729366491249381220920524839438783462072804966400),
  ([1,6,12,22],7,8631014886156686050274210462615225315441529344269389870592),
  ([1,6,13,22],3,4820814132776970826625886277092574765317970113725819581890560),
  ([1,6,7,28],1,50659039041325835497812305941300959685826227166486635145026474274046909349888),
  ([1,6,11,28],2,276069853871622551497390234491092757842623798246730796593438298644414464),
  ([1,8,12,19],11,65849417771581161882585223822865013898429559270801408),
  ([1,11,12,12],11,1236173160893773629886713519947417535000285748355661824),
  ([1,11,12,26],11,77822039184595918588509809972476804413465357173915648),
  ([1,2,12,22],3,1205203533194242706656471569290098518324654051052255566626816),
  ([1,7,14,28],3,7632955710230203808824319938707990253470866022438184641626112),
  ([1,8,8,14],11,1242159471600281008239675813022223402560665938171002880),
  ([1,8,14,22],11,68842573124834851059066370360267933852568797749182464),
  ([1,7,14,22],1,137503105969312982065490544697816890575778715665717089639747537640427815436288),
  ([1,7,8,26],6,862718293348820473429344482785924843466276806955315983182619016904704),
  ([1,7,9,26],2,469318751581758337545563398634847854172932641992726004137246136295489536),
  ([1,3,8,26],2,110427941548649020598956093796438957701716011573797273310910930499928064),
  ([1,6,11,26],1,72370055773322622139731865630429942408311854068135161259322535588888410324992),
  ([2,9,12,22],11,149657767662684458824057326870147779727291330410577920),
  ([2,9,14,22],3,20488460064302126013160016677437291073801607171886415041527808),
  ([2,7,9,26],1,318428245402619537414820208773891746596513074818745035505546405714637361250304),
  ([2,9,11,26],2,1352742283970950502337212149006308728439600132819940296391630216165851136),
  ([2,4,12,21],7,29816233243086733628219999794463066307455755225668519987712),
  ([2,7,12,12],7,328763203390877405005899471074728198717143547102334958969856),
  ([2,7,12,28],7,36093334978473414392055789217670752066371224504199349806080),
  ([2,4,4,13],7,329547841107800740101378944741220282274289163085353557428736),
  ([2,4,13,22],7,30600870960010068723699473460955169207414485042753913752064),
  ([2,11,13,26],3,22095398108561116288701978769957826236256150742841244373745664),
  ([2,11,13,22],2,1518384196293924033235646289700957339298426748152029573769574061784956928),
  ([2,3,4,28],1,238821184051964653061115156580418809947380336438888927388232010628303050244096),
  ([2,4,11,28],6,1995036053369147344805359116451198393033902096378916854689834533915136),
  ([2,7,9,28],2,1214707357035139226588517031760766603045765374828588420264379714564521984),
  ([2,6,11,28],1,296717228670622750772900649084762763874022463961148668903868969161026833481728),
  ([3,4,8,25],6,3396953280060980614128043900971034866572473488217733550220363754899968),
  ([3,6,8,8],6,22808114880409441266288294763625169616205215364904882188518493274509312),
  ([3,6,8,28],6,3828312426735390850842716142363349621964665691436319161821551659061248),
  ([3,8,13,26],11,227479806847280377412567136842625164402547111025967104),
  ([3,4,4,9],6,22915954667078043825466962823972141556593273000130852059065224325237248),
  ([3,4,9,26],6,3504793066729583173306711961318007471574529015901639872670624945801728),
  ([3,9,14,14],3,171138901713582464345218962834421285060395086467028455927054336),
  ([3,9,14,26],3,32138760885179805510839241846910719942224527504816875673485312),
  ([3,6,13,13],3,171540636224647211914104453357488194777289317440632686135738368),
  ([3,6,13,28],3,29326619307726572528640808185295304454074352490855520211566592),
  ([3,13,14,22],3,33745698929438795786381203939251882544746776615459990221619200),
  ([3,11,13,26],2,2263772801747304922278599922826876088172557555202525696803840264136294400),
  ([3,4,14,28],7,52570727033863451397124736506832252393109966223250617797120),
  ([3,7,14,28],1,542775418299919666047988992228224568062223683089165051868373044511183109881856),
  ([4,9,13,19],11,272377137146085715059784334903669379414895657034186752),
  ([4,11,13,13],11,1284063646545832656710411864545865676467247101191913472),
  ([4,11,13,25],11,284349758559100471765708921053281169965960251954954240),
  ([2,4,13,21],3,15667645931525155186534130400349153085623404607948345944571904),
  ([4,6,13,21],7,69048119089253488402193683724371544581838170572068600416768),
  ([4,9,9,14],11,1287056801899086345886893011083268577920599070968905728),
  ([4,9,14,21],11,275370292499339404236265481441072280922290822339887104),
  ([3,4,14,21],1,484879373681261568336203499723880614135579053853375196226725542296830294884352),
  ([3,4,9,25],2,1794454050165546584733036524192032062182094107733365338568532603969732608),
  ([4,7,9,25],6,4798870506752813883450728685499638263357244292696287305216972083169792),
  ([2,4,11,25],1,267769206361293701917007902832590786910692838589276818869197940642280684650496),
  ([6,8,13,21],11,308295001385129985177558093352504756760639371332288512),
  ([6,8,14,21],7,81602322560026849929865262589167811117352207782700342317056),
  ([3,6,8,25],1,513827395990590617192096245976052591098897214633783332878234040904086636724224),
  ([6,8,11,25],6,5499829120098730518112071077763762509812192408666531524472728826417152),
  ([6,11,12,25],7,84740873427720190311783157487116282558953107524948536070656),
  ([1,6,12,21],3,4419079621712223257740395753943901584675030217769379606560768),
  ([6,11,12,21],6,5823348480104538195648075258807998077895838141737018394245972150981120),
  ([3,6,13,22],1,528301407145255141620042619102138579580615279516300303586999202842156027871232),
  ([7,8,14,14],7,339748131427804096342612102618583123911632885416642304024064),
  ([7,8,14,25],7,91017975163106871075618946723979342173577050929754936450560),
  ([1,7,8,25],2,441711766194596082395824375185730905021588261703994408411391759497560064),
  ([7,9,12,25],11,353192331683935322824775291413551824515121530194886656),
  ([7,12,14,21],7,95725801464646881648495788791385091985653817513103767643136),
  ([7,11,12,25],6,6524307093450454830309417651070510967712895993440334973392904043111424),
  ([3,8,13,19],2,2098130889424331391380165782132222288007635395558868602314614806430089216),
  ([6,8,13,19],7,80817684843103514834385788892885919112030087030439202000896),
  ([8,9,14,19],11,380130729863218525413105610250175447771228068768645120),
  ([7,8,14,21],6,6254707626778948432362747500225410485536943760895353125879960844639744),
  ([2,9,12,19],3,20086725553237378444274526154298759097960769812303054335115264),
  ([7,9,12,19],6,6362547413447550991541415560546776842428198669203640509120981479728128),
  ([3,9,14,22],2,2208558830972980411979121875928684384883366990994531967280231824689725440),
  ([11,12,13,19],11,404075972689248038824954782549399074936174248161968128),
  ([2,7,12,21],1,332902256557284061842766581899977735078171944920925374884563163210409209495552),
  ([1,8,14,19],3,9239893754489194084366282031049152857878335483926130506858496),
  ([4,9,14,19],7,72186669956946828784111578454357094877129784895707755317760),
  ([1,11,12,19],2,717781620066218633893214609676822386930600268143639926484432281959137280),
  ([4,11,13,19],6,5122389866758621560986732866545540849501103783385879662019689493563904),
  ([1,1,6,12,22],3,401734511064747568885490523090995078369522733312397518307328),
  ([1,6,6,11,28],1,43422033463993573283839119378257965444994357901725020249458139586910127915008),
  ([1,11,12,12,19],11,74828883831342229412028663435073856789210007325900800),
  ([1,7,7,14,28],1,101318078082651670995624611882601919371631845457704413377417042637954962423808),
  ([1,8,8,14,19],11,62856262418327472706104077285462038604058098053152768),
  ([1,1,7,8,26],2,55213970774324510299478046898217479684326159262452761322290402964799488),
  ([2,2,9,12,22],3,12855504354071922204335696738763527386610856340280486576259072),
  ([2,7,9,9,26],2,1159493386260814716289038984862550399426156503051225327823079520774127616),
  ([2,7,12,12,21],7,35308697261550079296576315539769793764358430073641345491968),
  ([2,4,4,13,21],7,26677682375393393246302105071450377697350512889963892181504),
  ([2,11,11,13,26],2,1463170225519599522936168242802741135678817876374666481328273867994562560),
  ([2,2,4,11,28],1,224347172897300128633168783454332821465716594339661607354401346639313261035520),
  ([3,6,8,8,25],6,3720472640066788291664048082015271099270117113746156871897137218064384),
  ([3,3,8,13,26],2,1684026108616897564134080430395600760860568857228645409004863353002131456),
  ([3,4,4,9,25],6,3343033386726679334538709870795889687532706149366396437784003284306432),
  ([3,9,14,14,22],3,31737026374115057941953751323825429291593976756371177464659968),
  ([3,6,13,13,22],3,28924884796661824959755317662210013803443801742409822002741248),
  ([3,3,4,14,28],1,434220334639935732838391193782579654449773435562157449459462849293368300666880),
  ([4,11,13,13,19],11,281356603205846782589227774515878222341704902106939392),
  ([4,9,9,14,19],11,269383981792832025883303188366266385673780122643857408),
  ([6,6,8,13,21],7,79248409409256844643426841537084002508004498169323193372672),
  ([6,11,11,12,25],6,5769428586770236916058741228633958816548563852891937249283764930482688),
  ([7,8,14,14,21],7,90233337446183535980139473046078383871564256499196932136448),
  ([7,7,9,12,25],6,6146867840110345873184079439850619797039101513823315929272152597734400)]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem samples_checked : fourData.all sampleOK = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
private theorem states_checked : fourStates.all (stateOK fourData fourStates) = true := by
  decide +kernel

private theorem four_start : ∃ d ∈ fourStates, d.1 = [] := by
  exact ⟨_,List.mem_cons_self,rfl⟩

end Quartet

/-- Four rows can be left unrestricted provided they are not unanimous
at any position. Every other pair needs at most one common positive
entry. The same statement applies to columns by transposition. -/
theorem four_unrestricted {m n : ℕ} (hm : 0 < m) (hem : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    {J : Type} [Fintype J] (e : (Fin 4 ⊕ (J ⊕ J)) ≃ Fin n)
    (hvar : ∀ x, ∃ i j, A (e (.inl i)) x ≠ A (e (.inl j)) x)
    (hp : ∀ i, (univ.filter (fun x => A (e (.inr (.inl i))) x = true ∧
      A (e (.inr (.inr i))) x = true)).card ≤ 1) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have h : Fintype.card (Fin m) = 2 * (m/2-1) + 2 := by
    rw [Fintype.card_fin]
    obtain ⟨u,hu⟩ := hem
    omega
  exact (flows_iff _).mp (Quartet.via_four h _ _ Quartet.samples_checked Quartet.states_checked
    Quartet.four_start A ((good_iff A).mpr (by simpa using hc))
    ((charge_iff A).mpr (by simpa using hr)) e hvar hp)

/-! ### A combinatorial input for the triangle-tree criterion

Each occurrence of a row pair supplies two walks with the same real
endpoints. The lists below contain only the internal, formal vertices.
On the doubled dual tree their colors alternate, beginning and ending
in color zero on one copy and in color one on the other. A digon can
be recorded using two empty lists. No decisions about actual mixed
labels or involutions on the matrix occur in this input.
-/

namespace Paths

private def alternating (f : R → Bool) (b : Bool) : List R → Prop
  | [] => False
  | [a] => f a = b
  | a::c::l => f a = b ∧ f c = !b ∧ alternating f b l

private def cost [DecidableEq R] (y : R) : R → List R → R → R → ℤ
  | x, [] => arc x y
  | x, a::l => arc x a + cost y a l

section Runs

variable [DecidableEq R] {p q : R → Bool} {x y : R} {l r : List R}

private theorem path (hx : p x = true) (hy : q y = false) (h : alternating p false l)
    (hd : l.Nodup) (hm : ∀ u ∈ l, q u = !p u) (nx : x ∉ l) (ny : y ∉ l) :
    ∃ a b, patch p (insert x l.toFinset) a ∧ patch q (insert y l.toFinset) b ∧
      a + b = cost y x l := by
  induction l using alternating.induct generalizing x with
  | case1 => exact (show False from h).elim
  | case2 u =>
    have pu : p u = false := h
    have qu : q u = true := by rw [hm _ (by simp),pu]; rfl
    exact ⟨_,_,by simpa using patch_arc hx pu,
      by simpa [pair_comm] using patch_arc qu hy,by rw [cost,cost]⟩
  | case3 a b l ih =>
    rw [alternating] at h
    obtain ⟨pa,pb,h⟩ := h
    have qa : q a = true := by rw [hm _ (by simp),pa]; rfl
    have qb : q b = false := by rw [hm _ (by simp),pb]; rfl
    simp only [List.nodup_cons,List.mem_cons,not_or] at hd nx ny
    obtain ⟨⟨ab,al⟩,bl,hl⟩ := hd
    obtain ⟨_,xb,xl⟩ := nx
    obtain ⟨c,d,hc,hd',he⟩ := ih pb h hl (fun u hu => hm u (by simp [hu])) bl ny.2.2
    have he' := patch_extend hx pa (s := insert b l.toFinset)
      (by simp [xb,xl]) (by simp [ab,al]) hc
    have he'' := patch_extend qa qb (s := insert y l.toFinset)
      (by simp [Ne.symm ny.1,al]) (by simp [Ne.symm ny.2.1,bl]) hd'
    rw [show insert a (insert b (insert y l.toFinset)) =
        insert y (insert a (insert b l.toFinset)) by
      ext; simp only [mem_insert]; apply Iff.of_eq; ac_rfl] at he''
    rw [List.toFinset_cons,List.toFinset_cons]
    refine ⟨_,_,he',he'',?_⟩
    rw [cost,cost,← he]
    abel

private theorem paired_paths (hx : p x = true) (hy : p y = false)
    (gx : q x = true) (gy : q y = false)
    (h : alternating p false l) (k : alternating q false r)
    (hd : (x :: y :: (l++r)).Nodup) (hm : ∀ u ∈ l++r, q u = !p u) :
    ∃ a b, patch p (x :: y :: (l++r)).toFinset a ∧
      patch q (x :: y :: (l++r)).toFinset b ∧ a + b = cost y x l + cost y x r := by
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or,List.nodup_append] at hd
  obtain ⟨⟨xy,xl,xr⟩,⟨yl,yr⟩,hl,hr,hdis⟩ := hd
  obtain ⟨a,b,ha,hb,e⟩ := path hx gy h hl
    (fun _ hu => hm _ (List.mem_append_left _ hu)) xl yl
  obtain ⟨c,d,hc,hd,eq⟩ := path gx hy k hr (by
    intro u hu
    rw [hm _ (List.mem_append_right _ hu),Bool.not_not]) xr yr
  have hne : Disjoint l.toFinset r.toFinset :=
    disjoint_left.mpr fun i hi hj => hdis _ (List.mem_toFinset.mp hi) _
      (List.mem_toFinset.mp hj) rfl
  have aa := patch_join ha hd (by simp [Ne.symm xy,xr,yl,hne])
  have bb := patch_join hb hc (by simp [xy,yr,xl,hne])
  have pair (u v) : (insert u l.toFinset) ∪ insert v r.toFinset =
      (u :: v :: (l++r)).toFinset := by simp [insert_comm]
  rw [pair] at aa bb
  rw [List.toFinset_cons,List.toFinset_cons,insert_comm] at bb
  refine ⟨_,_,aa,by simpa only [List.toFinset_cons] using bb,?_⟩
  rw [← e,← eq]; abel

end Runs

private structure Run (R N : Type) where
  x : R
  y : R
  top : List N
  bot : List N

variable {N J : Type}

private def nodes (d : Run R N) := d.top ++ d.bot

private def foot (d : Run R N) : List (R ⊕ N) :=
  .inl d.x :: .inl d.y :: (d.top.map Sum.inr ++ d.bot.map Sum.inr)

private def routeCost [DecidableEq R] [DecidableEq N] (d : Run R N) :=
  cost (Sum.inl d.y) (Sum.inl d.x) (d.top.map Sum.inr) +
  cost (Sum.inl d.y) (Sum.inl d.x) (d.bot.map Sum.inr)

private def woven (p q : J → R → Bool) (K : N → J → ℕ) (B : N → Bool) (j : J) (d : Run R N) :=
  p j d.x = true ∧ p j d.y = false ∧ q j d.x = true ∧ q j d.y = false ∧
    ∃ r, (∀ n ∈ nodes d, K n j = r) ∧ ((d.top = [] ∧ d.bot = []) ∨
      (alternating B false d.top ∧ alternating B true d.bot))

private theorem alt_map {B : N → Bool} {l : List N} {b : Bool}
    {X : Type} {f : N → X} {g : X → Bool}
    (h : alternating B b l) (he : ∀ n ∈ l, g (f n) = (B n ^^ b)) :
    alternating g false (l.map f) := by
  induction l using alternating.induct with
  | case1 => contradiction
  | case2 a =>
    change B a = b at h
    change g (f a) = false
    rw [he a (by simp),h,Bool.xor_self]
  | case3 a c l ih =>
    rw [alternating] at h
    rw [List.map_cons,List.map_cons,alternating]
    refine ⟨by rw [he _ (by simp),h.1,Bool.xor_self],?_,ih h.2.2 (fun i hi => he i (by simp [hi]))⟩
    rw [he _ (by simp), h.2.1]
    cases b <;> rfl

section Symbolic

variable [DecidableEq R] [DecidableEq N] {p q : J → R → Bool} {B : N → Bool} {K : N → J → ℕ}
  {j : J} {d : Run R N}

private def first (p : J → R → Bool) (K : N → J → ℕ) (B : N → Bool)
    (σ : ℕ → Bool) (j : J) :=
  Sum.elim (p j) (fun n => signs K B σ n j)

private def second (q : J → R → Bool) (K : N → J → ℕ) (B : N → Bool)
    (σ : ℕ → Bool) (j : J) :=
  Sum.elim (q j) (fun n => !(signs K B σ n j))

private theorem run_patches (h : woven p q K B j d) (hn : (foot d).Nodup)
    (σ : ℕ → Bool) :
    ∃ a b, patch (first p K B σ j) (foot d).toFinset a ∧
      patch (second q K B σ j) (foot d).toFinset b ∧ a + b = routeCost d := by
  obtain ⟨px,py,qx,qy,r,hk,h⟩ := h
  let P := first p K B σ j
  let Q := second q K B σ j
  have hx : P (.inl d.x) = true := px
  have hy : P (.inl d.y) = false := py
  have ha : Q (.inl d.x) = true := qx
  have hb : Q (.inl d.y) = false := qy
  rcases h with ⟨e,f⟩|⟨u,v⟩
  · have eq : foot d = [.inl d.x,.inl d.y] := by simp [foot,e,f]
    rw [eq,routeCost,e,f]
    exact ⟨_,_,by simpa [cost] using patch_arc hx hy,by simpa [cost] using patch_arc ha hb,rfl⟩
  have hm : ∀ a ∈ (d.top.map (Sum.inr (α := R)) ++ d.bot.map Sum.inr), Q a = !P a := by
    intro a e
    rw [← List.map_append] at e
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
    rfl
  have h1 (n) (h : n ∈ d.top) := hk n (List.mem_append_left d.bot h)
  have h2 (n) (h : n ∈ d.bot) := hk n (List.mem_append_right d.top h)
  cases hs : σ r
  · have hp : alternating P false (d.top.map Sum.inr) := alt_map u (by
      intro n h
      change signs K B σ n j = _
      simp [signs,h1 n h,hs])
    have hq : alternating Q false (d.bot.map Sum.inr) := alt_map v (by
      intro n h
      change (!signs K B σ n j) = _
      simp [signs,h2 n h,hs])
    exact paired_paths hx hy ha hb hp hq hn hm
  · have hq : alternating Q false (d.top.map Sum.inr) := alt_map u (by
      intro n h
      change (!signs K B σ n j) = _
      simp [signs,h1 n h,hs])
    have hp : alternating P false (d.bot.map Sum.inr) := alt_map v (by
      intro n h
      change signs K B σ n j = _
      simp [signs,h2 n h,hs])
    obtain ⟨a,b,e,f,g⟩ := paired_paths ha hb hx hy hq hp hn (fun a h => by rw [hm _ h,Bool.not_not])
    exact ⟨_,_,f,e,(add_comm _ _).trans g⟩


private theorem all_patches {s : List (Run R N)} (h : ∀ d ∈ s, woven p q K B j d)
    (hn : (s.flatMap foot).Nodup) (σ : ℕ → Bool) :
    ∃ a b, patch (first p K B σ j) (s.flatMap foot).toFinset a ∧
      patch (second q K B σ j) (s.flatMap foot).toFinset b ∧ a+b = (s.map routeCost).sum := by
  induction s with
  | nil => exact ⟨_,_,patch_empty _,patch_empty _,zero_add _⟩
  | cons d s ih =>
    rw [List.flatMap_cons,List.nodup_append] at hn
    obtain ⟨a,b,h1,h2,he⟩ := run_patches (h d (by simp)) hn.1 σ
    obtain ⟨u,v,h3,h4,hf⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he)) hn.2.1
    have hd : Disjoint (foot d).toFinset (s.flatMap foot).toFinset :=
      disjoint_left.mpr fun _ hx hy =>
        hn.2.2 _ (List.mem_toFinset.mp hx) _ (List.mem_toFinset.mp hy) rfl
    rw [List.flatMap_cons,List.toFinset_append]
    exact ⟨_,_,patch_join h1 h3 hd,patch_join h2 h4 hd,by
      rw [add_add_add_comm,he,hf,List.map_cons,List.sum_cons]⟩

variable [Fintype R] [Fintype N] [DecidableEq J] [Fintype J]

private theorem from_walks {U : N → Finset J} {W : J → List (Run R N)}
    (hw : ∀ j, ∀ d ∈ W j, woven p q K B j d)
    (hd : ∀ j, ((W j).flatMap foot).Nodup)
    (hf : ∀ j, ((W j).flatMap foot).toFinset = surface p q U j)
    (hz : (∑ j, ((W j).map routeCost).sum) = 0)
    (σ : ℕ → Bool) : symbolic p q U (signs K B σ) := by
  choose v w hv hw' he using fun j => all_patches (hw j) (hd j) σ
  refine ⟨v,w,?_,?_⟩
  · intro j
    rw [← hf]
    exact ⟨hv j,hw' j⟩
  · simp only [he,hz]

end Symbolic

section Limits

variable [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N] [DecidableEq J]
  {p q : J → R → Bool} {U : N → Finset J} {B : N → Bool} {K : N → J → ℕ}
  {W : J → List (Run R N)} {j : J} {D : ℕ}

private theorem load_of_walks
    (hf : ((W j).flatMap foot).toFinset = surface p q U j)
    (hc : ((W j).filter (fun d => !(nodes d).isEmpty)).length ≤ D)
    (s : Finset N) (m : ℕ)
    (hm : ∀ d ∈ W j, ((nodes d).toFinset ∩ s).card ≤ m) :
    (loadAt U s j).card ≤ D*m := by
  classical
  let Rj := (W j).filter (fun d => !(nodes d).isEmpty)
  let F := fun d : Run R N => (nodes d).toFinset ∩ s
  have hs : loadAt U s j ⊆ Rj.toFinset.biUnion F := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have he : Sum.inr n ∈ ((W j).flatMap foot).toFinset := by
      rw [hf]; simp [surface,h2]
    obtain ⟨d,hd,hn⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
    have hh : n ∈ nodes d := by simpa [foot,nodes] using hn
    have ha : d ∈ Rj := List.mem_filter.mpr ⟨hd,by
      cases e : nodes d
      · simp [e] at hh
      · rfl⟩
    exact mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr ha,
      mem_inter.mpr ⟨List.mem_toFinset.mpr hh,h1⟩⟩
  have he : Rj.toFinset.card ≤ D := (List.toFinset_card_le Rj).trans hc
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ _
    (fun d hd => hm d (List.mem_filter.mp (List.mem_toFinset.mp hd : d ∈ Rj)).1)).trans
      (Nat.mul_le_mul_right _ he))


private theorem sign_limit
    (hf : ((W j).flatMap foot).toFinset = surface p q U j)
    (hw : ∀ d ∈ W j, woven p q K B j d)
    (hc : ((W j).filter (fun d => !(nodes d).isEmpty)).length ≤ D)
    (hm : ∀ d ∈ W j, ∀ b, ((nodes d).toFinset.filter (fun n => B n = b)).card ≤ 8)
    (σ : ℕ → Bool) (b : Bool) :
    (needAt U univ (signs K B σ) j b).card ≤ 8*D := by
  let s := univ.filter fun n => signs K B σ n j = b
  have eq : needAt U univ (signs K B σ) j b = loadAt U s j := by
    ext x
    simp [needAt,loadAt,s,and_comm]
  rw [eq,mul_comm]
  apply load_of_walks hf hc
  intro d hd
  obtain ⟨r,hr,_⟩ := (hw d hd).2.2.2.2
  refine le_trans (card_le_card ?_) (hm d hd (σ r ^^ b))
  intro n hn
  obtain ⟨he,hk⟩ := mem_inter.mp hn
  refine mem_filter.mpr ⟨he,?_⟩
  have hh : signs K B σ n j = b := (mem_filter.mp hk).2
  rw [signs,hr n (List.mem_toFinset.mp he)] at hh
  revert hh
  cases B n <;> cases σ r <;> cases b <;> decide

end Limits

section Polygon

variable {t D T : ℕ} [Fintype R] [Fintype N] [DecidableEq R] [DecidableEq N]
  [DecidableEq J] [Fintype J]

/-- Check a doubled polygon traversal before assigning any mixed labels.
For a zigzag each occurrence lies in at most three triangles, giving
six triangle slots and at most eight slots per color. Reversed traversal
of each tree edge and reversed attachments give the final sum. -/
private def scheme (p q : J → R → Bool) (D T : ℕ)
    (U : N → Finset J) (K : N → J → ℕ) (B : N → Bool)
    (e : (Fin t × Bool) ↪ N) (W : J → List (Run R N)) : Prop :=
  0 < D ∧ (∀ j, (plain p q j).card ≤ 2*T) ∧
  (∀ a, ∃ u v w, entry U K B e a u v w ∧
    ∀ col, 18*D+2*T ≤ (basket p q {u,v} col).card) ∧
  (∀ a ∉ forest e univ, (U a).card ≤ 2 ∧
    ∀ col, 18*D+2*T ≤ (basket p q (U a) col).card) ∧
  (∀ j, ∀ d ∈ W j, woven p q K B j d) ∧
  (∀ j, ((W j).flatMap foot).Nodup) ∧
  (∀ j, ((W j).flatMap foot).toFinset = surface p q U j) ∧
  (∀ j, ((W j).filter (fun d => !(nodes d).isEmpty)).length ≤ D) ∧
  (∀ j, ∀ d ∈ W j, ((nodes d).toFinset ∩ forest e univ).card ≤ 6) ∧
  (∀ j, ∀ d ∈ W j, ∀ b, ((nodes d).toFinset.filter (fun n => B n = b)).card ≤ 8) ∧
  (∑ j, ((W j).map routeCost).sum) = 0

private theorem of_scheme {p q : J → R → Bool} {U : N → Finset J}
    {K : N → J → ℕ} {B : N → Bool} {e : (Fin t × Bool) ↪ N} {W : J → List (Run R N)}
    (h : scheme p q D T U K B e W) : diagram p q D T U K B e := by
  obtain ⟨hd,h0,ht,hc,hw,hn,hf,hs,h6,h8,hz⟩ := h
  refine ⟨hd,h0,fun j => ?_,ht,fun σ j => ?_,hc,from_walks hw hn hf hz⟩
  · rw [mul_comm]
    exact load_of_walks (hf j) (hs j) _ _ (h6 j)
  · exact sign_limit (hf j) (hw j) (hs j) (h8 j) σ

private theorem polygon_supply [Nonempty R] {p q : J → R → Bool} {U : N → Finset J}
    {K : N → J → ℕ} {B : N → Bool} {e : (Fin t × Bool) ↪ N} {W : J → List (Run R N)}
    (hp : ∀ j, valid (p j)) (h : scheme p q D T U K B e W) :
    0 ∈ flows (∑ j, (p j ::ₘ q j ::ₘ 0)) :=
  zigzag hp (of_scheme h)

end Polygon
end Paths

/-! ### An explicit width bound

We use a pivot cut and reserve switches through two anchors. Rounding
leaves a small imbalance. To move it entirely across the cut, pair arcs
lying in one half with arcs lying in the other half. Each such pair can
be changed independently to two crossing arcs. Only a minimal collection
needs to be changed. The lemma below bounds its congestion.
-/

namespace Width

private abbrev Flow (R : Type) := R → R → ℤ
private abbrev Domino (R : Type) := (R × R) × (R × R)

private def addUp {X G : Type} [AddCommMonoid G] (f : X → G) (s : Multiset X) := (s.map f).sum

@[simp] private theorem addUp_cons {X G : Type} [AddCommMonoid G]
    (f : X → G) (x : X) (s : Multiset X) :
    addUp f (x ::ₘ s) = f x + addUp f s := by simp [addUp]

@[simp] private theorem addUp_zero {X G : Type} [AddCommMonoid G] (f : X → G) :
    addUp f 0 = 0 := by simp [addUp]

@[simp] private theorem addUp_add {X G : Type} [AddCommMonoid G]
    (f : X → G) (s t : Multiset X) : addUp f (s+t) = addUp f s + addUp f t := by
  simp [addUp]

private theorem addUp_at {X : Type} (f : X → Flow R) (s : Multiset X) (x y) :
    addUp f s x y = addUp (fun d => f d x y) s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem addUp_split {X G : Type} [AddCommMonoid G]
    (f g : X → G) (s : Multiset X) :
    addUp (fun a => f a + g a) s = addUp f s + addUp g s := Multiset.sum_map_add

private theorem distribute {X : Type} [DecidableEq X] (s t u : Multiset X)
    (h : s ≤ t + u) : ∃ a ≤ t, ∃ b ≤ u, s = a + b := by
  refine ⟨s ∩ t,inf_le_right,s-t,?_,?_⟩
  · apply Multiset.le_iff_count.mpr
    intro x
    have hl := Multiset.le_iff_count.mp h x
    rw [Multiset.count_sub]
    rw [Multiset.count_add] at hl
    omega
  · apply Multiset.ext.mpr
    intro x
    rw [Multiset.count_add, Multiset.count_inter,Multiset.count_sub]
    omega

private def skew (v : Flow R) := ∀ x y, v y x = -v x y

private def mass [Fintype R] (v : Flow R) := ∑ e : R × R, (v e.1 e.2).toNat

section Moving

variable [DecidableEq R] {s t : Multiset (Domino R)}

private def unit (e : R × R) := arc e.1 e.2
private def source (d : Domino R) := unit d.1 + unit d.2
private def reroute (d : Domino R) := arc d.1.1 d.2.2 + arc d.2.1 d.1.2
private def move (d : Domino R) := reroute d - source d

private def occurs (e : R × R) (d : Domino R) : ℕ :=
  if e = d.1 ∨ e = d.2 then 1 else 0

private def proper (d : Domino R) := d.1.1 ≠ d.1.2 ∧ d.2.1 ≠ d.2.2

private def leanSet (s : Multiset (Domino R)) :=
  ∀ u v : Multiset (Domino R), u < v → v ≤ s → addUp source u ≠ addUp source v

private theorem skew_unit (e : R × R) : skew (unit e) := by
  intro x y
  simp [unit,arc,and_comm]

private theorem skew_source (s : Multiset (Domino R)) : skew (addUp source s) := by
  intro x y
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    simp only [addUp_cons,source,Pi.add_apply,ih,skew_unit d.1 x y,skew_unit d.2 x y]
    abel

private theorem minimal (s : Multiset (Domino R)) :
    ∃ t ≤ s, addUp source t = addUp source s ∧ leanSet t := by
  classical
  let D := s.powerset.toFinset.filter (fun u => addUp source u = addUp source s)
  have hs : s ∈ D := by simp [D]
  obtain ⟨t,ht,hm⟩ := exists_min_image D Multiset.card ⟨s,hs⟩
  simp only [D,mem_filter,Multiset.mem_toFinset,Multiset.mem_powerset] at ht
  refine ⟨t,ht.1,ht.2,?_⟩
  intro u v huv hv he
  obtain ⟨z,hz⟩ := Multiset.le_iff_exists_add.mp hv
  have hl : u+z < t := by rw [hz]; exact add_lt_add_left huv _
  apply (Multiset.card_lt_card hl).not_ge
  apply hm
  refine mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_powerset.mpr
    (hl.le.trans ht.1)),?_⟩
  rw [addUp_add,he,← addUp_add,← hz,ht.2]

private theorem select_end {e : R × R} (h : 0 < addUp source s e.1 e.2) :
    ∃ d ∈ s, e = d.1 ∨ e = d.2 := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons d s ih =>
    by_cases he : e = d.1 ∨ e = d.2
    · exact ⟨d,Multiset.mem_cons_self _ _,he⟩
    have le (a : R × R) (ne : e ≠ a) : unit a e.1 e.2 ≤ 0 := by
      have hn : ¬(e.1 = a.1 ∧ e.2 = a.2) := fun k => ne (Prod.ext k.1 k.2)
      unfold unit arc
      rw [if_neg hn]
      split <;> decide
    rw [addUp_cons,source] at h
    simp only [Pi.add_apply] at h
    obtain ⟨b,hb,he⟩ := ih (by
      have := le d.1 (not_or.mp he).1
      have := le d.2 (not_or.mp he).2
      omega)
    exact ⟨b,Multiset.mem_cons_of_mem hb,he⟩

variable [Fintype R]

private theorem mass_step {v b : Flow R} {e : R × R} (he : e.1 ≠ e.2)
    (hv : skew v) (hp : 0 < v e.1 e.2) (eq : v = b + unit e) :
    mass v = mass b + 1 := by
  have h (z : R × R) :
      (v z.1 z.2).toNat = (b z.1 z.2).toNat + (if z = e then 1 else 0) := by
    have h1 := congrFun (congrFun eq z.1) z.2
    by_cases h2 : z = e
    · subst z
      simp [unit,arc,he] at h1
      rw [if_pos rfl]; omega
    rw [if_neg h2,add_zero]
    by_cases h3 : z = e.swap
    · subst z
      simp [unit,arc,he,Ne.symm he] at h1
      have h4 := hv e.1 e.2
      simp only [Prod.fst_swap,Prod.snd_swap]
      omega
    have h4 : ¬(z.1 = e.1 ∧ z.2 = e.2) := fun h => h2 (Prod.ext h.1 h.2)
    have h5 : ¬(z.1 = e.2 ∧ z.2 = e.1) := fun h => h3 (Prod.ext h.1 h.2)
    simp [unit,arc,h4,h5] at h1
    rw [h1]
  rw [mass,mass,sum_congr rfl (fun z _ => h z),sum_add_distrib]
  simp


private theorem tickets {A B C D : Prop} [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    {n : ℕ} (h1 : A → C) (h2 : B → D) (h3 : n = 1 → (¬A ∧ C) ∨ (¬B ∧ D))
    (h4 : n = 0 ∨ n = 1) :
    (if A then 1 else 0) + (if B then 1 else 0) + n ≤ (if C then 1 else 0) + (if D then 1 else 0) := by
  have step (X Y : Prop) [Decidable X] [Decidable Y] (h : X → Y) :
      (if X then 1 else 0) ≤ (if Y then 1 else 0) := by
    by_cases hx : X
    · simp [hx,h hx]
    · simp [hx]
  have hA := step _ _ h1
  have hB := step _ _ h2
  rcases h4 with e|e
  · omega
  rcases h3 e with ⟨a,c⟩|⟨b,d⟩
  · rw [if_neg a,if_pos c]; omega
  · rw [if_neg b,if_pos d]; omega

/-- Count the visits to a specified directed arc, charging them to
the endpoints of alternating paths. Along a path only two states
can use that arc. The remaining submultisets strictly decrease, so
a state with given net flow cannot recur. -/
private theorem congestion (hmin : leanSet s) (good : ∀ d ∈ s, proper d) (e : R × R) :
    addUp (occurs e) s ≤ mass (addUp source s) := by
  classical
  let seen := fun (t : Multiset (Domino R)) (B : Flow R) =>
    (if ∃ u ≤ t, addUp source u = B + unit e then 1 else 0 : ℕ) +
    (if ∃ u < t, addUp source u = B - unit e then 1 else 0 : ℕ)
  let P := fun (t : Multiset (Domino R)) =>
    ∀ (B : Flow R) (v : R × R), addUp source t = B + unit v →
      0 < addUp source t v.1 v.2 →
      addUp (occurs e) t + 1 ≤ mass B + seen t B
  have easy (t) (hlocal : leanSet t) (ht : P t) :
      addUp (occurs e) t ≤ mass (addUp source t) := by
    by_cases he : addUp source t = 0
    · by_cases hz : t = 0
      · simp [hz]
      have hn := addUp_zero (G := Flow R) (source (R := R))
      exact (hlocal 0 t (lt_of_le_of_ne (Multiset.zero_le _) (Ne.symm hz)) le_rfl (hn.trans he.symm)).elim
    have sk := skew_source t
    obtain ⟨u,v,hv⟩ : ∃ u v, 0 < addUp source t u v := by
      by_contra! hn
      apply he
      funext u v
      have h := sk u v
      have h1 := hn u v
      have h2 := hn v u
      change _ = (0:ℤ)
      omega
    have ne : u ≠ v := by rintro rfl; have := sk u u; omega
    let B := addUp source t - unit (u,v)
    have eq : addUp source t = B + unit (u,v) := (sub_add_cancel _ _).symm
    have h1 := ht B (u,v) eq hv
    have h2 : seen t B ≤ 2 := by unfold seen; split <;> split <;> decide
    rw [mass_step ne sk hv eq]
    omega
  suffices P s from easy s hmin this
  unfold P
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    intro B v he hp
    obtain ⟨d,hd,hv⟩ := select_end hp
    obtain ⟨f,hf,hs⟩ : ∃ f : R × R, f.1 ≠ f.2 ∧ source d = unit v + unit f ∧
        (occurs e d = 1 → e = v ∨ e = f) := by
      have gd := good d hd
      rcases hv with rfl|rfl
      · exact ⟨_,gd.2,rfl,fun h => by unfold occurs at h; split at h <;> first | assumption | contradiction⟩
      · exact ⟨_,gd.1,add_comm _ _,fun h => by rw [or_comm]; unfold occurs at h; split at h <;> first | assumption | contradiction⟩
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hd
    have hlt := Multiset.lt_cons_self t d
    have ht : leanSet t := fun _ _ h h' => hmin _ _ h (h'.trans hlt.le)
    have h1 : P t := ih t hlt ht (fun _ hi => good _ (Multiset.mem_of_le hlt.le hi))
    have heq : B = addUp source t + unit f := by
      rw [addUp_cons,hs.1] at he
      apply add_right_cancel (b := unit v)
      rw [← he]
      abel
    have hsk : skew B := by
      rw [heq]
      intro x y
      simp only [Pi.add_apply,skew_source t x y,skew_unit f x y]; abel
    have hb : addUp source t = B - unit f := by rw [heq,add_sub_cancel_right]
    have pay : seen t B + occurs e d ≤ seen (d ::ₘ t) B := by
      let A := fun r : Multiset (Domino R) => ∃ u ≤ r, addUp source u = B + unit e
      let C := fun r : Multiset (Domino R) => ∃ u < r, addUp source u = B - unit e
      have hA : A t → A (d ::ₘ t) :=
        fun ⟨u,h,g⟩ => ⟨u,h.trans hlt.le,g⟩
      have hC : C t → C (d ::ₘ t) :=
        fun ⟨u,h,g⟩ => ⟨u,h.trans hlt,g⟩
      have hvisit : occurs e d = 1 →
          (¬ A t ∧ A (d ::ₘ t)) ∨ (¬ C t ∧ C (d ::ₘ t)) := by
        intro h
        rcases hs.2 h with hv|he'
        · subst v
          exact Or.inl ⟨fun ⟨u,hu,he'⟩ => hmin _ _ (lt_of_le_of_lt hu hlt)
            le_rfl (he'.trans he.symm), ⟨_,le_rfl,he⟩⟩
        · subst f
          exact Or.inr ⟨fun ⟨u,hu,h'⟩ => ht _ _ hu le_rfl
            (h'.trans hb.symm),⟨t,hlt,hb⟩⟩
      have hle : occurs e d = 0 ∨ occurs e d = 1 := by unfold occurs; split <;> simp
      change ((if A t then 1 else 0) + (if C t then 1 else 0)) + occurs e d ≤
        (if A (d ::ₘ t) then 1 else 0) + (if C (d ::ₘ t) then 1 else 0)
      exact tickets hA hC hvisit hle
    rw [addUp_cons]
    by_cases hf' : 0 < B f.1 f.2
    · have hm := mass_step hf hsk hf' heq
      have heasy := easy t ht h1
      omega
    · have e' : addUp source t = B + unit f.swap := by
        rw [hb,sub_eq_add_neg]; simp only [unit,Prod.fst_swap,Prod.snd_swap,back f.1 f.2]
      have hpos : 0 < addUp source t f.swap.1 f.swap.2 := by
        rw [e',Pi.add_apply,Pi.add_apply]
        simp [unit,arc,Ne.symm hf]
        have := hsk f.1 f.2
        omega
      have hh := h1 B f.swap e' hpos
      omega


end Moving

private def internal (P : R → Bool) (v : Flow R) : Flow R :=
  fun x y => if P x = P y then v x y else 0

private def suited (P : R → Bool) (d : Domino R) : Prop :=
  proper d ∧ P d.1.1 = true ∧ P d.1.2 = true ∧ P d.2.1 = false ∧ P d.2.2 = false

@[simp] private theorem internal_zero (P : R → Bool) : internal P 0 = 0 := by
  funext x y; simp [internal]

@[simp] private theorem internal_add (P : R → Bool) (u v : Flow R) :
    internal P (u+v) = internal P u + internal P v := by
  funext x y; unfold internal; split <;> simp_all only [Pi.add_apply,↓reduceIte,add_zero]

private theorem mass_internal [Fintype R] (P : R → Bool) (v : Flow R) :
    mass (internal P v) ≤ mass v :=
  sum_le_sum fun _ _ => by unfold internal; split <;> simp

section Correction

variable [DecidableEq R] {P : R → Bool} {s : Multiset (Domino R)}

private theorem arc_support (P : R → Bool) (x y : R) :
    internal P (arc x y) = if P x = P y then arc x y else 0 := by
  funext u v
  rw [internal]
  by_cases e : u = x ∧ v = y
  · obtain ⟨rfl,rfl⟩ := e
    split <;> rfl
  by_cases e' : u = y ∧ v = x
  · obtain ⟨rfl,rfl⟩ := e'
    by_cases h : P u = P v <;> simp [h,eq_comm (a := P v)]
  simp [ite_apply,arc,e,e']

private theorem no_inside (h : ∀ d ∈ s, suited P d) :
    internal P (addUp reroute s) = 0 ∧ internal P (addUp source s) = addUp source s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    obtain ⟨_,a,b,c,e⟩ := h d (Multiset.mem_cons_self _ _)
    obtain ⟨u,v⟩ := ih (fun _ hi => h _ (Multiset.mem_cons_of_mem hi))
    simp only [addUp_cons,internal_add,u,v,reroute,source,unit,arc_support,a,b,c,e]
    simp

private theorem skew_new (s : Multiset (Domino R)) : skew (addUp reroute s) := by
  intro x y
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have h1 := skew_unit (d.1.1,d.2.2) x y
    have h2 := skew_unit (d.2.1,d.1.2) x y
    simp only [unit] at h1 h2
    simp only [addUp_cons,reroute,Pi.add_apply,h1,h2,ih]
    abel

private theorem delta_sum (s : Multiset (Domino R)) :
    addUp move s = addUp reroute s - addUp source s :=
  Multiset.sum_map_sub

variable [Fintype R]

private theorem outgoing (x y : R) (d : Domino R) (h : suited P d) :
    (reroute d x y).toNat ≤
      ∑ z ∈ univ.filter (fun u => P u = P x), occurs (x,z) d := by
  let T := univ.filter (fun u => P u = P x)
  have forced (z) (hz : P z = P x) (he : (x,z) = d.1 ∨ (x,z) = d.2) :
      1 ≤ ∑ a ∈ T, occurs (x,a) d := by
    have ht : z ∈ T := mem_filter.mpr ⟨mem_univ _,hz⟩
    exact le_trans (show 1 ≤ occurs (x,z) d from (if_pos he).ge)
      (single_le_sum (f := fun a => occurs (x,a) d) (fun _ _ => Nat.zero_le _) ht)
  obtain ⟨_,a,b,c,e⟩ := h
  unfold reroute
  simp only [Pi.add_apply,arc]
  by_cases h1 : x = d.1.1 ∧ y = d.2.2
  · have he := forced d.1.2 (by rw [h1.1,b,a]) (Or.inl (by rw [h1.1]))
    have hn : ¬(x = d.2.1 ∧ y = d.1.2) := by
      intro hh
      have ht := congrArg P (h1.1.symm.trans hh.1)
      rw [a,c] at ht
      contradiction
    rw [if_pos h1,if_neg hn]
    exact le_trans (show _ ≤ 1 from by split <;> split <;> decide) he
  by_cases h2 : x = d.2.1 ∧ y = d.1.2
  · have he := forced d.2.2 (by rw [h2.1,e,c]) (Or.inr (by rw [h2.1]))
    rw [if_neg h1,if_pos h2]
    exact le_trans (show _ ≤ 1 from by split <;> split <;> decide) he
  rw [if_neg h1,if_neg h2]
  apply le_trans _ (Nat.zero_le _)
  split <;> split <;> decide

private theorem new_bound {h : ℕ} (hc : ∀ b, (univ.filter (fun x => P x = b)).card = h)
    (hd : ∀ d ∈ s, suited P d) (hl : leanSet s) (x y : R) :
    |addUp reroute s x y| ≤ ((h * mass (addUp source s) : ℕ) : ℤ) := by
  have upper (a b : R) : addUp reroute s a b ≤ ((h * mass (addUp source s) : ℕ) : ℤ) := by
    let T := univ.filter fun z => P z = P a
    have h1 : addUp (fun d => (reroute d a b).toNat) s ≤
        addUp (fun d => ∑ z ∈ T, occurs (a,z) d) s :=
      Multiset.sum_map_le_sum_map _ _ (fun d h => outgoing a b d (hd _ h))
    have h2 : addUp (fun d => ∑ z ∈ T, occurs (a,z) d) s =
        ∑ z ∈ T, addUp (occurs (a,z)) s := Multiset.sum_map_sum
    have h3 := sum_le_sum (s := T) (fun z _ => congestion hl (fun d h => (hd d h).1) (a,z))
    rw [sum_const,nsmul_eq_mul,show T.card = h from hc _] at h3
    have h4 := Nat.cast_le (α := ℤ) |>.mpr (h1.trans (h2.le.trans h3))
    rw [addUp_at]
    apply le_trans _ h4
    unfold addUp
    rw [Nat.cast_multiset_sum,Multiset.map_map]
    exact Multiset.sum_map_le_sum_map _ _ (fun _ _ => Int.self_le_toNat _)
  rw [abs_le]
  have hh := upper y x
  rw [skew_new s x y] at hh
  exact ⟨by omega,upper x y⟩

end Correction


end Width


/-! ### Reserving two-anchor switches -/

namespace Width

private theorem allocate {X T : Type} [DecidableEq X] [DecidableEq T]
    (avail : X → T → Prop) [DecidableRel' : ∀ x t, Decidable (avail x t)]
    (r : ℕ) (tags : Finset T) (pool : Finset X) (hc : tags.card*r < pool.card) :
    ∃ pivot ∈ pool, ∃ f : X → Option T,
      (∀ x t, f x = some t → x ∈ pool ∧ t ∈ tags ∧ avail x t) ∧
      ∀ t ∈ tags, avail pivot t → r ≤ (pool.filter (fun x => f x = some t)).card := by
  induction tags using Finset.strongInductionOn generalizing pool with
  | _ tags ih =>
    by_cases ex : ∃ t ∈ tags, r ≤ (pool.filter (fun x => avail x t)).card
    · obtain ⟨t,ht,hl⟩ := ex
      obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq hl
      have hsub := hA.trans (filter_subset _ _)
      have hcard : (tags.erase t).card * r < (pool \ A).card := by
        rw [card_erase_of_mem ht,Nat.sub_mul,one_mul,card_sdiff_of_subset hsub,hsize]
        have hh : r ≤ tags.card*r := Nat.le_mul_of_pos_left _ (card_pos.mpr ⟨t,ht⟩)
        omega
      obtain ⟨v,hv,g,hg,good⟩ := ih _ (erase_ssubset ht) _ hcard
      let f := fun x => if x ∈ A then some t else g x
      refine ⟨v,(mem_sdiff.mp hv).1,f,?_,?_⟩
      · intro x u he
        by_cases h : x ∈ A
        · have et : t = u := Option.some.inj ((if_pos h).symm.trans he)
          subst u
          exact ⟨hsub h,ht,(mem_filter.mp (hA h)).2⟩
        obtain ⟨e,i,o⟩ := hg x u (by simpa [f,h] using he)
        exact ⟨(mem_sdiff.mp e).1,mem_of_mem_erase i,o⟩
      intro u hu e
      by_cases eq : u = t
      · subst u
        rw [← hsize]
        exact card_le_card fun x hx => mem_filter.mpr ⟨hsub hx,if_pos hx⟩
      refine (good _ (mem_erase.mpr ⟨eq,hu⟩) e).trans (card_le_card ?_)
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨m,hn⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨m,by simp [f,hn,he]⟩
    · push Not at ex
      have hu := card_biUnion_le_card_mul tags (fun t => pool.filter fun x => avail x t) r
        (fun t ht => (ex t ht).le)
      obtain ⟨v,hv,hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hu hc)
      exact ⟨v,hv,fun _ => none, by simp, fun t ht he =>
        (hn (mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hv,he⟩⟩)).elim⟩

private abbrev Tag (R : Type) := R × R × Bool

private abbrev needed (P : R → Bool) (a b : R) (t : Tag R) :=
  P t.1 = true ∧ P t.2.1 = false ∧ t.1 ≠ a ∧ t.2.1 ≠ b

private abbrev supports (q : R → Bool) (a b : R) (t : Tag R) :=
  q a ≠ q b ∧ q t.1 = q a ∧ q t.2.1 = q b

section Reserve

variable [Fintype R] {k : ℕ}

private theorem half_card {a : R → Bool} (h : valid a) (hc : Fintype.card R = 2*k)
    (b : Bool) : (univ.filter fun x => a x = b).card = k := by
  have ht := (valid_iff _).mp h
  have he := card_filter_add_card_filter_not (s := univ) (fun x => a x = true)
  simp only [Bool.not_eq_true,card_univ] at he
  cases b <;> omega

private theorem tag_card [DecidableEq R] (P : R → Bool) (a b : R)
    (h : ∀ c, (univ.filter fun x => P x = c).card = k) :
    Fintype.card {t // needed P a b t} ≤ 2*k*k := by
  classical
  let f : {t // needed P a b t} → {x // P x = true} × {y // P y = false} × Bool :=
    fun t => (⟨t.val.1,t.property.1⟩,⟨t.val.2.1,t.property.2.1⟩,t.val.2.2)
  have hi : Function.Injective f := by
    rintro ⟨⟨x,y,s⟩,ht⟩ ⟨⟨u,v,t⟩,hu⟩ he
    simp [f] at he
    exact Subtype.ext (Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
  have hl := Fintype.card_le_of_injective f hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_subtype
    (fun x => P x = true),Fintype.card_subtype (fun x => P x = false),h,h] at hl
  exact hl.trans (by apply le_of_eq; ring)

variable [Fintype I] [Nonempty I]

private theorem anchor (A : I → R → Bool) (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (a : R) :
    ∃ b, Fintype.card I < 2 * (univ.filter (fun i => A i a ≠ A i b)).card := by
  by_contra! hh
  have eq (i) : (∑ b, if A i a ≠ A i b then (1:ℕ) else 0) = k := by
    rw [sum_boole,Nat.cast_id]
    have t : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
    simpa only [Bool.eq_not_iff,ne_comm (a := A i a)] using half_card t hc (!(A i a))
  have hlt := sum_lt_sum (s := univ) (fun b _ => hh b)
    ⟨a,mem_univ _,by simp [Fintype.card_pos]⟩
  rw [← mul_sum,sum_const,smul_eq_mul,card_univ,hc] at hlt
  have hsum : (∑ b, (univ.filter (fun i => A i a ≠ A i b)).card) = Fintype.card I*k := by
    have h := sum_congr (s₁ := univ) rfl fun i _ => eq i
    rw [sum_comm,sum_const,smul_eq_mul,card_univ] at h
    simpa only [sum_boole,Nat.cast_id] using h
  rw [hsum] at hlt
  nlinarith


end Reserve

end Width


/-! ### Sparse convex combinations

We retain the total mass for each column and the totals of all requested
statistics. A linear dependence can be removed until no more than one
extra support point per statistic remains. No approximation is used
until the last step. -/

namespace Width

section Linear

variable {X Y : Type} [Fintype X] [Fintype Y]

omit [Fintype X] in
private theorem direction (v : X → Y → ℚ) (s : Finset X) (h : Fintype.card Y < s.card) :
    ∃ d : X → ℚ, (∑ x ∈ s, d x • v x) = 0 ∧ ∃ x ∈ s, 0 < d x := by
  classical
  have ne : ¬ LinearIndependent ℚ (fun i : s => v i.val) := by
    intro hi
    have bound := hi.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi] at bound
    omega
  obtain ⟨f,hf,i,hi⟩ := Fintype.not_linearIndependent_iff.mp ne
  let d : X → ℚ := fun x => if hx : x ∈ s then f ⟨x,hx⟩ else 0
  have t : (∑ x ∈ s, d x • v x) = 0 := by
    rw [sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)]
    have hd (x : s) : d x.val = f x := by simp [d]
    simpa only [hd] using hf
  have hdi : d i.val ≠ 0 := by simpa [d] using hi
  rcases lt_or_gt_of_ne hdi with hn|hp
  · exact ⟨fun x => -d x,by simp [neg_smul,t],i.val,i.property,neg_pos.mpr hn⟩
  · exact ⟨d,t,i.val,i.property,hp⟩

omit [Fintype X] [Fintype Y] in
private theorem remove_direction (v : X → Y → ℚ) (s : Finset X) (f d : X → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hd : (∑ x ∈ s, d x • v x) = 0)
    (hp : ∃ x ∈ s, 0 < d x) :
    ∃ (g : X → ℚ) (x : X), x ∈ s ∧ g x = 0 ∧ (∀ y ∈ s, 0 ≤ g y) ∧
      ∑ y ∈ s, g y • v y = ∑ y ∈ s, f y • v y := by
  obtain ⟨i,hi,ht⟩ := exists_min_image (s.filter (fun x => 0 < d x))
    (fun x => f x / d x) (filter_nonempty_iff.mpr hp)
  obtain ⟨his,hdi⟩ := mem_filter.mp hi
  let r := f i / d i
  have hr : 0 ≤ r := div_nonneg (hf _ his) hdi.le
  refine ⟨fun x => f x - r*d x,i,his,sub_eq_zero.mpr (div_mul_cancel₀ _ hdi.ne').symm,?_,?_⟩
  · intro x hx
    apply sub_nonneg.mpr
    by_cases h : 0 < d x
    · exact (le_div_iff₀ h).mp (ht x (mem_filter.mpr ⟨hx,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt h)).trans (hf _ hx)
  · simp only [sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hd,smul_zero,sub_zero]

omit [Fintype X] in
private theorem sparse_at (v : X → Y → ℚ) (s : Finset X) (f : X → ℚ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∃ (g : X → ℚ) (t : Finset X), t.card ≤ Fintype.card Y ∧
      (∀ x ∈ t, 0 ≤ g x) ∧ ∑ x ∈ t, g x • v x = ∑ x ∈ s, f x • v x := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : s.card ≤ Fintype.card Y
    · exact ⟨f,s,h,hf,rfl⟩
    obtain ⟨d,hd,hp⟩ := direction v s (lt_of_not_ge h)
    obtain ⟨g,x,hx,he,hg,h1⟩ := remove_direction v s f d hf hd hp
    obtain ⟨a,t,hc,ht,eq⟩ := ih _ (erase_ssubset hx) g (fun y hy => hg y (mem_of_mem_erase hy))
    exact ⟨a,t,hc,ht,eq.trans (by rw [← h1,← add_sum_erase _ _ hx,he,zero_smul,zero_add])⟩

private theorem sparsify (v : X → Y → ℚ) (f : X → ℚ) (hf : ∀ x, 0 ≤ f x) :
    ∃ g : X → ℚ, (∀ x, 0 ≤ g x) ∧ (univ.filter (fun x => 0 < g x)).card ≤ Fintype.card Y ∧
      ∀ y, ∑ x, g x * v x y = ∑ x, f x * v x y := by
  classical
  obtain ⟨g,t,hc,ht,he⟩ := sparse_at v univ f (fun x _ => hf x)
  refine ⟨fun x => if x ∈ t then g x else 0,?_,?_,?_⟩
  · intro x; dsimp only; split; exact ht x (by assumption); exact le_rfl
  · apply le_trans _ hc
    apply card_le_card
    intro x hx
    have h := (mem_filter.mp hx).2
    by_contra hn
    simp [hn] at h
  · intro y
    have h := congrFun he y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    simpa only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] using h

end Linear

section ProductRounding

variable {T Y : Type} [Fintype I] [Fintype T] [Fintype Y] [Nonempty T]

private theorem compress (v : I → T → Y → ℚ) :
    ∃ w : I → T → ℚ, (∀ i t, 0 ≤ w i t) ∧ (∀ i, ∑ t, w i t = 1) ∧
      (∑ i, (univ.filter (fun t => 0 < w i t)).card) ≤ Fintype.card I + Fintype.card Y ∧
      ∀ y, ∑ i, ∑ t, w i t * v i t y =
        (∑ i, ∑ t, v i t y) / Fintype.card T := by
  classical
  let V := fun p : I × T => Sum.elim (fun i => if p.1 = i then (1:ℚ) else 0) (v p.1 p.2)
  obtain ⟨g,hg,hc,he⟩ := sparsify V (fun _ => 1 / (Fintype.card T:ℚ)) (by intros; positivity)
  refine ⟨fun i t => g (i,t),fun _ _ => hg _,?_,?_,?_⟩
  · intro i
    have h := he (Sum.inl i)
    have ht : (Fintype.card T : ℚ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm] at h
    simpa [V,mul_ite,ht] using h
  · have hsum : (univ.filter (fun p => 0 < g p)).card =
        ∑ p, if 0 < g p then (1:ℕ) else 0 := by rw [sum_boole,Nat.cast_id]
    rw [hsum,Fintype.sum_prod_type,Fintype.card_sum] at hc
    simpa only [sum_boole,Nat.cast_id] using hc
  · intro y
    have h := he (Sum.inr y)
    simp only [Fintype.sum_prod_type,V,Sum.elim_inr,← mul_sum] at h
    rwa [one_div,mul_comm,← div_eq_mul_inv] at h

omit [Fintype Y] [Nonempty T] in
private theorem round_one (w u : T → ℚ) (a : T) (hw : ∀ t, 0 ≤ w t)
    (he : ∑ t, w t = 1) (ha : 0 < w a) (l r : ℚ) (h : ∀ t, l ≤ u t ∧ u t ≤ r) :
    u a ≤ (∑ t, w t * u t) + (((univ.filter (fun t => 0 < w t)).card:ℚ) - 1) * (r-l) := by
  let s := univ.filter fun t => 0 < w t
  have hm : a ∈ s := mem_filter.mpr ⟨mem_univ _,ha⟩
  by_cases hh : s.card ≤ 1
  · have eq : s = {a} := eq_singleton_iff_unique_mem.mpr
      ⟨hm,fun b hb => card_le_one.mp hh _ hb _ hm⟩
    have hz (b : T) (hba : b ≠ a) : w b = 0 := by
      have he' : b ∉ s := by rw [eq]; simp [hba]
      exact le_antisymm (le_of_not_gt fun t => he' (mem_filter.mpr ⟨mem_univ _,t⟩)) (hw b)
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => hz b hb)] at he
    rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => by rw [hz b hb,zero_mul])]
    rw [show (univ.filter (fun t => 0 < w t)).card = 1 by change s.card = 1; rw [eq,card_singleton]]
    simp [he]
  · have hc : 2 ≤ ((univ.filter (fun t => 0 < w t)).card : ℚ) :=
      by exact_mod_cast (show 2 ≤ s.card by omega)
    have hu : ∑ t, w t * l ≤ ∑ t, w t * u t :=
      sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t).1 (hw t)
    rw [← sum_mul,he,one_mul] at hu
    have ht := h a
    nlinarith only [hc,hu,ht.1,ht.2]

end ProductRounding

end Width

namespace Width

/-! ### Quadratic rounding

Among representatives of the positive supports of a sparse mixture,
minimize the squared norm of the aggregate directed counts. Comparing
with a one-column change, then averaging, saves a square root of the
height in the width threshold.
-/

section MinSquares

variable {X T : Type} [Fintype X] [Fintype I] [Fintype T]

private def energy (v : X → ℚ) := ∑ x, (v x)^2

private def pairing (v w : X → ℚ) := ∑ x, v x * w x

omit [Fintype I] [Fintype T] in
private theorem improve {u v w : X → ℚ} {m : ℚ}
    (h : energy u ≤ energy (u + w - v)) (hl : energy (v-w) ≤ 2*m) :
    pairing u v - pairing u w ≤ m := by
  have eq : energy (u + w - v) = energy u + energy (v-w) -
      2*(pairing u v - pairing u w) := by
    simp only [energy,pairing,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x _
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  linarith

omit [Fintype X] [Fintype I] in
private theorem average_shift (u v : T → ℚ) (a : T) (hu : ∀ t, 0 ≤ u t)
    (hs : ∑ t, u t = 1) (ha : 0 < u a) (m : ℕ)
    (he : ∀ t, 0 < u t → v a - v t ≤ m) :
    v a - ∑ t, u t * v t ≤ (((univ.filter fun t => 0 < u t).card:ℚ)-1) * m := by
  let s := univ.filter fun t => 0 < u t
  have hm : a ∈ s := mem_filter.mpr ⟨mem_univ _,ha⟩
  by_cases h : s.card ≤ 1
  · have hz (t : T) (hne : t ≠ a) : u t = 0 :=
      le_antisymm (le_of_not_gt fun ht =>
        hne (card_le_one.mp h _ (mem_filter.mpr ⟨mem_univ _,ht⟩) _ hm)) (hu t)
    have hc : s.card = 1 := le_antisymm h (card_pos.mpr ⟨_,hm⟩)
    rw [sum_eq_single_of_mem a (mem_univ _) (fun t _ ht => hz t ht)] at hs
    rw [sum_eq_single_of_mem a (mem_univ _) (fun t _ ht => by rw [hz t ht,zero_mul])]
    change _ ≤ ((s.card:ℚ)-1)*m
    simp [hs,hc]
  have le : (∑ t, u t * (v a - v t)) ≤ ∑ t, u t * m := by
    apply sum_le_sum
    intro t _
    rcases (hu t).eq_or_lt with hz|ht
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (he t ht) ht.le
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul] at le
  exact le.trans (le_mul_of_one_le_left (by positivity)
    (by have : (2:ℚ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
        change 1 ≤ (s.card:ℚ)-1
        linarith))

private theorem best_index (f : I → T → X → ℚ)
    (w : I → T → ℚ) (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, ∑ t, w i t = 1)
    (hz : ∀ x, ∑ i, ∑ t, w i t * f i t x = 0)
    (m D : ℕ) (hb : ∀ i s t, energy (f i s - f i t) ≤ 2*(m:ℚ))
    (hc : (∑ i, (univ.filter fun t => 0 < w i t).card) ≤ Fintype.card I + D) :
    ∃ a : I → T, (∀ i, 0 < w i (a i)) ∧ energy (∑ i, f i (a i)) ≤ (D:ℚ)*m := by
  classical
  have hp (i) : ∃ t, 0 < w i t := by
    by_contra! h
    have z := sum_nonpos (s := univ) (fun t _ => h t)
    rw [hs] at z
    norm_num at z
  choose c hpos using hp
  let A := univ.filter (fun a : I → T => ∀ i, 0 < w i (a i))
  let U := fun a : I → T => ∑ i, f i (a i)
  obtain ⟨a,ha,hmin⟩ := exists_min_image A (fun a => energy (U a))
    ⟨c,mem_filter.mpr ⟨mem_univ _,hpos⟩⟩
  have ha' := (mem_filter.mp ha).2
  refine ⟨a,ha',?_⟩
  have ht (i t) (h : 0 < w i t) :
      pairing (U a) (f i (a i)) - pairing (U a) (f i t) ≤ m := by
    refine improve ?_ (hb i _ _)
    have hmem : Function.update a i t ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun j => ?_⟩
      by_cases hji : j = i
      · subst j; simpa using h
      rw [Function.update_of_ne hji]; exact ha' _
    have eq : U (Function.update a i t) = U a + f i t - f i (a i) := by
      unfold U
      rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => f j (a j)) (mem_univ i)]
      rw [Function.update_self]
      have e := sum_congr (s₁ := univ.erase i) rfl
        (fun j hj => show f j (Function.update a i t j) = f j (a j) by
          rw [Function.update_of_ne (mem_erase.mp hj).1])
      rw [e]; abel
    rw [← eq]
    exact hmin _ hmem
  have hle := sum_le_sum (s := univ) (fun i _ =>
    average_shift (w i) (fun t => pairing (U a) (f i t)) (a i) (hw i) (hs i) (ha' i) m (ht i))
  rw [sum_sub_distrib, ← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← Nat.cast_sum] at hle
  have lhs : (∑ i, pairing (U a) (f i (a i))) = energy (U a) := by
    unfold pairing
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum,← Finset.sum_apply,pow_two]
  have rhs : (∑ i, ∑ t, w i t * pairing (U a) (f i t)) = 0 := by
    unfold pairing
    simp only [mul_sum,mul_left_comm (w _ _) (U a _)]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    simp only [← mul_sum,hz,mul_zero]
  rw [lhs,rhs,sub_zero] at hle
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [sub_le_iff_le_add,add_comm]
  exact_mod_cast hc

end MinSquares

section BetterRounding

variable {X T Y : Type} [Fintype X] [Fintype I] [Fintype T] [Fintype Y] [Nonempty T]

private theorem round_best (v : I → T → Y → ℚ) (D : ℕ) (hD : Fintype.card Y ≤ D)
    (e : X → Y) (m : ℕ) (hz : ∀ x, ∑ i, ∑ t, v i t (e x) = 0)
    (hE : ∀ i s t, energy (fun x => v i s (e x) - v i t (e x)) ≤ 2*(m:ℚ)) :
    ∃ a : I → T, energy (fun x => ∑ i, v i (a i) (e x)) ≤ (D:ℚ)*m ∧
      ∀ (S : Finset Y) (l r : ℚ), l ≤ r →
      (∀ i t, l ≤ ∑ y ∈ S, v i t y ∧ ∑ y ∈ S, v i t y ≤ r) →
      (∑ i, ∑ y ∈ S, v i (a i) y) ≤
        (∑ i, ∑ t, ∑ y ∈ S, v i t y) / Fintype.card T + D*(r-l) := by
  obtain ⟨w,hw,hs,hc,he⟩ := compress v
  let F := fun i t x => v i t (e x)
  have ht (x) : ∑ i, ∑ t, w i t * F i t x = 0 := by
    unfold F
    rw [he,hz,zero_div]
  obtain ⟨a,ha,hm⟩ := best_index F w hw hs ht m D hE (hc.trans (Nat.add_le_add_left hD _))
  refine ⟨a,?_,fun S l r hl hv => ?_⟩
  · rw [show (fun x => ∑ i, v i (a i) (e x)) = ∑ i, F i (a i) by
      funext x; rw [Finset.sum_apply]]
    exact hm

  let u := fun i t => ∑ y ∈ S, v i t y
  have ht := sum_le_sum (s := univ) fun i _ =>
    round_one (w i) (u i) (a i) (hw i) (hs i) (ha i) l r (hv i)
  rw [sum_add_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  have bound : (∑ i, ((univ.filter fun t => 0 < w i t).card:ℚ)) - Fintype.card I ≤ D := by
    rw [← Nat.cast_sum,sub_le_iff_le_add,add_comm]
    exact_mod_cast hc.trans (Nat.add_le_add_left hD _)
  have eq : ∑ i, ∑ t, w i t * u i t = (∑ i, ∑ t, u i t)/Fintype.card T := by
    unfold u
    simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    conv_rhs =>
      arg 1
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm, sum_comm (s := univ) (t := S) (f := fun i y => ∑ t, v i t y)]
    simp only [he, sum_div]
  rw [eq] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr hl)))

end BetterRounding

section L2

variable [Fintype R] [DecidableEq R]

private theorem dist_bound (p : R → Bool) (f g : R → R) :
    energy (fun z : R × R => (net p f z.1 z.2 : ℚ) - net p g z.1 z.2) ≤
      2*(Fintype.card R:ℚ) := by
  have ht (x y : R) :
      ((net p f x y : ℚ) - net p g x y)^2 ≤ (if f x = y then 1 else 0) +
        (if g x = y then 1 else 0) := by
    cases hx : p x <;> by_cases he : f x = y <;> by_cases he' : g x = y <;>
      norm_num [net,vec,sgn,hx,he,he']
  unfold energy
  rw [Fintype.sum_prod_type]
  have h : (∑ _x : R, (2:ℚ)) = 2*Fintype.card R := by simp [mul_comm]
  rw [← h]
  apply sum_le_sum
  intro x _
  exact (sum_le_sum (s := univ) (fun y _ => ht x y)).trans
    (by rw [sum_add_distrib,Fintype.sum_ite_eq,Fintype.sum_ite_eq];norm_num)

omit [DecidableEq R] in
private theorem mass_square {v : Flow R} (h : skew v) {D : ℕ}
    (he : energy (fun e : R × R => (v e.1 e.2 : ℚ)) ≤ (D:ℚ)*(Fintype.card R)) :
    mass v ≤ Nat.sqrt ((Fintype.card R)^3 * D / 4) := by
  have eq : (2:ℤ) * mass v = ∑ e : R × R, |v e.1 e.2| := by
    have ht : (∑ e : R × R, (v e.2 e.1).toNat) = mass v :=
      (Equiv.prodComm R R).sum_comp (fun e => (v e.1 e.2).toNat)
    rw [two_mul]
    conv_lhs => rhs; rw [← ht]
    rw [mass,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [h e.1 e.2,abs_eq_max_neg]
    omega
  have le := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun e : R × R => |v e.1 e.2|)
  rw [← eq,card_univ,Fintype.card_prod] at le
  simp only [sq_abs] at le
  have h1 : ∑ e : R × R, v e.1 e.2 ^ 2 ≤ (D:ℤ)*Fintype.card R := by
    have he' : (∑ e : R × R, (v e.1 e.2:ℚ) ^ 2) ≤ (D:ℚ)*Fintype.card R := he
    exact_mod_cast he'
  have h2 := le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (by decide)]
  have h3 : (mass v:ℤ)^2 * 4 ≤ (Fintype.card R:ℤ)^3 * D := by
    push_cast at h2
    linarith only [h2]
  exact_mod_cast h3

end L2

section Reserve
variable [Fintype R] [Fintype I] [Nonempty I] {k : ℕ}

/-- Find a pivot whose every required switch has its own pool. Each tag
has two versions according to the direction of change on its free edge. -/
private theorem scaled_reserve [Nonempty R] [DecidableEq R]
    (A : I → R → Bool) (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (q : ℕ) (hn : 2*(Fintype.card R)^3*q ≤ Fintype.card I) :
    ∃ (P : R → Bool) (a b : R) (f : I → Option (Tag R)),
      P a = true ∧ P b = false ∧ (∀ c, (univ.filter fun x => P x = c).card = k) ∧
      (∀ i t, f i = some t → needed P a b t ∧ supports (A i) a b t) ∧
      ∀ t, needed P a b t → k*q ≤
        (univ.filter fun i => f i = some t).card := by
  classical
  obtain ⟨a⟩ := ‹Nonempty R›
  obtain ⟨b,hb⟩ := anchor A hc hg a
  let s := univ.filter fun i => A i a ≠ A i b
  let m := Fintype.card R
  let r := k*q
  have hlt : (univ : Finset (Tag R)).card*r < s.card := by
    have eq : (univ : Finset (Tag R)).card*r = m^3*q := by
      rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
      unfold r m
      rw [hc]
      ring
    rw [eq]
    unfold m s
    rw [mul_assoc] at hn
    omega
  obtain ⟨i,hi,g,hg',hh⟩ := allocate (fun i t => supports (A i) a b t) r univ s hlt
  let P := fun x => decide (A i x = A i a)
  let f := fun u => (g u).filter (fun t => decide (needed P a b t))
  have eq (u t) : f u = some t ↔ g u = some t ∧ needed P a b t := by
    unfold f
    simp [Option.filter_eq_some_iff]
  have ne := (mem_filter.mp hi).2
  have hv : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  refine ⟨P,a,b,f,by simp [P], by simp [P, Ne.symm ne],?_,?_,?_⟩
  · intro c
    cases c
    · simpa only [P,decide_eq_false_iff_not,Bool.eq_not_iff] using half_card hv hc (!(A i a))
    · simpa [P] using half_card hv hc (A i a)
  · intro u t ht
    obtain ⟨h1,h2⟩ := (eq u t).mp ht
    exact ⟨h2,(hg' _ _ h1).2.2⟩
  intro t ht
  have has : supports (A i) a b t := by
    have h1 := of_decide_eq_true ht.1
    have h2 : A i t.2.1 ≠ A i a := of_decide_eq_false ht.2.1
    exact ⟨ne,h1,(Bool.eq_not_iff.mpr h2).trans (Bool.eq_not_iff.mpr (Ne.symm ne)).symm⟩
  apply (hh t (mem_univ _) has).trans
  exact card_le_card fun u hu => mem_filter.mpr ⟨mem_univ _,(eq _ _).mpr ⟨(mem_filter.mp hu).2,ht⟩⟩

end Reserve

/-! ### Independent switches within one column -/

section Within

variable [DecidableEq R] {P p : R → Bool} {s : Finset R} {f : R → R}

private def restrictNet (p : R → Bool) (f : R → R) (s : Finset R) : Flow R :=
  fun x y => if x ∈ s then net p f x y else 0

private theorem restrict_union {s t : Finset R} (d : Disjoint s t) (p : R → Bool) (f : R → R) :
    restrictNet p f (s ∪ t) = restrictNet p f s + restrictNet p f t := by
  funext x y
  by_cases h : x ∈ s
  · simp [restrictNet,h,disjoint_left.mp d h]
  · simp [restrictNet,h]

private theorem restrict_pair (hf : across p f) (x : R) (hx : p x = true) :
    restrictNet p f {x,f x} = arc x (f x) := by
  have hy : p (f x) = false := by rw [(hf x).2,hx]; rfl
  have ne : f x ≠ x := by intro he; rw [he,hx] at hy; contradiction
  funext a b
  by_cases ha : a = x
  · subst a
    simp [restrictNet,arc,hx,vec,sgn,net,Ne.symm ne,eq_comm]
  by_cases hb : a = f x
  · subst a
    simp [restrictNet,arc,net,(hf x).1,hy,vec,sgn,ha,eq_comm,neg_ite]
  simp [restrictNet,arc,ha,hb]

omit [DecidableEq R] in
private theorem dual_ends (hf : across p f) (cl : ∀ z ∈ s, f z ∈ s)
    (hP : ∑ x ∈ s, vec P x = 0) {w} (hw : w ∈ s) (he : P w = P (f w)) :
    ∀ b : Bool, ∃ x ∈ s, p x = true ∧ P x = b ∧ P (f x) = b := by
  have ht : ∑ z ∈ s, (vec P z + vec P (f z)) = 0 := by
    have h : ∑ z ∈ s, vec P (f z) = ∑ z ∈ s, vec P z :=
      sum_bij' (fun a _ => f a) (fun a _ => f a) cl cl
        (fun z _ => (hf z).1) (fun z _ => (hf z).1) (by intros; rfl)
    rw [sum_add_distrib,h,hP,zero_add]
  intro b
  have ex : ∃ x ∈ s, P x = b ∧ P (f x) = b := by
    by_contra! hn
    have hne : P w ≠ b := fun h => hn w hw h (he.symm.trans h)
    have hh : ∑ z ∈ s, sgn b * (vec P z + vec P (f z)) = 0 := by
      rw [← mul_sum,ht,mul_zero]
    have hle (z) (hz : z ∈ s) : sgn b * (vec P z + vec P (f z)) ≤ 0 := by
      have := hn z hz
      unfold vec
      revert this
      cases b <;> cases P z <;> cases P (f z) <;> decide
    have := (sum_eq_zero_iff_of_nonpos hle).mp hh w hw
    unfold vec at this
    rw [← he] at this
    revert this hne
    cases b <;> cases P w <;> decide
  obtain ⟨x,hx,h1,h2⟩ := ex
  cases e : p x
  · exact ⟨_,cl _ hx,by rw [(hf x).2,e];rfl,h2,by rw [(hf x).1,h1]⟩
  · exact ⟨x,hx,e,h1,h2⟩


private theorem split_matching (hf : across p f) (cl : ∀ z ∈ s, f z ∈ s)
    (hP : ∑ x ∈ s, vec P x = 0) :
    ∃ L : Multiset (Domino R), (∀ d ∈ L, suited P d) ∧
      internal P (restrictNet p f s) = addUp source L ∧
      ∀ Z ≤ L, patch p s (restrictNet p f s + addUp move Z) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ex : ∃ w ∈ s, P w = P (f w)
    case neg =>
      push Not at ex
      refine ⟨0,by simp,?_,?_⟩
      · funext x y
        by_cases hx : x ∈ s
        · by_cases hy : f x = y
          · subst y; simp [internal,ex _ hx]
          · simp [internal,restrictNet,hx,net,hy]
        · simp [internal,restrictNet,hx]
      intro Z hz
      have he := le_antisymm hz (Multiset.zero_le _)
      rw [he,addUp_zero,add_zero]
      exact ⟨f,fun u hu => ⟨cl _ hu,hf _⟩,fun _ _ => rfl⟩
    obtain ⟨w,hw,he⟩ := ex
    obtain ⟨x,hx,px,x1,x2⟩ := dual_ends hf cl hP hw he true
    obtain ⟨y,hy,py,y1,y2⟩ := dual_ends hf cl hP hw he false
    have qx : p (f x) = false := by rw [(hf x).2,px];rfl
    have qy : p (f y) = false := by rw [(hf y).2,py];rfl
    have nx : x ≠ f x := by intro h; rw [← h,px] at qx; contradiction
    have ny : y ≠ f y := by intro h; rw [← h,py] at qy; contradiction
    have nxy : x ≠ y := by intro h; rw [h,y1] at x1; contradiction
    have nf : f x ≠ f y := by intro h; rw [h,y2] at x2; contradiction
    have nx' : x ≠ f y := by intro h; rw [h,y2] at x1; contradiction
    have ny' : f x ≠ y := by intro h; rw [h,y1] at x2; contradiction
    let A : Finset R := {x,f x}
    let B : Finset R := {y,f y}
    let U := A ∪ B
    let d : Domino R := ((x,f x),(y,f y))
    have gd : suited P d := ⟨⟨nx,ny⟩,x1,x2,y1,y2⟩
    have sub : U ⊆ s := union_subset (insert_subset hx (singleton_subset_iff.mpr (cl _ hx)))
      (insert_subset hy (singleton_subset_iff.mpr (cl _ hy)))
    have dis : Disjoint A B := by simp [A,B,nxy.symm,nx'.symm,ny'.symm,nf.symm]
    have cls (u) (hu : u ∈ U) : f u ∈ U := by
      simp only [U,A,B,mem_union,mem_insert,mem_singleton] at *
      rcases hu with (rfl|rfl)|(rfl|rfl) <;> simp [(hf _).1]
    have rest (u) (hu : u ∈ s \ U) : f u ∈ s \ U := by
      obtain ⟨h,k⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨cl _ h,fun e => k ((hf u).1 ▸ cls _ e)⟩
    have bal : ∑ u ∈ s \ U, vec P u = 0 := by
      have hu : ∑ u ∈ U, vec P u = 0 := by
        rw [sum_union dis,sum_pair nx,sum_pair ny]
        simp [vec,x1,x2,y1,y2,sgn]
      have hh := sum_sdiff (f := vec P) sub
      rwa [hu,add_zero,hP] at hh
    have lt : s \ U ⊂ s := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨x,hx,by simp [U,A]⟩
    obtain ⟨L,gl,eh,ph⟩ := ih _ lt rest bal
    have eU : restrictNet p f U = source d := by
      rw [restrict_union dis,restrict_pair hf x px,restrict_pair hf y py]
      rfl
    have eq : restrictNet p f s = source d + restrictNet p f (s \ U) := by
      have t := restrict_union (show Disjoint U (s \ U) from disjoint_sdiff) p f
      rwa [union_sdiff_of_subset sub,eU] at t
    have u0 : patch p U (source d) := by
      rw [← eU]
      exact ⟨f,fun _ hi => ⟨cls _ hi,hf _⟩,fun _ _ => rfl⟩
    have u1 : patch p U (reroute d) := by
      have e : U = {x,f y,y,f x} := by
        ext; simp only [U,A,B,mem_insert,mem_singleton,mem_union]; apply Iff.of_eq; ac_rfl
      rw [e]
      exact patch2 px qy py qx ⟨nxy,Ne.symm nf⟩
    refine ⟨d ::ₘ L,?_,?_,?_⟩
    · intro e he'
      rcases Multiset.mem_cons.mp he' with rfl|h
      · exact gd
      exact gl _ h
    · have h0 : internal P (source d) = source d := by
        simp [d,source,unit,arc_support,x1,x2,y1,y2]
      rw [eq,internal_add,h0,eh,addUp_cons]
    intro Z hz
    have t0 : ∀ V ≤ L, patch p (U ∪ s \ U) (source d + (restrictNet p f (s \ U) + addUp move V)) :=
      fun V hV => patch_join u0 (ph V hV) disjoint_sdiff
    by_cases hm : d ∈ Z
    · obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hm
      have hV := (Multiset.cons_le_cons_iff _).mp hz
      have hh := patch_join u1 (ph V hV) disjoint_sdiff
      rw [union_sdiff_of_subset sub] at hh
      rw [eq,addUp_cons,move]
      convert hh using 1
      abel
    · obtain ⟨T,ht⟩ := Multiset.le_iff_exists_add.mp hz
      have ht' : d ∈ T := by
        have t : d ∈ Z+T := ht ▸ Multiset.mem_cons_self d L
        exact (Multiset.mem_add.mp t).resolve_left hm
      obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem ht'
      rw [Multiset.add_cons,Multiset.cons_inj_right] at ht
      have hh := t0 Z (Multiset.le_iff_exists_add.mpr ⟨V,ht⟩)
      rw [union_sdiff_of_subset sub] at hh
      rwa [eq,add_assoc]

end Within

section Squares

variable [DecidableEq R]

private def square (a b x y : R) : Flow R := (arc x y + arc a b) - (arc x b + arc a y)

private def action (a b : R) (t : Tag R) :=
  if t.2.2 then square a b t.1 t.2.1 else -square a b t.1 t.2.1

private theorem opposite_square (a b x y : R) : square b a y x = -square a b x y := by
  unfold square
  rw [back x y,back a b,back a y,back x b]
  abel

variable [Fintype R] {P p : R → Bool} {s : Finset R}

omit [Fintype R] in
private theorem cross_rest (h : (∑ x ∈ s, vec p x) = 0)
    (k : (∑ x ∈ s, vec P x) = 0) :
    ∃ v, patch p s v ∧ internal P v = 0 := by
  let a := fun x : s => p x.val
  let b := fun x : s => P x.val
  rw [sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)] at h k
  obtain ⟨f,hf,hg⟩ := cross_two (p := a) (q := b) h k
  let F := fun x => if hx : x ∈ s then (f ⟨x,hx⟩).val else x
  refine ⟨restrictNet p F s,⟨F,?_,fun _ _ => rfl⟩,?_⟩
  · intro x hx
    have m := (f ⟨x,hx⟩).property
    simp only [F, dif_pos hx, m, dif_pos, Subtype.coe_eta, (hf ⟨x,hx⟩).1, true_and]
    exact (hf ⟨x,hx⟩).2
  · funext x y
    by_cases hx : x ∈ s
    · have hne : P x ≠ P (F x) := by
        have he : P (F x) = !P x := by
          rw [show F x = (f ⟨x,hx⟩).val from dif_pos hx]
          exact (hg ⟨x,hx⟩).2
        rw [he]; simp
      by_cases e : F x = y
      · subst y; simp [internal,hne]
      · simp [internal,restrictNet,hx,net,e]
    · simp [internal,restrictNet,hx]

private theorem seed_pos {a b x y : R} (hp : valid p) (hP : valid P)
    (pa : p a = true) (pb : p b = false) (px : p x = true) (py : p y = false)
    (hne : x ≠ a) (hne' : y ≠ b)
    (u : Bool) (h1 : P a = u) (h2 : P b = !u) (h3 : P x = u) (h4 : P y = !u) (t : Bool) :
    ∃ v ∈ choices p, internal P v = 0 ∧
      v + (if t then square a b x y else -square a b x y) ∈ choices p := by
  let U : Finset R := {x,y,a,b}
  have le := patch2 px py pa pb ⟨hne,hne'⟩
  have ri := patch2 px pb pa py ⟨hne,Ne.symm hne'⟩
  have e : ({x,b,a,y} : Finset R) = U := by
    ext; simp only [U,mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl
  rw [e] at ri
  have hp' := sum_add_sum_compl U (vec p)
  rw [patch_zero le, zero_add,show (∑ x, vec p x) = 0 from hp] at hp'
  have bal : ∑ z ∈ U, vec P z = 0 := by
    have ne1 : x ≠ y := by intro h; rw [h,py] at px; contradiction
    have ne2 : x ≠ b := by intro h; rw [h,pb] at px; contradiction
    have ne3 : y ≠ a := by intro h; rw [h,pa] at py; contradiction
    have ne4 : a ≠ b := by intro h; rw [h,pb] at pa; contradiction
    rw [sum_insert (by simp [ne1,ne2,hne]), sum_insert (by simp [ne3,hne']), sum_pair ne4]
    simp only [vec,h1,h2,h3,h4,sgn_neg]
    abel
  have hP' := sum_add_sum_compl U (vec P)
  rw [bal,zero_add,show (∑ x, vec P x) = 0 from hP] at hP'
  obtain ⟨v,hv,h0⟩ := cross_rest hp' hP'
  have lef := patch_join (s := U) le hv disjoint_compl_right
  have rig := patch_join ri hv disjoint_compl_right
  rw [union_compl] at lef rig
  cases t
  · refine ⟨_,patch_finish lef,?_,?_⟩
    · simp [arc_support,h1,h2,h3,h4,h0]
    · simp only [Bool.false_eq_true,if_false,square]
      convert patch_finish rig using 1; abel
  · refine ⟨_,patch_finish rig,?_,?_⟩
    · simp [arc_support,h1,h2,h3,h4,h0]
    · simp only [if_true,square]
      convert patch_finish lef using 1; abel

private theorem seed {a b : R} (hp : valid p) (hP : valid P)
    (ha : P a = true) (hb : P b = false) {t : Tag R}
    (h : needed P a b t) (hs : supports p a b t) :
    ∃ f, across p f ∧ internal P (net p f) = 0 ∧ net p f + action a b t ∈ choices p := by
  rcases t with ⟨x,y,t⟩
  obtain ⟨hx,hy,ne1,ne2⟩ := h
  obtain ⟨hne,px,py⟩ := hs
  change P x = true at hx
  change P y = false at hy
  change p x = p a at px
  change p y = p b at py
  cases e : p a
  · have hq : p b = true := by revert hne; rw [e]; cases p b <;> decide
    obtain ⟨_,⟨f,hf,rfl⟩,hn,ht⟩ := seed_pos hp hP hq e (py.trans hq) (px.trans e)
      ne2 ne1 false hb ha hy hx (!t)
    exact ⟨f,hf,hn,by cases t <;> simpa [action,opposite_square a b x y] using ht⟩
  · have hq : p b = false := by revert hne; rw [e]; cases p b <;> decide
    obtain ⟨_,⟨f,hf,rfl⟩,hn,ht⟩ := seed_pos hp hP e hq (px.trans e) (py.trans hq)
      ne1 ne2 true ha hb hx hy t
    exact ⟨f,hf,hn,ht⟩

end Squares

section Flexible

variable [DecidableEq R]

private def flexible (P : R → Bool) (a b : R) (V : Set (Flow R)) (F : Flow R)
    (B : Multiset (Tag R)) : Prop :=
  ∃ L, (∀ d ∈ L, suited P d) ∧ internal P F = addUp source L ∧
    ∀ Z ≤ L, ∀ U ≤ B, F + addUp move Z + addUp (action a b) U ∈ V

private theorem flexible.add {P : R → Bool} {a b : R} {V W : Set (Flow R)} {F G : Flow R}
    {B C : Multiset (Tag R)} (h : flexible P a b V F B) (g : flexible P a b W G C) :
    flexible P a b (V + W) (F + G) (B+C) := by
  obtain ⟨L,hL,eL,fL⟩ := h
  obtain ⟨K,hK,eK,fK⟩ := g
  refine ⟨L+K,fun d hd => (Multiset.mem_add.mp hd).elim (hL _) (hK _),?_,?_⟩
  · rw [internal_add,eL,eK,addUp_add]
  intro Z hZ U hU
  obtain ⟨z,hz,z',hz',rfl⟩ := distribute _ _ _ hZ
  obtain ⟨u,hu,u',hu',rfl⟩ := distribute _ _ _ hU
  refine Set.mem_add.mpr ⟨_,fL z hz u hu,_,fK z' hz' u' hu',?_⟩
  rw [addUp_add,addUp_add]
  abel

private theorem flexible.sum {P : R → Bool} {a b : R} {V : I → Set (Flow R)}
    {F : I → Flow R} {B : I → Multiset (Tag R)} (h : ∀ i, flexible P a b (V i) (F i) (B i))
    (S : Finset I) : flexible P a b (∑ i ∈ S,V i) (∑ i ∈ S,F i) (∑ i ∈ S,B i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨0,by simp,by simp,?_⟩
    intro Z hz U hu
    simp [Multiset.le_zero.mp hz, Multiset.le_zero.mp hu]
  | @insert i s hi ih =>
    simp only [sum_insert hi]; exact (h i).add ih

variable [Fintype R] {P p : R → Bool} {a b : R}

private theorem normal_flex (hP : valid P) {f : R → R} (hf : across p f) :
    flexible P a b (choices p) (net p f) 0 := by
  obtain ⟨L,hg,he,ht⟩ := split_matching (s := univ) hf (fun _ _ => mem_univ _) hP
  have e : restrictNet p f univ = net p f := by ext; simp [restrictNet]
  rw [e] at he ht
  refine ⟨L,hg,he,?_⟩
  intro Z hz U hu
  rw [Multiset.le_zero.mp hu,addUp_zero,add_zero]
  exact patch_finish (ht Z hz)

omit [Fintype R] in
private theorem special_flex {f : R → R} (hf : across p f)
    (h0 : internal P (net p f) = 0) {t : Tag R} (ht : net p f + action a b t ∈ choices p) :
    flexible P a b (choices p) (net p f) {t} := by
  refine ⟨0,by simp,by simp [h0],?_⟩
  intro Z hz U hu
  rw [Multiset.le_zero.mp hz,addUp_zero,add_zero]
  rcases Multiset.le_singleton.mp hu with rfl|rfl
  · rw [addUp_zero,add_zero]; exact ⟨_,hf,rfl⟩
  simpa [addUp] using ht

private def prize {k : ℕ} [NeZero k] (u : Option (Tag R)) (t : Fin k) : Multiset (Tag R) :=
  match u with
  | none => 0
  | some d => if t = 0 then {d} else 0

private theorem local_mixture {k : ℕ} [NeZero k] (hc : Fintype.card R = 2*k)
    (hp : valid p) (hP : valid P) (ha : P a = true) (hb : P b = false)
    (u : Option (Tag R)) (hu : ∀ d, u = some d → needed P a b d ∧ supports p a b d) :
    ∃ g : Fin k → R → R, (∀ t, across p (g t)) ∧
      (∀ t, flexible P a b (choices p) (net p (g t)) (prize u t)) ∧
      ∀ x y, ∑ t, net p (g t) x y =
        (if p x then 1 else 0) - (if p y then 1 else 0) := by
  have h := half_card hp hc true
  cases u with
  | none =>
    obtain ⟨f,hf⟩ := exists_across hp
    obtain ⟨g,_,hg,he⟩ := rotate_cut hf h
    exact ⟨g,hg,fun t => normal_flex hP (hg t),he⟩
  | some d =>
    obtain ⟨f,hf,hz,ht⟩ := seed hp hP ha hb (hu d rfl).1 (hu d rfl).2
    obtain ⟨g,h0,hg,he⟩ := rotate_cut hf h
    refine ⟨g,hg,?_,he⟩
    intro t
    by_cases e : t = 0
    · rw [e,h0,prize,if_pos rfl]
      exact special_flex hf hz ht
    · rw [prize,if_neg e]
      exact normal_flex hP (hg _)

end Flexible

section ErrorBounds

variable [Fintype R] [DecidableEq R] {k : ℕ}

omit [Fintype R] in
private theorem net_single (p : R → Bool) (f : R → R) (x y) :
    (-1:ℤ) ≤ net p f x y ∧ net p f x y ≤ 1 := by
  unfold net vec sgn
  split_ifs <;> decide

variable [Fintype I] [NeZero k] {P : R → Bool} {a b : R}

private abbrev Stat (P : R → Bool) (a b : R) :=
  (R × R) ⊕ {t : Tag R // needed P a b t}

private def measureAt (P : R → Bool) (a b : R) (F : I → Fin k → Flow R)
    (L : I → Option (Tag R)) (i : I) (j : Fin k) : Stat P a b → ℚ :=
  Sum.elim (fun xy => (F i j xy.1 xy.2 : ℚ))
    (fun u => -((prize (L i) j).count u.val : ℚ))

private def roundCert (P : R → Bool) (a b : R) (F : I → Fin k → Flow R)
    (L : I → Option (Tag R)) (D : ℕ) (c : I → Fin k) :=
  let v := measureAt P a b F L
  ∀ (S : Finset (Stat P a b)) (l r : ℚ), l ≤ r →
    (∀ i t, l ≤ ∑ y ∈ S, v i t y ∧ ∑ y ∈ S, v i t y ≤ r) →
      (∑ i, ∑ y ∈ S, v i (c i) y) ≤ (∑ i, ∑ t, ∑ y ∈ S, v i t y) /
        Fintype.card (Fin k) + D*(r-l)

variable {F : I → Fin k → Flow R} {L : I → Option (Tag R)} {D : ℕ} {c : I → Fin k}

omit [Fintype R] in
private theorem rounded_upper (hr : roundCert P a b F L D c)
    (hz : ∀ x y, ∑ i, ∑ t, F i t x y = 0)
    (S : Finset (R × R)) (r : ℕ)
    (h : ∀ i t, -(r:ℤ) ≤ ∑ e ∈ S, F i t e.1 e.2 ∧ ∑ e ∈ S, F i t e.1 e.2 ≤ r) :
    (∑ e ∈ S, (∑ i, F i (c i)) e.1 e.2) ≤ (2*r*D:ℤ) := by
  let V := S.image (Sum.inl (β := {t : Tag R // needed P a b t}))
  have eq (i j) : ∑ y ∈ V, measureAt P a b F L i j y =
      ((∑ e ∈ S, F i j e.1 e.2 : ℤ) : ℚ) := by
    rw [sum_image Sum.inl_injective.injOn,Int.cast_sum]; rfl
  have hh (i j) : -(r:ℚ) ≤ ∑ y ∈ V, measureAt P a b F L i j y ∧
      ∑ y ∈ V, measureAt P a b F L i j y ≤ r := by
    rw [eq]
    exact_mod_cast h i j
  have bound := hr V (-r) r (by linarith) hh
  have total : (∑ i, ∑ j, ∑ e ∈ S, F i j e.1 e.2) = 0 := by
    conv_lhs =>
      arg 2
      ext i
      rw [sum_comm]
    rw [sum_comm]
    exact sum_eq_zero fun _ _ => hz _ _
  simp only [eq,← Int.cast_sum,total,Int.cast_zero,zero_div,zero_add] at bound
  simp only [Finset.sum_apply]
  rw [sum_comm]
  have le : ((∑ i, ∑ e ∈ S, F i (c i) e.1 e.2 : ℤ) : ℚ) ≤ 2*r*D := by
    exact bound.trans (by apply le_of_eq;ring)
  exact_mod_cast le

omit [Fintype R] in
private theorem rounded_prizes (hr : roundCert P a b F L D c)
    (t : Tag R) (ht : needed P a b t) (m : ℕ)
    (hb : k*m ≤ (univ.filter fun i => L i = some t).card) :
    m ≤ (∑ i, prize (L i) (c i)).count t + D := by
  let u : {s : Tag R // needed P a b s} := ⟨t,ht⟩
  let V := ({Sum.inr u} : Finset (Stat P a b))
  have eq (i j) : (∑ y ∈ V, measureAt P a b F L i j y) =
      -((prize (L i) j).count t : ℚ) := by rw [sum_singleton]; rfl
  have score (i) (j : Fin k) : (prize (L i) j).count t =
      if j = 0 then (if L i = some t then 1 else 0) else 0 := by
    cases e : L i <;> by_cases h : j = 0 <;> simp [h,prize,Multiset.count_singleton,eq_comm]
  have range' (i j) : (-1:ℚ) ≤ ∑ y ∈ V, measureAt P a b F L i j y ∧
      ∑ y ∈ V, measureAt P a b F L i j y ≤ 0 := by
    rw [eq,score]
    split_ifs <;> norm_num
  have hh := hr V (-1) 0 (by norm_num) range'
  have total : (∑ i, ∑ j : Fin k, (prize (L i) j).count t) =
      (univ.filter fun i => L i = some t).card := by
    simp only [score,Fintype.sum_ite_eq',sum_boole,Nat.cast_id]
  simp only [eq,sum_neg_distrib,← Nat.cast_sum,total,Fintype.card_fin,
    sub_neg_eq_add,zero_add,mul_one,neg_div] at hh
  have hm : (m:ℚ) ≤ ((univ.filter fun i => L i = some t).card:ℚ)/k := by
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos k : (0:ℚ) < k),mul_comm]
    exact_mod_cast hb
  rw [Multiset.count_sum']
  have he : (m:ℚ) ≤ ((∑ i, (prize (L i) (c i)).count t : ℕ) : ℚ) + D := by
    linarith
  exact_mod_cast he

end ErrorBounds

section Selection

variable [Fintype R] [DecidableEq R] [Fintype I] {k : ℕ} [NeZero k]
  {A : I → R → Bool} {P : R → Bool} {a b : R}

private theorem rounded_table (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (ha : P a = true) (hb : P b = false)
    (hP : ∀ c, (univ.filter fun x => P x = c).card = k)
    (L : I → Option (Tag R)) (hl : ∀ i t, L i = some t → needed P a b t ∧ supports (A i) a b t)
    (q D : ℕ) (hD : Fintype.card R * Fintype.card R + 2*k*k ≤ D)
    (hstock : ∀ t, needed P a b t → k*q ≤ (univ.filter fun i => L i = some t).card) :
    ∃ F B, flexible P a b (flows (tab A)) F B ∧ mass F ≤ Nat.sqrt ((Fintype.card R)^3 * D / 4) ∧
      (∀ x y, F x y ≤ 2*(D:ℤ)) ∧ ∀ t, needed P a b t → q ≤ B.count t + D := by
  have hp : valid P := (valid_iff _).mpr (by rw [hP,hc])
  have hcol (i) : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  choose g hmatch hflex hsum using fun i => local_mixture hc (hcol i) hp ha hb (L i) (hl i)
  let F := fun i t => net (A i) (g i t)
  have zero (x y) : ∑ i, ∑ t, F i t x y = 0 := by
    have he := (charge_iff A).mp hz
    simp only [F,hsum,sum_sub_distrib,sum_boole]
    have hx := he x
    have hy := he y
    omega
  have size : Fintype.card (Stat P a b) ≤ D := by
    rw [Fintype.card_sum,Fintype.card_prod]
    exact le_trans (Nat.add_le_add_left (tag_card P a b hP) _) hD
  have zero' (z : R × R) : ∑ i, ∑ t, measureAt P a b F L i t (.inl z) = 0 := by
    change (∑ i, ∑ t, (F i t z.1 z.2:ℚ)) = 0
    simp only [← Int.cast_sum,zero, Int.cast_zero]
  obtain ⟨c,hen,hr⟩ := round_best (measureAt P a b F L) D size Sum.inl (Fintype.card R)
    zero' (fun i s t => dist_bound (A i) (g i s) (g i t))
  let V := ∑ i, F i (c i)
  have hround : roundCert P a b F L D c := hr
  refine ⟨V,∑ i, prize (L i) (c i),?_,?_,?_,fun t ht => rounded_prizes hround t ht q (hstock _ ht)⟩
  · rw [show flows (tab A) = ∑ i, choices (A i) by
      rw [sum_eq_multiset_sum];simp [flows,tab]]
    exact flexible.sum (fun i => hflex i (c i)) _
  · have he : skew V := by
      intro x y
      simp only [V,F,Finset.sum_apply,← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [net_eq (hmatch i _),net_eq (hmatch i _),neg_sub]
    apply mass_square he
    simp only [V,Finset.sum_apply,Int.cast_sum]
    exact hen
  · intro x y
    have hxy := rounded_upper hround zero {(x,y)} 1 (fun i t => by
      simpa only [sum_singleton,Nat.cast_one] using net_single (A i) (g i t) x y)
    simpa only [sum_singleton,Nat.cast_one,mul_one] using hxy

end Selection

/-! ### Closing the crossing circulation on a double star -/

section Star

variable [Fintype R] [DecidableEq R] [Fintype I]
  {A : I → R → Bool} {F : Flow R} {P : R → Bool} {a b : R}

private theorem conserved (hz : charge (tab A) = 0) (h : F ∈ flows (tab A)) :
    skew F ∧ ∀ x, ∑ y, F x y = 0 := by
  obtain ⟨f,hf,rfl⟩ := (mem_flows A _).mp h
  constructor
  · intro x y
    simp only [Finset.sum_apply,← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [net_eq (hf i),net_eq (hf i),neg_sub]
  · intro x
    simp only [Finset.sum_apply]
    rw [sum_comm]
    have hh := congrFun hz x
    rw [charge_tab,Finset.sum_apply,Pi.zero_apply] at hh
    simpa [net] using hh

private theorem star_zero (hz : charge (tab A) = 0) (h : F ∈ flows (tab A))
    (_ha : P a = true) (_hb : P b = false) (he : internal P F = 0)
    (h0 : ∀ x y, P x = true → P y = false → x ≠ a → y ≠ b → F x y = 0) : F = 0 := by
  obtain ⟨sk,hs⟩ := conserved hz h
  have eq (x y) (e : P x = P y) : F x y = 0 := by
    have := congrFun (congrFun he x) y
    simpa [internal,e] using this
  have row (x) (hx : P x = true) (ne : x ≠ a) : ∀ y, F x y = 0 := by
    have t (y) (ny : y ≠ b) : F x y = 0 := by
      cases hy : P y
      · exact h0 x y hx hy ne ny
      · exact eq _ _ (hx.trans hy.symm)
    intro y
    by_cases h' : y = b
    · subst y
      have hh := hs x
      rwa [sum_eq_single_of_mem b (mem_univ _) (fun y _ => t y)] at hh
    exact t _ h'
  have col (y) (hy : P y = false) : ∀ x, F y x = 0 := by
    have t (x) (nx : x ≠ a) : F y x = 0 := by
      cases hx : P x
      · exact eq _ _ (hy.trans hx.symm)
      · rw [sk,row x hx nx,neg_zero]
    intro x
    by_cases h' : x = a
    · subst x
      have hh := hs y
      rwa [sum_eq_single_of_mem a (mem_univ _) (fun x _ => t x)] at hh
    exact t _ h'
  funext x y
  change F x y = 0
  cases hx : P x
  · exact col x hx y
  cases hy : P y
  · rw [sk,col _ hy,neg_zero]
  exact eq x y (hx.trans hy.symm)

omit [Fintype R] in
private theorem anchored {t : Tag R} (ha : P a = true) (hb : P b = false)
    (h : needed P a b t) : internal P (action a b t) = 0 := by
  have hs : internal P (square a b t.1 t.2.1) = 0 := by
    have sub (u v : Flow R) : internal P (u-v) = internal P u - internal P v := by
      funext x y
      by_cases he : P x = P y <;> simp [internal,he]
    rw [square,sub,internal_add,internal_add]
    simp [arc_support,h.1,h.2.1,ha,hb]
  unfold action
  split
  · exact hs
  · rw [show ∀ u : Flow R, internal P (-u) = -internal P u by
        intro u
        funext x y
        by_cases he : P x = P y <;> simp [internal,he],hs,neg_zero]

omit [Fintype R] in
private theorem anchored_at {t : Tag R} (ha : P a = true) (hb : P b = false)
    (h : needed P a b t) (x y) (hx : P x = true) (hy : P y = false)
    (na : x ≠ a) (nb : y ≠ b) :
    action a b t x y = (if t = (x,y,true) then 1 else 0) -
      (if t = (x,y,false) then 1 else 0) := by
  rcases t with ⟨u,v,s⟩
  change P u = true ∧ P v = false ∧ u ≠ a ∧ v ≠ b at h
  have xnv : x ≠ v := fun e => by rw [e,h.2.1] at hx; contradiction
  have xnb : x ≠ b := fun e => by rw [e,hb] at hx; contradiction
  have yna : y ≠ a := fun e => by rw [e,ha] at hy; contradiction
  cases s <;> simp [action,square,arc,na,nb,xnv,xnb,yna,eq_comm (a := u) (b := x),
    eq_comm (a := v) (b := y),neg_ite]

omit [Fintype R] in
private theorem spend {M : Multiset (Tag R)} (ha : P a = true) (hb : P b = false)
    (h : ∀ t ∈ M, needed P a b t) :
    internal P (addUp (action a b) M) = 0 ∧
    ∀ x y, P x = true → P y = false → x ≠ a → y ≠ b →
      addUp (action a b) M x y = (M.count (x,y,true) : ℤ) - M.count (x,y,false) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons t M ih =>
    have ht := h t (Multiset.mem_cons_self _ _)
    obtain ⟨h1,h2⟩ := ih fun _ e => h _ (Multiset.mem_cons_of_mem e)
    rw [addUp_cons,internal_add,anchored ha hb ht,h1,zero_add]
    refine ⟨rfl,?_⟩
    intro x y hx hy hna hnb
    simp only [Pi.add_apply,anchored_at ha hb ht x y hx hy hna hnb,h2 x y hx hy hna hnb,
      Multiset.count_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
    simp only [eq_comm (a := t)]
    abel


private theorem close_star (hz : charge (tab A) = 0)
    (ha : P a = true) (hb : P b = false) (hi : internal P F = 0)
    (B : Multiset (Tag R)) (hB : ∀ t, needed P a b t → |F t.1 t.2.1| ≤ (B.count t : ℤ))
    (he : ∀ M ≤ B, F + addUp (action a b) M ∈ flows (tab A)) : 0 ∈ flows (tab A) := by
  let count := fun t : Tag R => if needed P a b t then
      (if t.2.2 then -(F t.1 t.2.1) else F t.1 t.2.1).toNat else 0
  let M := Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm count)
  have eq (t) : M.count t = count t := by
    rw [show M = _ from rfl,Finsupp.count_toMultiset]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply count) t
  have le : M ≤ B := by
    apply Multiset.le_iff_count.mpr
    intro t
    rw [eq]
    unfold count
    split
    next h =>
      have := abs_le.mp (hB t h)
      split <;> omega
    exact Nat.zero_le _
  have hd (t) (ht : t ∈ M) : needed P a b t := by
    by_contra h
    have hl := Multiset.count_pos.mpr ht
    rw [eq,show count t = 0 from if_neg h] at hl
    omega
  obtain ⟨h1,h2⟩ := spend ha hb hd
  have ok := he M le
  have h0 : F + addUp (action a b) M = 0 := by
    refine star_zero hz ok ha hb (by rw [internal_add,hi,h1,zero_add]) ?_
    intro x y hx hy nx ny
    have need (s) : needed P a b (x,y,s) := ⟨hx,hy,nx,ny⟩
    rw [Pi.add_apply,Pi.add_apply,h2 x y hx hy nx ny,eq,eq]
    simp only [count,if_pos (need _),Bool.false_eq_true,if_true,if_false]
    omega
  exact h0 ▸ ok

omit [Fintype R] [DecidableEq R] in
private theorem internal_change (P : R → Bool) (u v : Flow R) :
    internal P (u-v) = internal P u - internal P v := by
  funext x y
  by_cases h : P x = P y <;> simp [internal,h]

private theorem complete_flex {k q D M : ℕ} {B : Multiset (Tag R)}
    (ha : P a = true) (hb : P b = false)
    (hc : ∀ c, (univ.filter fun x => P x = c).card = k)
    (hz : charge (tab A) = 0)
    (hF : flexible P a b (flows (tab A)) F B)
    (hm : mass F ≤ M)
    (hu : ∀ x y, F x y ≤ 2*(D:ℤ))
    (ht : ∀ t, needed P a b t → q ≤ B.count t + D)
    (hbudget : 3*D + k*(M) ≤ q) : 0 ∈ flows (tab A) := by
  obtain ⟨L,hL,he,hv⟩ := hF
  obtain ⟨Z,hZ,h0,hmin⟩ := minimal L
  have hz' (d) (hd : d ∈ Z) := hL d (Multiset.mem_of_le hZ hd)
  have he' := he.trans h0.symm
  obtain ⟨n1,n2⟩ := no_inside hz'
  let G := F + addUp move Z
  have zero : internal P G = 0 := by
    unfold G
    rw [delta_sum,internal_add,internal_change,n1,n2,he']
    abel
  have gmem : G ∈ flows (tab A) := by
    simpa only [addUp_zero,add_zero] using hv _ hZ 0 (Multiset.zero_le _)
  have hsk := (conserved hz gmem).1
  have hm' : mass (addUp source Z) ≤ M := by
    rw [← he']
    exact (mass_internal P F).trans hm
  have bound (x y : R) (hne : P x ≠ P y) :
      G x y ≤ 2*(D:ℤ) + ((k*(M):ℕ):ℤ) := by
    have h : addUp source Z x y = 0 := by rw [← he'];simp [internal,hne]
    have hl := (le_abs_self _).trans (new_bound hc hz' hmin x y)
    have ht := Nat.mul_le_mul_left k hm'
    simp only [G,Pi.add_apply,delta_sum,Pi.sub_apply,h,sub_zero]
    have := hu x y
    omega
  refine close_star hz ha hb zero B ?_ (hv _ hZ)
  intro t hn
  have e : P t.1 ≠ P t.2.1 := by rw [hn.1,hn.2.1]; decide
  have le := bound _ _ e
  have ge := bound _ _ (Ne.symm e)
  rw [hsk t.1 t.2.1] at ge
  have := ht t hn
  rw [abs_le]
  omega

end Star


/-- Here 2D = 3m². The quadratic rounding bound gives 4M² ≤ m³D.
For m ≥ 10 this already pays for the reserved switches once n² ≥ m^13. -/
private theorem payment {m k D M n : ℕ} (hm : 10 ≤ m) (hk : m = 2*k)
    (hd : 2*D = 3*m^2) (hu : M^2 * 4 ≤ m^3*D) (hn : m^13 ≤ n^2) :
    2*m^3*(3*D+k*M) ≤ n := by
  have hm3 : 648 ≤ m^3 := (show 648 ≤ (10:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hm 3)
  have he : 8*M^2 ≤ 3*m^5 := by
    nlinarith only [hu,congrArg (fun z => m^3*z) hd]
  have h1 : (9*m+M)^2 ≤ m^5 := by
    nlinarith only [he,Nat.mul_le_mul_left (m^2) hm3,two_mul_le_add_sq (9*m) M]
  have eq : 2*m^3*(3*D+k*M) = m^4*(9*m+M) := by
    nlinarith only [congrArg (fun z => m^3*z) hd,congrArg (fun z => m^3*z*M) hk]
  rw [eq,← Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide),mul_pow]
  calc
    _ ≤ (m^4)^2*m^5 := Nat.mul_le_mul_left _ h1
    _ = m^13 := by ring
    _ ≤ _ := hn

private theorem quantitative [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype I] [Nonempty I] {k : ℕ} (hm : 10 ≤ Fintype.card R)
    (hc : Fintype.card R = 2*k) (hn : (Fintype.card R)^13 ≤ (Fintype.card I)^2)
    (A : I → R → Bool) (hg : good (tab A)) (hz : charge (tab A) = 0) :
    0 ∈ flows (tab A) := by
  let m := Fintype.card R
  let D := m*m+2*k*k
  let M := Nat.sqrt (m^3 * D / 4)
  let q := 3*D + k*M
  have : NeZero k := ⟨by omega⟩
  have eq : 2*D = 3*m^2 := by unfold D m; rw [hc]; ring
  have le : M^2 * 4 ≤ m^3 * D := (Nat.le_div_iff_mul_le (by decide)).mp
    (Nat.le_sqrt'.mp (le_refl M))
  obtain ⟨P,a,b,L,ha,hb,hP,hl,ht⟩ := scaled_reserve A hc hg q (payment hm hc eq le hn)
  obtain ⟨F,B,hF,hh,hu,hb'⟩ := rounded_table hc hg hz ha hb hP L hl q D le_rfl ht
  exact complete_flex ha hb hP hz hF hh hu hb' le_rfl

end Width

/-- A uniform width bound. All dimensions are allowed, including ten.
For fixed height m the sufficient width is at most ⌈m^(13/2)⌉. -/
theorem wide_square {m n : ℕ} (hm : 0 < m) (hn : m^13 ≤ n^2) (em : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have hg := (good_iff A).mpr (by simpa using hc)
  have hz := (charge_iff A).mpr (by simpa using hr)
  apply (flows_iff _).mp
  by_cases hs : m ≤ 8
  · exact small hm em hs _ hg hz
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by
    have h := Nat.pow_pos hm (n := 13)
    rw [e] at hn
    norm_num at hn
    omega)
  have : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  obtain ⟨k,hk⟩ := em
  exact Width.quantitative (k := k) (by rw [Fintype.card_fin];omega)
    (by rw [Fintype.card_fin];omega) (by simpa using hn) A hg hz


theorem wide_seventh_power {m n : ℕ} (hm : 0 < m) (hn : 2*m^7 ≤ n) (em : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have h1 : m^7 ≤ n := by omega
  have h2 : m^13 ≤ n^2 := by
    apply le_trans _ (Nat.pow_le_pow_left h1 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hm (by decide)
  exact wide_square hm h2 em A hc hr

/-! ### Refinement with a quadratic error budget

Split fractional matchings into two smaller complete matching problems.
At each level the squared error increases by at most a constant times
the dimension, independently of the number of blocks at that level.
-/

namespace Width

private abbrev QFlow (R : Type) := R × R → ℚ

private def rat (u : Flow R) : QFlow R := fun e => (u e.1 e.2 : ℚ)

private theorem rat_add (u v : Flow R) : rat (u+v) = rat u + rat v := by
  funext x; simp [rat]

private theorem rat_sum [Fintype I] (u : I → Flow R) :
    rat (∑ i, u i) = ∑ i, rat (u i) := by
  funext x; simp [rat,Finset.sum_apply]

section Increments

variable {X T : Type} [Fintype T] [Fintype X]

private theorem mean_energy (v : T → X → ℚ) (w : T → ℚ) (s : ∑ t, w t = 1)
    (b : X → ℚ) :
    (∑ t, w t * energy (b + v t)) ≤
      energy (b + ∑ t, w t • v t) + ∑ t, w t * energy (v t) := by
  unfold energy
  simp only [mul_sum,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun t x => w t * (v t x)^2),
    ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h (t : T) : w t * (b x + v t x)^2 =
      w t * b x^2 + 2*b x*(w t * v t x) + w t * v t x^2 := by ring
  rw [sum_congr rfl (fun t _ => h t),sum_add_distrib,sum_add_distrib,← sum_mul,s,
    one_mul,← mul_sum]
  nlinarith [sq_nonneg (∑ t, w t * v t x)]

private theorem choose_increment (v : T → X → ℚ) (w : T → ℚ) (s : ∑ t, w t = 1)
    (h : ∀ t, 0 ≤ w t) (b : X → ℚ) (k : ℕ)
    (hk : ∀ t, energy (v t) ≤ k) :
    ∃ t, 0 < w t ∧ energy (b + v t) ≤ energy (b + ∑ t, w t • v t) +
      (((univ.filter fun t => 0 < w t).card:ℚ)-1)*k := by
  let S := univ.filter fun t => 0 < w t
  have ex : ∃ t, 0 < w t := by
    by_contra! hn
    have hu := sum_nonpos (s := univ) (fun t _ => hn t)
    rw [s] at hu
    norm_num at hu
  obtain ⟨x,hx⟩ := ex
  have hm : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  by_cases hl : S.card ≤ 1
  · have hz (t) (ne : t ≠ x) : w t = 0 :=
      le_antisymm (le_of_not_gt fun ht =>
        ne (card_le_one.mp hl _ (mem_filter.mpr ⟨mem_univ _,ht⟩) _ hm)) (h t)
    have hc : S.card = 1 := le_antisymm hl (card_pos.mpr ⟨x,hm⟩)
    refine ⟨x,hx,?_⟩
    rw [sum_eq_single_of_mem x (mem_univ _) (fun t _ ht => hz t ht)] at s
    rw [sum_eq_single_of_mem x (mem_univ _) (fun t _ ht => by rw [hz t ht,zero_smul])]
    change _ ≤ _ + ((S.card:ℚ)-1)*k
    simp [s,hc]
  obtain ⟨a,ha,minimal⟩ := exists_min_image S (fun t => energy (b + v t)) ⟨x,hm⟩
  refine ⟨a,(mem_filter.mp ha).2,?_⟩
  have he : (∑ t, w t * energy (b + v a)) ≤ ∑ t, w t * energy (b + v t) := by
    apply sum_le_sum
    intro t _
    rcases (h t).eq_or_lt with he|ht
    · simp [← he]
    exact mul_le_mul_of_nonneg_left (minimal t (mem_filter.mpr ⟨mem_univ _,ht⟩)) ht.le
  rw [← sum_mul,s,one_mul] at he
  have ht : (∑ t, w t * energy (v t)) ≤ ∑ t, w t * k :=
    sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hk t) (h t))
  rw [← sum_mul,s,one_mul] at ht
  have h2 : (2:ℚ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  exact he.trans ((mean_energy _ _ s b).trans (add_le_add le_rfl (ht.trans
    (le_mul_of_one_le_left (by positivity) (by change 1 ≤ (S.card:ℚ)-1; linarith)))))


variable [Fintype I]

omit [Fintype I] in
private theorem choose_all [Nonempty T] (v : I → T → X → ℚ)
    (w : I → T → ℚ) (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, ∑ t, w i t = 1)
    (k : ℕ) (hk : ∀ i t, energy (v i t) ≤ k) (s : Finset I) (b : X → ℚ) :
    ∃ a : I → T, (∀ i ∈ s, 0 < w i (a i)) ∧
      energy (b + ∑ i ∈ s, v i (a i)) ≤ energy (b + ∑ i ∈ s, ∑ t, w i t • v i t) +
      ∑ i ∈ s, (((univ.filter fun t => 0 < w i t).card:ℚ)-1)*k := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty T›
    exact ⟨fun _ => x,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,h⟩ := ih (b + ∑ t, w i t • v i t)
    obtain ⟨t,ht,he⟩ := choose_increment (v i) (w i) (hs i) (hw i)
      (b + ∑ j ∈ s, v j (a j)) k (hk i)
    refine ⟨Function.update a i t,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with h'|h'
      · subst j; simpa using ht
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact ha _ h'
    have eq (j) (hj : j ∈ s) : v j (Function.update a i t j) = v j (a j) := by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [sum_insert hi,Function.update_self,sum_congr rfl eq]
    rw [add_right_comm b] at he
    rw [add_right_comm b (∑ j ∈ s, v j (a j))] at he
    simp only [add_assoc] at h he
    linarith

private theorem compress_energy [Nonempty T] {Y : Type} [Fintype Y]
    (v : I → T → Y → ℚ) (D : ℕ) (hd : Fintype.card Y ≤ D) (e : X → Y)
    (b : X → ℚ) (k : ℕ) (h : ∀ i t, energy (fun x => v i t (e x)) ≤ k) :
    ∃ a : I → T, energy (b + ∑ i, fun x => v i (a i) (e x)) ≤
        energy (b + ∑ i, fun x => (∑ t, v i t (e x))/Fintype.card T) + D * (k:ℚ) ∧
      ∀ y, (∀ i t, -1 ≤ v i t y ∧ v i t y ≤ 0) →
        ∑ i, v i (a i) y ≤ (∑ i, ∑ t, v i t y)/Fintype.card T + D := by
  obtain ⟨w,hw,hs,hc,he⟩ := compress v
  obtain ⟨a,ha,ht⟩ := choose_all (fun i t x => v i t (e x)) w hw hs k h univ b
  have bound : ∑ i, (((univ.filter fun t => 0 < w i t).card:ℚ) - 1) ≤ (D:ℚ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,← Nat.cast_sum,
      sub_le_iff_le_add,add_comm]
    exact_mod_cast hc.trans (Nat.add_le_add_left hd _)
  refine ⟨a,?_,?_⟩
  · have eq : (∑ i, ∑ t, w i t • fun x => v i t (e x)) =
        ∑ i, fun x => (∑ t, v i t (e x))/Fintype.card T := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,← sum_div]
    rw [eq,← sum_mul] at ht
    exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (by positivity)))
  · intro y hy
    have hl := sum_le_sum (s := univ) (fun i hi =>
      round_one (w i) (fun t => v i t y) (a i) (hw i) (hs i) (ha i hi) (-1) 0 (hy i))
    simp only [sum_add_distrib,he,sub_neg_eq_add,zero_add,mul_one] at hl
    exact hl.trans (add_le_add le_rfl bound)

end Increments

section Blocks

variable [DecidableEq R]
private def equalSides (p : R → Bool) (s : Finset R) (k : ℕ) :=
  ∀ b, (s.filter (fun x => p x = b)).card = k

private def average (p : R → Bool) (s : Finset R) (k : ℕ) : QFlow R :=
  fun e => if e.1 ∈ s ∧ e.2 ∈ s ∧ p e.1 ≠ p e.2 then (vec p e.1:ℚ) / k else 0

private def validOn (p : R → Bool) (s : Finset R) (f : R → R) :=
  ∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ p (f x) = !(p x)

variable {p : R → Bool} {s u : Finset R} {k : ℕ} {f : R → R}

omit [DecidableEq R] in
private theorem side_sum (h : equalSides p s k) : ∑ x ∈ s, vec p x = 0 := by
  have t := h true
  have r := h false
  unfold vec sgn
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  simp only [Bool.not_eq_true,t,r]
  ring

private theorem skew_average (p : R → Bool) (s : Finset R) (k : ℕ) (x y : R) :
    average p s k (y,x) = -average p s k (x,y) := by
  simp only [average,vec]
  cases p x <;> cases p y <;>
    simp [sgn,neg_div,neg_ite,and_comm]

private theorem skew_on (h : validOn p s f) (x y : R) :
    restrictNet p f s y x = -restrictNet p f s x y := by
  have iff : (y ∈ s ∧ f y = x) ↔ x ∈ s ∧ f x = y := by
    constructor
    · rintro ⟨hy,rfl⟩
      exact ⟨(h y hy).1,(h y hy).2.1⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨(h x hx).1,(h x hx).2.1⟩
  by_cases ex : x ∈ s ∧ f x = y
  · obtain ⟨hx,rfl⟩ := ex
    simp [restrictNet,net,hx,(h x hx).1,(h x hx).2.1,vec,(h x hx).2.2,sgn_neg]
  · simp only [restrictNet,net,← ite_and,if_neg ex,if_neg (iff.not.mpr ex),neg_zero]

omit [DecidableEq R] in
private theorem cut_size (h : equalSides p s k) : s.card = k+k := by
  have ht := card_filter_add_card_filter_not (s := s) (fun x => p x = true)
  simp only [Bool.not_eq_true] at ht
  rw [h true,h false] at ht
  exact ht.symm

private theorem tiny (h : equalSides p s k) (hl : k ≤ 1) :
    ∃ v, patch p s v ∧ rat v = average p s k := by
  obtain ⟨v,⟨f,hf,he⟩⟩ := patch_exists (side_sum h)
  refine ⟨v,⟨f,hf,he⟩,?_⟩
  funext e
  rcases e with ⟨x,y⟩
  have t : x ∈ s ∧ f x = y ↔ x ∈ s ∧ y ∈ s ∧ p x ≠ p y := by
    constructor
    · rintro ⟨hx,rfl⟩
      exact ⟨hx,(hf _ hx).1,by rw [(hf _ hx).2.2];simp⟩
    · rintro ⟨hx,hy,hn⟩
      exact ⟨hx,card_le_one.mp ((h (p y)).le.trans hl) _
        (mem_filter.mpr ⟨(hf _ hx).1,((hf _ hx).2.2).trans
          (Bool.eq_not_iff.mpr (Ne.symm hn)).symm⟩) _
        (mem_filter.mpr ⟨hy,rfl⟩)⟩
  simp only [rat,← he,net,← ite_and,average,t,Int.cast_ite,Int.cast_zero]
  by_cases ht : x ∈ s ∧ y ∈ s ∧ p x ≠ p y
  · have h1 := card_pos.mpr ⟨x,ht.1⟩
    rw [cut_size h] at h1
    simp [show k = 1 by omega]
  · simp [ht]

variable [Fintype R]

private theorem avg_small (h : equalSides p s k) : energy (average p s k) ≤ 2 := by
  have entry (x y : R) : (average p s k (x,y))^2 =
      if x ∈ s then (if y ∈ s ∧ p y = !(p x) then (1:ℚ)/(k:ℚ)^2 else 0) else 0 := by
    simp only [average,vec]
    cases p x <;> cases p y <;> by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
      simp [hx,hy,sgn,div_pow]
  unfold energy
  rw [Fintype.sum_prod_type]
  have row (x) : ∑ y, (average p s k (x,y))^2 =
      if x ∈ s then (k:ℚ) * (1/(k:ℚ)^2) else 0 := by
    simp only [entry]
    by_cases hx : x ∈ s
    · simp only [if_pos hx,← sum_filter,filter_and,filter_mem_eq_inter,univ_inter]
      have e : s ∩ univ.filter (fun y => p y = !(p x)) =
          s.filter (fun y => p y = !(p x)) := by ext; simp
      rw [e,sum_const,h,nsmul_eq_mul]
    simp [hx]
  rw [sum_congr rfl (fun x _ => row x),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,cut_size h]
  by_cases hk : k = 0
  · simp [hk]
  push_cast
  field_simp
  nlinarith

private theorem exact_energy (_h : validOn p s f) :
    energy (rat (restrictNet p f s)) = s.card := by
  unfold energy
  rw [Fintype.sum_prod_type]
  have row (x) : ∑ y, (rat (restrictNet p f s) (x,y))^2 = if x ∈ s then 1 else 0 := by
    by_cases hx : x ∈ s
    · rw [sum_eq_single_of_mem (f x) (mem_univ _)]
      · cases ex : p x <;> simp [rat,restrictNet,hx,net,vec,sgn,ex]
      · intro y _ ne; simp [rat,restrictNet,net,Ne.symm ne]
    · simp [rat,restrictNet,hx]
  simp only [sum_congr rfl (fun x _ => row x),sum_boole,filter_mem_eq_inter,univ_inter]

end Blocks

section RandomHalf

variable [DecidableEq R] {p : R → Bool} {s : Finset R} {f : R → R} {k : ℕ}

private def half (p : R → Bool) (s : Finset R) (f : R → R) (U : Finset R) :=
  s.filter fun x => (if p x then x else f x) ∈ U

private theorem half_closed (h : validOn p s f) (U : Finset R) : validOn p (half p s f U) f := by
  intro x hx
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  obtain ⟨hm,hi,hp⟩ := h _ hs
  refine ⟨mem_filter.mpr ⟨hm,?_⟩,hi,hp⟩
  rw [hp,hi]
  cases e : p x <;> simpa [e] using he

omit [DecidableEq R] in
private theorem matching_sides (h : validOn p s f) (hc : (s.filter fun x => p x = true).card = k) :
    equalSides p s k := by
  rintro (_|_)
  · rw [← hc]
    refine card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(h _ m).1, by rw [(h _ m).2.2,e]; rfl⟩
    · intro x hx y hy he
      have h1 := (h _ (mem_filter.mp hx).1).2.1
      rw [he,(h _ (mem_filter.mp hy).1).2.1] at h1
      exact h1.symm
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact ⟨f x,mem_filter.mpr ⟨(h _ m).1,by rw [(h _ m).2.2,e];rfl⟩,(h _ m).2.1⟩
  exact hc

private theorem half_sides (h : validOn p s f) (U : Finset R) :
    equalSides p (half p s f U) ((s.filter fun x => p x = true) ∩ U).card := by
  apply matching_sides (half_closed h U)
  congr 1
  ext x
  cases e : p x <;> simp [half,e]

private theorem halves (h : validOn p s f) {U V : Finset R} (hd : Disjoint U V)
    (he : U ∪ V = s.filter (fun x => p x = true)) :
    Disjoint (half p s f U) (half p s f V) ∧ half p s f U ∪ half p s f V = s := by
  constructor
  · exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (mem_filter.mp hx).2
      (mem_filter.mp hy).2
  unfold half
  rw [← filter_or]
  apply filter_true_of_mem
  intro x hx
  apply mem_union.mp
  rw [he]
  obtain ⟨m,_,e⟩ := h _ hx
  cases g : p x <;> simp [g,m,hx,e]

private def completeOn {T : Type} [Fintype T] (p : R → Bool) (s : Finset R)
    (g : T → R → R) : Prop :=
  (∀ t, validOn p s (g t)) ∧
  ∀ x ∈ s, ∀ y ∈ s, p x ≠ p y → (univ.filter fun t => g t x = y).card = 1

private theorem rotation_complete [Fintype R] [NeZero k] (g : Fin k → R → R)
    (hg : ∀ t, across p (g t))
    (he : ∀ x y, ∑ t, net p (g t) x y =
      (if p x then 1 else 0) - (if p y then 1 else 0)) :
    completeOn p univ g := by
  refine ⟨fun t x _ => ⟨mem_univ _,hg t x⟩,?_⟩
  intro x _ y _ hn
  have hh := he x y
  simp only [net,← sum_filter,sum_const,nsmul_eq_mul] at hh
  unfold vec sgn at hh
  revert hh hn
  cases p x <;> cases p y <;> simp

variable {T : Type} [Fintype T] {g : T → R → R}

private theorem size_half (h : completeOn p s g) (U : Finset R)
    (y : R) (hy : y ∈ s) (hp : p y = false) :
    (univ.filter (fun t => y ∈ half p s (g t) U)).card =
      ((s.filter (fun x => p x = true)) ∩ U).card := by
  refine card_bij (fun t _ => g t y) ?_ ?_ ?_
  · intro t ht
    have hh := h.1 t y hy
    have hu := (mem_filter.mp (mem_filter.mp ht).2).2
    simp only [hp,Bool.false_eq_true,if_false] at hu
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hh.1,by rw [hh.2.2,hp]; rfl⟩,hu⟩
  · intro a _ b _ e
    obtain ⟨hm,_,hh⟩ := h.1 b y hy
    have ne : p y ≠ p (g b y) := by rw [hh];simp
    exact card_le_one.mp (h.2 y hy (g b y) hm ne).le a
      (mem_filter.mpr ⟨mem_univ _,e⟩) b (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  · intro x hx
    obtain ⟨hm,hu⟩ := mem_inter.mp hx
    obtain ⟨hs,he⟩ := mem_filter.mp hm
    have hc := h.2 y hy x hs (by rw [hp,he];decide)
    obtain ⟨t,ht⟩ := card_pos.mp (by rw [hc];decide :
      0 < (univ.filter (fun t => g t y = x)).card)
    have eq := (mem_filter.mp ht).2
    exact ⟨t,by simp [half,hy,hp,eq,hu],eq⟩


private theorem half_average (h : completeOn p s g) (U : Finset R) :
    let r := ((s.filter fun x => p x = true) ∩ U).card
    ∑ t, average p (half p s (g t) U) r =
      ∑ t, rat (restrictNet p (g t) (half p s (g t) U)) := by
  intro r
  let V := fun t => half p s (g t) U
  let F := ∑ t, average p (V t) r
  let G := ∑ t, rat (restrictNet p (g t) (V t))
  have sf (x y) : F (y,x) = -F (x,y) := by
    simp only [F,Finset.sum_apply,← sum_neg_distrib]
    exact sum_congr rfl fun _ _ => skew_average _ _ _ _ _
  have sg (x y) : G (y,x) = -G (x,y) := by
    simp only [G,Finset.sum_apply,← sum_neg_distrib,rat]
    exact sum_congr rfl fun t _ => by rw [skew_on (half_closed (h.1 t) U) x y,Int.cast_neg]
  have pos (x y) (hx : p x = true) (hy : p y = false) : F (x,y) = G (x,y) := by
    by_cases xs : x ∈ s ∧ x ∈ U
    case neg =>
      have ex (t) : x ∉ V t := by simpa [V,half,hx] using xs
      simp [F,G,Finset.sum_apply,rat,restrictNet,average,ex]
    have ex (t) : x ∈ V t := by simp [V,half,hx,xs.1,xs.2]
    by_cases ys : y ∈ s
    case neg =>
      have ey (t) : y ∉ V t := fun e => ys (mem_filter.mp e).1
      have ne (t) : g t x ≠ y := fun e => ys (e ▸ (h.1 t x xs.1).1)
      simp [F,G,Finset.sum_apply,rat,restrictNet,average,ey,net,ne]
    have er : 0 < r := card_pos.mpr ⟨x,mem_inter.mpr
      ⟨mem_filter.mpr ⟨xs.1,hx⟩,xs.2⟩⟩
    have h1 := h.2 x xs.1 y ys (by simp [hx,hy])
    have h2 : (univ.filter fun t => y ∈ V t).card = r := size_half h U _ ys hy
    simp only [F,G,Finset.sum_apply,average,rat,restrictNet,net,ex,vec,hx,hy,sgn,↓reduceIte,
      ne_eq,Bool.true_eq_false,not_false_eq_true,and_true,true_and, Int.cast_ite,
      Int.cast_one, Int.cast_zero,← sum_filter,sum_const,nsmul_eq_mul,h1,h2,Nat.cast_one]
    field_simp
  funext z
  rcases z with ⟨x,y⟩
  change F (x,y) = G (x,y)
  by_cases e : p x = p y
  · simp only [F,G,Finset.sum_apply]
    apply sum_congr rfl
    intro t _
    have n (m : x ∈ V t) : g t x ≠ y := by
      intro he
      have h0 := (half_closed (h.1 t) U x m).2.2
      rw [he,← e] at h0
      simp at h0
    by_cases m : x ∈ V t
    · simp [rat,average,restrictNet,net,e,n m]
    · simp [rat,average,restrictNet,m]
  cases hx : p x <;> cases hy : p y
  · exact (e (hx.trans hy.symm)).elim
  · rw [sf,sg,pos y x hy hx]
  · exact pos x y hx hy
  exact (e (hx.trans hy.symm)).elim

private theorem full_average (h : completeOn p s g) (hc : Fintype.card T = k) (z : R × R) :
    (∑ t, rat (restrictNet p (g t) s) z)/(Fintype.card T:ℚ) = average p s k z := by
  rcases z with ⟨x,y⟩
  by_cases hx : x ∈ s
  · by_cases he : y ∈ s ∧ p x ≠ p y
    · have hh := h.2 x hx y he.1 he.2
      simp only [rat,restrictNet,net,if_true,average,hx,true_and,if_pos he,Int.cast_ite,
        Int.cast_zero,← sum_filter,sum_const,nsmul_eq_mul,hh,hc,Nat.cast_one,one_mul]
    · have hn (t) : g t x ≠ y := by
        intro e
        subst y
        exact he ⟨(h.1 t _ hx).1,by rw [(h.1 t x hx).2.2]; simp⟩
      simp [rat,restrictNet,net,average,hx,he,hn]
  · simp [rat,restrictNet,average,hx]

end RandomHalf

section Families

variable [DecidableEq R] {p : R → Bool} {s : Finset R} {k : ℕ}

private theorem on_rotations [NeZero k] (h : equalSides p s k) :
    ∃ g : Fin k → R → R, completeOn p s g := by
  let q := fun x : s => p x.val
  have hq : valid q := by
    have hh := side_sum h
    rw [sum_subtype s (p := fun x => x ∈ s) (fun x => Iff.rfl)] at hh
    exact hh
  obtain ⟨f,hf⟩ := exists_across hq
  have hc : (univ.filter fun x => q x = true).card = k := by
    have t := (valid_iff q).mp hq
    rw [Fintype.card_coe,cut_size h] at t
    omega
  obtain ⟨g,_,hg,he⟩ := rotate_cut hf hc
  have hh := rotation_complete g hg he
  let u := fun i x => if hx : x ∈ s then (g i ⟨x,hx⟩).val else x
  have eq (i x) (hx : x ∈ s) : u i x = (g i ⟨x,hx⟩).val := dif_pos hx
  refine ⟨u,?_,?_⟩
  · intro t x hx
    rw [eq t x hx,eq t _ (g t ⟨x,hx⟩).property,Subtype.coe_eta,(hg _ _).1]
    exact ⟨(g t ⟨x,hx⟩).property,rfl,(hg _ _).2⟩
  · intro x hx y hy hn
    have t := hh.2 ⟨x,hx⟩ (mem_univ _) ⟨y,hy⟩ (mem_univ _) hn
    rw [← t]
    congr 1
    apply filter_congr
    intro i _
    rw [eq i x hx]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

private structure Block (R : Type) where
  sign : R → Bool
  cells : Finset R
  size : ℕ
  ok : equalSides sign cells size

private def mean (b : Block R) := average b.sign b.cells b.size
private def actual (b : Block R) : Set (Flow R) := {v | patch b.sign b.cells v}

private theorem disjoint_energy [Fintype R] {v w : QFlow R} {s t : Finset R}
    (hd : Disjoint s t) (hv : ∀ z, z.1 ∉ s → v z = 0) (hw : ∀ z, z.1 ∉ t → w z = 0) :
    energy (v+w) = energy v + energy w := by
  unfold energy
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro z _
  rw [Pi.add_apply]
  by_cases h : z.1 ∈ s
  · simp [hw _ (disjoint_left.mp hd h)]
  simp [hv _ h]

private theorem join_blocks (p : R → Bool) {s t : Finset R}
    {a b : ℕ} (hs : equalSides p s a) (ht : equalSides p t b)
    (hd : Disjoint s t) : actual (R := R) ⟨p,s,a,hs⟩ + actual ⟨p,t,b,ht⟩ ⊆
        {v | patch p (s ∪ t) v} := by
  intro v hv
  obtain ⟨u,hu,w,hw,rfl⟩ := Set.mem_add.mp hv
  exact patch_join hu hw hd

private theorem half_expect {T : Type} [Fintype T] {g : T → R → R}
    (h : completeOn p s g) (hc : Fintype.card T = k)
    (U V : Finset R) (hd : Disjoint U V) (he : U ∪ V = s.filter (fun x => p x = true))
    (z : R × R) :
    (∑ t, (average p (half p s (g t) U) U.card z +
      average p (half p s (g t) V) V.card z))/(Fintype.card T:ℚ) = average p s k z := by
  have h1 := congrFun (half_average h U) z
  have h2 := congrFun (half_average h V) z
  have hu : U ⊆ s.filter (fun x => p x = true) := by rw [← he]; exact subset_union_left
  have hv : V ⊆ s.filter (fun x => p x = true) := by rw [← he]; exact subset_union_right
  rw [inter_eq_right.mpr hu,Finset.sum_apply,Finset.sum_apply] at h1
  rw [inter_eq_right.mpr hv,Finset.sum_apply,Finset.sum_apply] at h2
  rw [sum_add_distrib,h1,h2,← sum_add_distrib,← full_average h hc]
  congr 1
  refine sum_congr rfl ?_
  intro t _
  obtain ⟨hdis,heq⟩ := halves (h.1 t) hd he
  have hh := restrict_union hdis p (g t)
  rw [heq] at hh
  rw [hh,rat_add,Pi.add_apply]


private theorem subdivide [Fintype R] (D : Block R) (l : ℕ) (hl : D.size ≤ 2*l) :
    ∃ U V : Fin (max D.size 1) → Block R,
      (∀ t, (U t).size ≤ l ∧ (V t).size ≤ l) ∧
      (∀ t, actual (U t) + actual (V t) ⊆ actual D) ∧
      (∀ t, energy (mean (U t) + mean (V t)) ≤ 4) ∧
      ∀ z, (∑ t, (mean (U t) + mean (V t)) z)/(Fintype.card (Fin (max D.size 1)):ℚ) =
        mean D z := by
  rcases D with ⟨p,s,k,hk⟩
  dsimp only at hl ⊢
  by_cases hz : k = 0
  · subst k
    have hs : s = ∅ := card_eq_zero.mp (by rw [cut_size hk])
    subst s
    let b : Block R := ⟨p,∅,0,hk⟩
    refine ⟨fun _ => b,fun _ => b,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,?_,?_,?_⟩
    · intro t
      have h := join_blocks p hk hk (by simp)
      rw [empty_union] at h
      exact h
    · intro t
      simp [b,energy,mean,average]
    · intro z
      simp [b,mean,average]
  have hpos : 1 ≤ k := by omega
  rw [max_eq_left hpos]
  have : NeZero k := ⟨hz⟩
  obtain ⟨g,hg⟩ := on_rotations hk
  let A := s.filter fun x => p x = true
  obtain ⟨u,hu,eu⟩ := exists_subset_card_eq (s := A) (n := k/2) (by
    unfold A; rw [hk true]; omega)
  let v := A \ u
  have hv : v ⊆ A := sdiff_subset
  have ev : v.card = k - k/2 := by rw [show v = A \ u from rfl,card_sdiff_of_subset hu,
    eu,show A.card = k from hk true]
  have hm (B : Finset R) (hB : B ⊆ A) (t) :
      equalSides p (half p s (g t) B) B.card := by
    have he := half_sides (hg.1 t) B
    rw [inter_eq_right.mpr hB] at he
    exact he
  let U := fun t => (⟨p,half p s (g t) u,u.card,hm u hu t⟩ : Block R)
  let V := fun t => (⟨p,half p s (g t) v,v.card,hm v hv t⟩ : Block R)
  have eq : u ∪ v = A := union_sdiff_of_subset hu
  have hd : Disjoint u v := disjoint_sdiff
  refine ⟨U,V,fun _ => show u.card ≤ l ∧ v.card ≤ l by omega,?_,?_,?_⟩
  · intro t
    obtain ⟨h0,h1⟩ := halves (hg.1 t) hd eq
    have hs := join_blocks p (hm u hu t) (hm v hv t) h0
    rw [h1] at hs
    exact hs
  · intro t
    have h0 := (halves (hg.1 t) hd eq).1
    rw [disjoint_energy h0 (by intro z hz; simp [U,mean,average,hz])
      (by intro z hz; simp [V,mean,average,hz])]
    exact le_trans (add_le_add (avg_small (hm u hu t)) (avg_small (hm v hv t))) (by norm_num)
  · exact half_expect hg (Fintype.card_fin _) u v hd eq

end Families

section Rounding

private theorem average_proj {T : I → Type} [Fintype I] [DecidableEq I] [∀ i, Fintype (T i)]
    [∀ i, Nonempty (T i)] (i : I) (v : T i → ℚ) :
    (∑ t : ∀ j, T j, v (t i))/(Fintype.card (∀ j, T j):ℚ) =
      (∑ x, v x)/(Fintype.card (T i):ℚ) := by
  classical
  let e := Equiv.piSplitAt i T
  have eq : ∑ t : ∀ j, T j, v (t i) =
      ∑ x : T i × ((j : {j // j ≠ i}) → T j.val), v x.1 :=
    Fintype.sum_equiv e _ _ (by intros; rfl)
  rw [eq,Fintype.card_congr e,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  have ht : 0 < (Fintype.card ((j : {j // j ≠ i}) → T j.val):ℚ) := by positivity
  field_simp

private theorem refine_simultaneously [Fintype R] [DecidableEq R] (d : ℕ) :
    ∀ {J : Type} [Fintype J] (b : J → Block R), (∀ i, (b i).size ≤ 2^d) →
      ∀ g : QFlow R, ∃ F ∈ ∑ i, actual (b i), energy (g + rat F) ≤
        energy (g + ∑ i, mean (b i)) + d*(4*(Fintype.card R:ℚ)^2) := by
  classical
  induction d with
  | zero =>
    intro J inst b hl g
    choose v hv he using fun i => tiny (b i).ok (hl i)
    have h : (∑ i, v i) ∈ ∑ i, actual (b i) := (Set.mem_fintype_sum _ _).mpr ⟨v,hv,rfl⟩
    refine ⟨_,h,?_⟩
    have e (i) : rat (v i) = mean (b i) := he i
    simp [rat_sum,e]
  | succ d ih =>
    intro J inst b hl g
    choose U V hs hi hv hu using fun i => subdivide (b i) (2^d) (by
      rw [← pow_succ']; exact hl i)
    let T := fun i => Fin (max (b i).size 1)
    have : ∀ i, Nonempty (T i) := fun i => ⟨⟨0,by omega⟩⟩
    let opts := fun (i : J) (t : ∀ j, T j) => mean (U i (t i)) + mean (V i (t i))
    have ee (i z) :
        (∑ t : ∀ j, T j, opts i t z)/(Fintype.card (∀ j, T j) : ℚ) = mean (b i) z :=
      (average_proj (T := T) i (fun x => (mean (U i x) + mean (V i x)) z)).trans (hu i z)
    obtain ⟨a,ha,_⟩ := compress_energy opts (Fintype.card (R × R)) le_rfl id g 4
      (fun i t => by simpa only [id,Nat.cast_ofNat] using hv i (t i))
    let c := fun z : J ⊕ J => Sum.elim (fun i => U i (a i i)) (fun i => V i (a i i)) z
    have hsize (z) : (c z).size ≤ 2^d := by
      cases z with
      | inl i => exact (hs i _).1
      | inr i => exact (hs i _).2
    obtain ⟨F,hF,hE⟩ := ih c hsize g
    have sub : (∑ z, actual (c z)) ⊆ ∑ i, actual (b i) := by
      rw [Fintype.sum_sum_type,← sum_add_distrib]
      intro v hm
      obtain ⟨u,h1,h2⟩ := (Set.mem_fintype_sum _ _).mp hm
      exact (Set.mem_fintype_sum _ _).mpr ⟨u,fun i => hi i _ (h1 i),h2⟩
    refine ⟨F,sub hF,?_⟩
    rw [Fintype.sum_sum_type,← sum_add_distrib] at hE
    simp only [id,ee,Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat] at ha
    have ec : energy (g + ∑ i, (mean (c (.inl i)) + mean (c (.inr i)))) ≤
        energy (g + ∑ i, mean (b i)) + (Fintype.card R:ℚ)*Fintype.card R*4 := ha
    push_cast
    linarith only [hE,ec]

end Rounding

/-! ### Fixing only the two reserved transitions -/

section SeedPatch

variable [DecidableEq R] {p P : R → Bool} {s t : Finset R}

private theorem extend_on [Fintype R] (hp : valid p) {v : Flow R} (h : patch p s v) :
    ∃ f, across p f ∧ validOn p s f ∧ restrictNet p f s = v := by
  have eq := sum_add_sum_compl s (vec p)
  rw [patch_zero h,zero_add,show ∑ x, vec p x = 0 from hp] at eq
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨_,g,hg,_⟩ := patch_exists eq
  let F := fun x => if x ∈ s then f x else g x
  have localF : validOn p s F := by
    intro x hx
    obtain ⟨m,u,w⟩ := hf _ hx
    simp [F,hx,m,u,w]
  refine ⟨F,?_,localF,?_⟩
  · intro x
    by_cases hx : x ∈ s
    · exact (localF x hx).2
    obtain ⟨m,u,w⟩ := hg x (mem_compl.mpr hx)
    simp [F,hx,mem_compl.mp m,u,w]
  funext x y
  by_cases hx : x ∈ s <;> simp [restrictNet,← he,net,F,hx]

private theorem reserve_patch {a b x y : R} (pa : p a = true) (pb : p b = false)
    (px : p x = true) (py : p y = false) (ne : x ≠ a) (ne' : y ≠ b)
    (u : Bool) (h1 : P a = u) (h2 : P b = !u) (h3 : P x = u) (h4 : P y = !u)
    (b' : Bool) :
    ∃ (s : Finset R) (v : Flow R), s.card ≤ 4 ∧ (∑ z ∈ s, vec P z) = 0 ∧
      internal P v = 0 ∧ patch p s v ∧
      patch p s (v + if b' then square a b x y else -square a b x y) := by
  let S : Finset R := {x,y,a,b}
  have le := patch2 px py pa pb ⟨ne,ne'⟩
  have ri := patch2 px pb pa py ⟨ne,Ne.symm ne'⟩
  have e : ({x,b,a,y} : Finset R) = S := by
    ext; simp only [S,mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl
  rw [e] at ri
  have n1 : x ≠ y := by intro h; rw [h,py] at px; contradiction
  have n2 : x ≠ b := by intro h; rw [h,pb] at px; contradiction
  have n3 : y ≠ a := by intro h; rw [h,pa] at py; contradiction
  have n4 : a ≠ b := by intro h; rw [h,pb] at pa; contradiction
  have cap : S.card ≤ 4 := by simp [S,n1,n2,n3,n4,ne,ne']
  have bal : ∑ z ∈ S, vec P z = 0 := by
    rw [sum_insert (by simp [n1,n2,ne]),sum_insert (by simp [n3,ne']),sum_pair n4]
    simp only [vec,h1,h2,h3,h4,sgn_neg]
    abel
  cases b'
  · refine ⟨_,_,cap,bal,?_,le,?_⟩
    · simp [arc_support,h1,h2,h3,h4]
    · simp only [Bool.false_eq_true,if_false,square]
      convert ri using 1; abel
  · refine ⟨_,_,cap,bal,?_,ri,?_⟩
    · simp [arc_support,h1,h2,h3,h4]
    · simp only [if_true,square]
      convert le using 1; abel

private theorem prescribed {a b : R} (ha : P a = true) (hb : P b = false)
    {t : Tag R} (h : needed P a b t) (hs : supports p a b t) :
    ∃ (s : Finset R) (v : Flow R), s.card ≤ 4 ∧ (∑ z ∈ s, vec P z) = 0 ∧
      internal P v = 0 ∧ patch p s v ∧ patch p s (v + action a b t) := by
  rcases t with ⟨x,y,t⟩
  obtain ⟨hx,hy,ne1,ne2⟩ := h
  obtain ⟨hne,px,py⟩ := hs
  change P x = true at hx
  change P y = false at hy
  change p x = p a at px
  change p y = p b at py
  cases e : p a
  · have hq : p b = true := by revert hne; rw [e]; cases p b <;> decide
    have ht := reserve_patch hq e (py.trans hq) (px.trans e) ne2 ne1 false hb ha hy hx (!t)
    cases t <;> simpa [action,opposite_square a b x y] using ht
  · have hq : p b = false := by revert hne; rw [e]; cases p b <;> decide
    exact reserve_patch e hq (px.trans e) (py.trans hq) ne1 ne2 true ha hb hx hy t

variable [Fintype R]

private theorem anchored_part {a b : R} {H : Multiset (Tag R)}
    (hp : valid p) (hP : valid P) (hd : Disjoint s t) (hu : s ∪ t = univ)
    (h0 : ∑ z ∈ s, vec P z = 0) {u v : Flow R} (hi : internal P u = 0)
    (hs : ∀ U ≤ H, patch p s (u + addUp (action a b) U)) (ht : patch p t v) :
    flexible P a b (choices p) (u+v) H := by
  have hbal : ∑ z ∈ t, vec P z = 0 := by
    have he := sum_union (f := vec P) hd
    rwa [hu,h0,zero_add,show (∑ z, vec P z) = 0 from hP,eq_comm] at he
  obtain ⟨f,hf,hf',he⟩ := extend_on hp ht
  obtain ⟨D,hg,hi',hD⟩ := split_matching hf (fun z hz => (hf' z hz).1) hbal
  rw [he] at hi' hD
  refine ⟨D,hg,by rw [internal_add,hi,zero_add,hi'],?_⟩
  intro Z hz U hU
  have h := patch_join (hs _ hU) (hD _ hz) hd
  rw [hu] at h
  convert patch_finish h using 1
  abel


private theorem sub_seed {a b : R} {k : ℕ} [NeZero k] (hp : valid p)
    (ha : P a = true) (hb : P b = false) (u : Option (Tag R))
    (hu : ∀ d, u = some d → needed P a b d ∧ supports p a b d) :
    ∃ (s : Finset R) (f : R → R), across p f ∧ validOn p s f ∧ s.card ≤ 4 ∧
      (∑ z ∈ s, vec P z) = 0 ∧ internal P (restrictNet p f s) = 0 ∧
      ∀ U ≤ prize u (0:Fin k), patch p s (restrictNet p f s + addUp (action a b) U) := by
  cases u with
  | none =>
    obtain ⟨f,hf⟩ := exists_across hp
    refine ⟨∅,f,hf,by simp [validOn],by simp,by simp,?_,?_⟩
    · ext; simp [internal,restrictNet]
    intro U hU
    have hz : restrictNet p f ∅ = 0 := by ext; simp [restrictNet]
    rw [Multiset.le_zero.mp hU,addUp_zero,add_zero,hz]
    exact patch_empty _
  | some t =>
    obtain ⟨s,v,hs,he,hi,hv,ht⟩ := prescribed ha hb (hu t rfl).1 (hu t rfl).2
    obtain ⟨f,hf,h0,h1⟩ := extend_on hp hv
    refine ⟨s,f,hf,h0,hs,he,by rwa [h1],?_⟩
    intro U hU
    rw [prize,if_pos rfl] at hU
    rw [h1]
    rcases Multiset.le_singleton.mp hU with rfl|rfl
    · rwa [addUp_zero,add_zero]
    simpa [addUp] using ht

private theorem start_block {a b : R} {k : ℕ} [NeZero k] (hc : Fintype.card R = 2*k)
    (hp : valid p) (hP : valid P) (ha : P a = true) (hb : P b = false)
    (u : Option (Tag R)) (hu : ∀ d, u = some d → needed P a b d ∧ supports p a b d) :
    ∃ (v : Fin k → Flow R) (D : Fin k → Block R),
      (∀ t, (D t).size ≤ k) ∧
      (∀ t, ∀ w ∈ actual (D t), flexible P a b (choices p) (v t+w) (prize u t)) ∧
      (∀ t, energy (rat (v t) + mean (D t)) ≤ 6) ∧
      ∀ z, ∑ t, (rat (v t) + mean (D t)) z =
        (if p z.1 then (1:ℚ) else 0) - (if p z.2 then 1 else 0) := by
  obtain ⟨s,f,hf,hc',cap,bal,hi,hactive⟩ := sub_seed (k := k) hp ha hb u hu
  obtain ⟨g,hg0,hg,he⟩ := rotate_cut hf (half_card hp hc true)
  have h := rotation_complete g hg he
  let X := univ.filter (fun x => p x = true)
  let U := s.filter (fun x => p x = true)
  let V := X \ U
  have sub : U ⊆ X := filter_subset_filter _ (subset_univ _)
  have sub' : V ⊆ X := sdiff_subset
  have eq : U ∪ V = X := union_sdiff_of_subset sub
  let A := fun t => half p univ (g t) U
  let B := fun t => half p univ (g t) V
  have ha' (t) : equalSides p (A t) U.card := by
    have e := half_sides (h.1 t) U
    rw [inter_eq_right.mpr sub] at e
    exact e
  have hb' (t) : equalSides p (B t) V.card := by
    have e := half_sides (h.1 t) V
    rw [inter_eq_right.mpr sub'] at e
    exact e
  have hh (t) : Disjoint (A t) (B t) ∧ A t ∪ B t = univ :=
    halves (h.1 t) disjoint_sdiff eq
  have a0 : A 0 = s := by
    ext x
    simp only [A,half,mem_filter,mem_univ,true_and,hg0,U]
    cases hx : p x
    · simp only [Bool.false_eq_true,if_false,(hf x).2,hx,Bool.not_false,and_true]
      exact ⟨fun he => (hf x).1 ▸ (hc' _ he).1, fun he => (hc' _ he).1⟩
    · simp [hx]
  let v := fun t => restrictNet p (g t) (A t)
  let D := fun t => (⟨p,B t,V.card,hb' t⟩ : Block R)
  refine ⟨v,D,fun _ => (card_le_card sub').trans (half_card hp hc true).le,?_,?_,?_⟩
  · intro t w hw
    by_cases ht : t = 0
    · subst t
      have h0 : v 0 = restrictNet p f s := by unfold v;rw [a0,hg0]
      apply anchored_part hp hP (hh 0).1 (hh 0).2 _ _ _ hw
      · rwa [a0]
      · rwa [h0]
      · rwa [a0,h0]
    have ht' : patch p (A t) (v t) := ⟨g t,half_closed (h.1 t) _,fun _ _ => rfl⟩
    have hv := patch_join ht' (show patch p (B t) w from hw) (hh t).1
    rw [(hh _).2] at hv
    obtain ⟨z,hz,ez⟩ := patch_finish hv
    rw [← ez,show prize u t = 0 by cases u <;> simp [prize,ht]]
    exact normal_flex hP hz
  · intro t
    rw [disjoint_energy (hh t).1 (by intro z hz; simp [v,rat,restrictNet,hz])
      (by intro z hz; simp [D,mean,average,hz])]
    have hv : energy (rat (v t)) = (A t).card := exact_energy (half_closed (h.1 t) U)
    have bound : (A t).card ≤ 4 := by rw [← a0,cut_size (ha' _)] at cap; rwa [cut_size (ha' _)]
    have hw : energy (mean (D t)) ≤ 2 := avg_small (hb' _)
    rw [hv]
    linarith only [hw,show ((A t).card:ℚ) ≤ 4 by exact_mod_cast bound]
  · intro z
    have hav : (∑ t, mean (D t)) = ∑ t, rat (restrictNet p (g t) (B t)) := by
      have e := half_average h V
      rw [inter_eq_right.mpr sub'] at e
      exact e
    rw [← Finset.sum_apply,sum_add_distrib,hav,← sum_add_distrib]
    have ht (t) : rat (v t) + rat (restrictNet p (g t) (B t)) = rat (net p (g t)) := by
      rw [← rat_add]
      have eh := restrict_union (hh t).1 p (g t)
      rw [(hh t).2] at eh
      unfold v
      rw [← eh]
      congr 1
      funext x y
      simp [restrictNet]
    rw [sum_congr rfl (fun t _ => ht t),Finset.sum_apply]
    simp only [rat,← Int.cast_sum,he,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero]

end SeedPatch

section Stage

variable [Fintype I] [Fintype R] [DecidableEq R] {k : ℕ} [NeZero k]
  {A : I → R → Bool} {P : R → Bool} {a b : R}

private theorem begin_level (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (ha : P a = true) (hb : P b = false)
    (hP : ∀ c, (univ.filter fun x => P x = c).card = k)
    (L : I → Option (Tag R)) (hl : ∀ i t, L i = some t → needed P a b t ∧ supports (A i) a b t)
    (q D : ℕ) (hD : Fintype.card R * Fintype.card R + 2*k*k ≤ D)
    (hstock : ∀ t, needed P a b t → k*q ≤ (univ.filter fun i => L i = some t).card) :
    ∃ (v : I → Flow R) (B : I → Block R) (Z : I → Multiset (Tag R)),
      (∀ i, (B i).size ≤ k) ∧
      (∀ i, ∀ w ∈ actual (B i), flexible P a b (choices (A i)) (v i + w) (Z i)) ∧
      energy ((∑ i, rat (v i)) + ∑ i, mean (B i)) ≤ D * (6:ℚ) ∧
      ∀ t, needed P a b t → q ≤ (∑ i, Z i).count t + D := by
  have hp : valid P := (valid_iff P).mpr (by rw [hP,hc])
  have hcol (i) : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  choose f H hsize hflex hcost htot using fun i =>
    start_block hc (hcol i) hp ha hb (L i) (hl i)
  let G := fun i t => rat (f i t) + mean (H i t)
  let Z := fun i => prize (k := k) (L i)
  let v := fun i t => Sum.elim (G i t)
    (fun y : {y // needed P a b y} => -((Z i t).count y.val : ℚ))
  have bound : Fintype.card (Stat P a b) ≤ D := by
    rw [Fintype.card_sum,Fintype.card_prod]
    exact le_trans (Nat.add_le_add_left (tag_card P a b hP) _) hD
  obtain ⟨α,hs,ht⟩ := compress_energy v D bound Sum.inl 0 6
    (fun i t => by rw [Nat.cast_ofNat]; exact hcost i t)
  refine ⟨fun i => f i (α i),fun i => H i (α i),fun i => Z i (α i),
    fun i => hsize i _,fun i => hflex i _,?_,?_⟩
  · have h0 : (∑ i, fun x => (∑ t, v i t (.inl x))/Fintype.card (Fin k)) = 0 := by
      funext x
      simp only [Finset.sum_apply,v,Sum.elim_inl,G,htot,← sum_div,sum_sub_distrib,
        sum_boole,Pi.zero_apply]
      have hA := (charge_iff A).mp hz x.1
      have hB := (charge_iff A).mp hz x.2
      rw [show (univ.filter (fun i => A i x.1 = true)).card =
        (univ.filter (fun i => A i x.2 = true)).card by omega]
      simp
    have g0 : energy (0 : QFlow R) = 0 := by simp [energy]
    rw [h0,zero_add,zero_add,g0,zero_add,Nat.cast_ofNat] at hs
    rw [← sum_add_distrib]
    exact hs
  intro t hn
  let u : {s : Tag R // needed P a b s} := ⟨t,hn⟩
  have score (i j) : (Z i j).count t =
      if j = 0 then (if L i = some t then 1 else 0) else 0 := by
    unfold Z
    cases e : L i <;> by_cases h : j = 0 <;> simp [h,prize,Multiset.count_singleton,eq_comm]
  have total : (∑ i, ∑ j, (Z i j).count t) = (univ.filter fun i => L i = some t).card := by
    simp only [score,Fintype.sum_ite_eq',sum_boole,Nat.cast_id]
  have hle (i j) : -1 ≤ v i j (.inr u) ∧ v i j (.inr u) ≤ 0 := by
    change -1 ≤ -((Z i j).count t : ℚ) ∧ -((Z i j).count t : ℚ) ≤ 0
    rw [score]; split_ifs <;> norm_num
  have hh := ht _ hle
  change (∑ i, -((Z i (α i)).count t : ℚ)) ≤
    (∑ i, ∑ j, -((Z i j).count t : ℚ)) / Fintype.card (Fin k) + D at hh
  simp only [sum_neg_distrib,← Nat.cast_sum,total,Fintype.card_fin,neg_div] at hh
  have hm : (q:ℚ) ≤ ((univ.filter fun i => L i = some t).card:ℚ)/k := by
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos k : (0:ℚ) < k),mul_comm]
    exact_mod_cast hstock t hn
  rw [Multiset.count_sum']
  have he : (q:ℚ) ≤ ((∑ i, (Z i (α i)).count t : ℕ) : ℚ) + D := by linarith
  exact_mod_cast he

private theorem multiscale (hc : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (ha : P a = true) (hb : P b = false)
    (hP : ∀ c, (univ.filter fun x => P x = c).card = k)
    (L : I → Option (Tag R)) (hl : ∀ i t, L i = some t → needed P a b t ∧ supports (A i) a b t)
    (q D d : ℕ) (hD : Fintype.card R * Fintype.card R + 2*k*k ≤ D) (hd : k ≤ 2^d)
    (hstock : ∀ t, needed P a b t → k*q ≤ (univ.filter fun i => L i = some t).card) :
    ∃ F B, flexible P a b (flows (tab A)) F B ∧
      energy (rat F) ≤ D * (6:ℚ) + d*(4*(Fintype.card R:ℚ)^2) ∧
      ∀ t, needed P a b t → q ≤ B.count t + D := by
  obtain ⟨v,H,Z,hs,hh,he,hz'⟩ := begin_level hc hg hz ha hb hP L hl q D hD hstock
  obtain ⟨G,hG,eg⟩ := refine_simultaneously d H (fun i => (hs i).trans hd) (∑ i, rat (v i))
  obtain ⟨w,hw,rfl⟩ := (Set.mem_fintype_sum _ _).mp hG
  refine ⟨(∑ i, v i)+(∑ i, w i),∑ i, Z i,?_,?_,hz'⟩
  · rw [show flows (tab A) = ∑ i, choices (A i) by
      rw [sum_eq_multiset_sum]; simp [flows,tab],← sum_add_distrib]
    exact flexible.sum (fun i => hh _ _ (hw i)) _
  · rw [rat_add,rat_sum v]
    exact eg.trans (add_le_add he le_rfl)

end Stage


/-! ### The multiscale width threshold -/

private theorem budget_log {m n k d M : ℕ}
    (hm : 12 ≤ m) (hk : m = 2*k) (hd : 3 ≤ d)
    (hM : M^2 * 4 ≤ m^3 * ((9+4*d)*m)) (hn : 4*m^12*d ≤ n^2) :
    2*m^3 * (3*M+k*M) ≤ n := by
  have h1 : M^2 * 4 ≤ 7*d*m^4 := by
    nlinarith only [hM,Nat.mul_le_mul_right (m^4) (show 9+4*d ≤ 7*d by omega)]
  have h2 : (m+6)^2*4 ≤ 9*m^2 := by
    have := Nat.pow_le_pow_left (show 2*(m+6) ≤ 3*m by omega) 2
    nlinarith only [this]
  have eq : 2*m^3 * (3*M+k*M) = m^3*(m+6)*M := by rw [hk]; ring
  rw [eq,← Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)]
  have hle := Nat.mul_le_mul_left (m^6) (Nat.mul_le_mul h1 h2)
  nlinarith only [hle,hn, Nat.zero_le (m^12*d)]

private theorem log_bound [Fintype R] [Nonempty R] [DecidableEq R]
    [Fintype I] [Nonempty I] {k : ℕ} (hm : 12 ≤ Fintype.card R)
    (hc : Fintype.card R = 2*k)
    (hn : 4*(Fintype.card R)^12 * Nat.log 2 (Fintype.card R) ≤ (Fintype.card I)^2)
    (A : I → R → Bool) (hg : good (tab A)) (hz : charge (tab A) = 0) :
    0 ∈ flows (tab A) := by
  let m := Fintype.card R
  let D := m*m + 2*k*k
  let d := Nat.log 2 m
  let K := (9+4*d)*m
  let M := Nat.sqrt (m^3 * K / 4)
  let q := 3*M + k*M
  have : NeZero k := ⟨by omega⟩
  have ed : 2*D = 3*m^2 := by unfold D m; rw [hc]; ring
  have hd : 3 ≤ d := Nat.le_log_of_pow_le (by decide) (show 2^3 ≤ m by unfold m;omega)
  have hk' : k ≤ 2^d := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ] at ht
    change m < 2^d * 2 at ht
    change m = 2*k at hc
    omega
  have ml : M^2 * 4 ≤ m^3*K := (Nat.le_div_iff_mul_le (by decide)).mp
    (Nat.le_sqrt'.mp (le_refl M))
  have Dle : D ≤ M := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    unfold K
    nlinarith only [congrArg (fun x => x^2) ed, Nat.zero_le (d*m^4)]
  obtain ⟨P,a,b,L,ha,hb,hP,hl,ht⟩ := scaled_reserve A hc hg q (budget_log hm hc hd ml hn)
  obtain ⟨F,B,hF,he,hb'⟩ := multiscale hc hg hz ha hb hP L hl q D d le_rfl hk' ht
  have hmem : F ∈ flows (tab A) := by
    obtain ⟨s,_,_,h⟩ := hF
    simpa using h 0 (Multiset.zero_le _) 0 (Multiset.zero_le _)
  have he' : energy (rat F) ≤ (K:ℚ)*Fintype.card R := by
    have ed' : 2*(D:ℚ) = 3*(m:ℚ)^2 := by exact_mod_cast ed
    unfold K
    push_cast
    change energy (rat F) ≤ D * (6:ℚ) + d*(4*(m:ℚ)^2) at he
    change _ ≤ (_ * (m:ℚ)) * (m:ℚ)
    nlinarith only [he,ed']
  have upper : mass F ≤ M := mass_square (conserved hz hmem).1 he'
  have point (x y : R) : F x y ≤ 2*(M:ℤ) := by
    have hl : (F x y).toNat ≤ mass F :=
      single_le_sum (f := fun e : R × R => (F e.1 e.2).toNat)
        (fun _ _ => Nat.zero_le _) (mem_univ (x,y))
    omega
  exact complete_flex ha hb hP hz hF upper point
    (fun t h => (hb' t h).trans (Nat.add_le_add_left Dle _)) le_rfl

end Width

/-- A second uniform bound from binary subdivision. The logarithm is
the floor of the base-two logarithm. No lower cutoff on m is needed. -/
theorem wide_logarithmic {m n : ℕ} (hm : 0 < m) (hn : 4*m^12*Nat.log 2 m ≤ n^2)
    (em : Even m) (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  by_cases h : m ≤ 8
  · exact through_eight hm em h A hc hr
  obtain ⟨k,hk⟩ := em
  by_cases h' : m = 10
  · exact wide_square hm (le_trans (by rw [h']; decide +kernel) hn) ⟨k,hk⟩ A hc hr
  have hp : 12 ≤ m := by omega
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hn' : 0 < n := by
    by_contra! z
    have : 0 < Nat.log 2 m := Nat.log_pos (by decide) (by omega)
    have : 0 < 4*m^12*Nat.log 2 m := by positivity
    have := this.trans_le hn
    rw [show n = 0 by omega] at this
    contradiction
  have : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  refine (flows_iff _).mp (Width.log_bound (k := k) (by simpa using hp)
    (by rw [Fintype.card_fin]; omega) (by simpa using hn) A
    ((good_iff _).mpr (by simpa using hc)) ((charge_iff _).mpr (by simpa using hr)))

/-! ### Aligned mixed signs

For clustered rows the four mixed profiles of two pairs need not all
be present. We reflect each simple demand cycle. Each orbit of boundary
edges under the reflection uses two auxiliary labels, common to at most
four pairs. Consecutive orbits are joined by arcs with reversed partners
at the reflected corner.
-/

namespace Reflection

variable {E J : Type}

private theorem loop_of_function [Finite J] [Nonempty J] (f : J → J) :
    ∃ n : ℕ, ∃ g : Fin (n+1) → J, Function.Injective g ∧ ∀ i, g (i+1) = f (g i) := by
  classical
  obtain ⟨z⟩ := ‹Nonempty J›
  have repeated (a b : ℕ) (h : a < b) (he : f^[a] z = f^[b] z) :
      ∃ u, f^[b-a] u = u := by
    exact ⟨f^[a] z, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le,he]⟩
  have ex : ∃ n : ℕ, ∃ u, f^[n+1] u = u := by
    obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] z)
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨b-a-1,by rw [show b-a-1+1=b-a by omega]; exact repeated a b h he⟩
    · exact ⟨a-b-1,by rw [show a-b-1+1=a-b by omega]; exact repeated b a h he.symm⟩
  let n := Nat.find ex
  obtain ⟨u,hu⟩ := Nat.find_spec ex
  change f^[n+1] u = u at hu
  let g := fun i : Fin (n+1) => f^[i.val] u
  have ne (i j : Fin (n+1)) (hij : i < j) (he : g i = g j) : False := by
    have lt : i.val < j.val := hij
    have he' : f^[j.val-i.val-1+1] (f^[i.val] u) = f^[i.val] u := by
      rw [← Function.iterate_add_apply,show j.val-i.val-1+1 + i.val = j.val by omega]
      exact he.symm
    have h : n ≤ j.val-i.val-1 := Nat.find_min' ex ⟨_,he'⟩
    omega
  refine ⟨n,g,fun i j h => le_antisymm (le_of_not_gt fun t => ne j i t h.symm)
    (le_of_not_gt fun t => ne i j t h),?_⟩
  intro i
  unfold g
  rw [Fin.val_add_one]
  split
  next e => subst i; rw [Fin.val_last,← Function.iterate_succ_apply' f n u,hu]; rfl
  next => exact Function.iterate_succ_apply' f _ u

private def cycleLaws (x y : E → J) (s : Finset E) (t r : E → E) :=
  ∀ e ∈ s, t e ∈ s ∧ r e ∈ s ∧ x (t e) = y e ∧ r (r e) = e ∧ t (r (t e)) = r e ∧
    (x (r e) = x e → r e = e) ∧ (y (r e) = y e → r e = e) ∧
    (x (r e) = y e → r e = t e)

private def circular [DecidableEq J] (x y : E → J) (s : Finset E) :=
  ∀ j, (s.filter (fun e => x e = j)).card = (s.filter (fun e => y e = j)).card

section Decompose

variable [DecidableEq E] [DecidableEq J] {x y : E → J} {s : Finset E}

omit [DecidableEq E] in
private theorem one_cycle (h : circular x y s) (hn : s.Nonempty) :
    ∃ n : ℕ, ∃ g : Fin (n+1) → E, (∀ i, g i ∈ s) ∧
      Function.Injective (x ∘ g) ∧ ∀ i, x (g (i+1)) = y (g i) := by
  classical
  let S := s.image x
  have : Nonempty S := Finset.nonempty_coe_sort.mpr (hn.image _)
  have next (j : S) : ∃ e ∈ s, x e = j.val := by
    obtain ⟨e,he,eq⟩ := mem_image.mp j.property
    exact ⟨e,he,eq⟩
  choose g hg he using next
  have hy (j : S) : y (g j) ∈ S := by
    have hh : 0 < (s.filter (fun e => y e = y (g j))).card :=
      card_pos.mpr ⟨g j,mem_filter.mpr ⟨hg _,rfl⟩⟩
    rw [← h] at hh
    obtain ⟨e,ht⟩ := card_pos.mp hh
    exact mem_image.mpr ⟨e,mem_filter.mp ht⟩
  let f := fun j => (⟨y (g j),hy j⟩ : S)
  obtain ⟨n,a,ha,ht⟩ := loop_of_function f
  refine ⟨n,g ∘ a,fun _ => hg _,?_,?_⟩
  · intro i j eq
    apply ha
    apply Subtype.ext
    simpa only [Function.comp_apply,he] using eq
  · intro i
    rw [Function.comp_apply,he,ht]
    rfl


private theorem split_cycle (h : circular x y s) (hn : s.Nonempty) :
    ∃ c : Finset E, c ⊆ s ∧ c.Nonempty ∧ circular x y c ∧ ∃ t r, cycleLaws x y c t r := by
  classical
  obtain ⟨n,g,hg,hinj,he⟩ := one_cycle h hn
  have gi : Function.Injective g := hinj.of_comp
  let j := Function.invFun g
  have hj (i) : j (g i) = i := Function.leftInverse_invFun gi i
  let t := fun a => g (j a + 1)
  let r := fun a => g (-j a)
  let c := univ.image g
  have hmem (e) (he' : e ∈ c) : g (j e) = e := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp he'
    rw [hj]
  have hm (i) : g i ∈ c := mem_image_of_mem _ (mem_univ _)
  have xt (e) (h' : e ∈ c) : x (t e) = y e := (he _).trans (congrArg y (hmem _ h'))
  refine ⟨c,?_,⟨_,hm 0⟩,?_,t,r,?_⟩
  · exact image_subset_iff.mpr fun i _ => hg _
  · intro z
    symm
    apply card_bij (fun a _ => t a)
    · intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hm _,(xt _ h1).trans h2⟩
    · intro a ha b hb hab
      have eq : j a + 1 = j b + 1 := gi hab
      exact (hmem _ (mem_filter.mp ha).1).symm.trans ((congrArg g (add_right_cancel eq)).trans
        (hmem _ (mem_filter.mp hb).1))
    · intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      let b := g (j a - 1)
      have eq : t b = a := by simp only [t,b,hj,sub_add_cancel,hmem _ h1]
      refine ⟨b,mem_filter.mpr ⟨hm _,?_⟩,eq⟩
      rw [← xt b (hm _),eq,h2]
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  refine ⟨hm _,hm _,xt _ ha,?_,?_,?_,?_,?_⟩
  · simp only [r,hj,neg_neg]
  · simp only [r,t,hj,neg_add,neg_add_cancel_right]
  · intro h'
    exact congrArg g (hinj (show x (g (-j (g i))) = x (g i) from h'))
  · intro h'
    have eq : (-j (g i)) + 1 = i + 1 := hinj
      ((he _).trans (h'.trans (he _).symm))
    exact congrArg g (add_right_cancel eq)
  · intro h'
    have eq : -j (g i) = i + 1 := hinj (h'.trans (he i).symm)
    unfold r t
    rw [eq,hj]

omit [DecidableEq E] [DecidableEq J] in
private theorem combine_cycles {u : Finset E}
    (ht : E → E) (hr : E → E)
    (h : cycleLaws x y s ht hr)
    (t r : E → E) (he : ∀ z ∈ s, t z = ht z ∧ r z = hr z) (hu : s ⊆ u)
    (a : E) (ha : a ∈ s) :
    t a ∈ u ∧ r a ∈ u ∧ x (t a) = y a ∧ r (r a) = a ∧ t (r (t a)) = r a ∧
      (x (r a) = x a → r a = a) ∧ (y (r a) = y a → r a = a) ∧
      (x (r a) = y a → r a = t a) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := h _ ha
  rw [(he _ ha).1,(he _ ha).2,(he _ h2).2,(he _ h1).2,(he _ (h _ h1).2.1).1]
  exact ⟨hu h1,hu h2,h3,h4,h5,h6,h7,h8⟩

private theorem make_cycles (h : circular x y s) : ∃ t r, cycleLaws x y s t r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    case neg => exact ⟨id,id,fun a ha => (hn ⟨a,ha⟩).elim⟩
    obtain ⟨c,hc,hne,hb,t,r,ht⟩ := split_cycle h hn
    have bal : circular x y (s \ c) := by
      intro j
      have aux (v : E → J) :
          ((s \ c).filter (fun e => v e = j)).card + (c.filter (fun e => v e = j)).card =
            (s.filter (fun e => v e = j)).card := by
        have hd : Disjoint (s \ c) c := Disjoint.symm disjoint_sdiff
        rw [← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)),
          ← filter_union,sdiff_union_of_subset hc]
      exact Nat.add_right_cancel ((aux x).trans ((h j).trans (by rw [hb j]; exact (aux y).symm)))
    obtain ⟨t',r',he⟩ := ih _ (sdiff_ssubset hc hne) bal
    let T := fun a => if a ∈ c then t a else t' a
    let S := fun a => if a ∈ c then r a else r' a
    refine ⟨T,S,fun a ha => ?_⟩
    by_cases h' : a ∈ c
    · exact combine_cycles _ _ ht T S (fun _ hg => ⟨if_pos hg,if_pos hg⟩) hc a h'
    · exact combine_cycles _ _ he T S (fun _ hg =>
        ⟨if_neg (mem_sdiff.mp hg).2,if_neg (mem_sdiff.mp hg).2⟩)
        sdiff_subset a (mem_sdiff.mpr ⟨ha,h'⟩)

end Decompose

section Coloring

variable {N : Type} [DecidableEq N] [DecidableEq J] [Fintype R]
  [DecidableEq R] [Nonempty R] {P Q : J → R → Bool} {d : J → ℕ}

/-- Only two coherent profiles are requested. No lower bound on either
of the off-diagonal profiles is needed. -/
private def aligned (P Q : J → R → Bool) (k : ℕ) : Prop :=
  (∀ j, (common (P j) (Q j) true).card ≤ k) ∧
    ∀ s : Finset J, s.Nonempty → s.card ≤ 4 → ∀ b : Bool,
      8*k ≤ (basket P Q s (fun _ => b)).card + 3

/-- Only pairs with demands left can meet a label request. -/
private def enough (P Q : J → R → Bool) (d : J → ℕ) : Prop :=
  ∀ s : Finset J, s.Nonempty → s.card ≤ 4 → (∀ j ∈ s, 0 < d j) → ∀ b : Bool,
    (∑ j ∈ s, (2*d j-1)) < (basket P Q s (fun _ => b)).card

omit [DecidableEq R] [Nonempty R] [DecidableEq J] in
private theorem uniform_supply {k : ℕ}
    (h : ∀ s : Finset J, s.Nonempty → s.card ≤ 4 → ∀ b : Bool,
      8*k ≤ (basket P Q s (fun _ => b)).card + 3)
    (hd : ∀ j, d j ≤ k) : enough P Q d := by
  intro s hn hs hp b
  have le := sum_le_card_nsmul s (fun j => 2*d j-1) (2*k-1)
    (fun j _ => Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (hd j)) 1)
  rw [smul_eq_mul] at le
  obtain ⟨j,hj⟩ := hn
  have hx := (hp j hj).trans_le (hd j)
  have := h _ ⟨j,hj⟩ hs b
  exact lt_of_le_of_lt (le.trans (Nat.mul_le_mul_right _ hs)) (by omega)

private theorem paint (U : N → Finset J) (V : Finset N) (b : Bool)
    (hd : ∀ v ∈ V, (U v).card ≤ 4)
    (hc : ∀ j, (loadAt U V j).card ≤ 2*d j)
    (hs : enough P Q d)
    (hn : ∀ v ∈ V, (U v).Nonempty) :
    ∃ g : N → R, labelled P Q U (fun _ _ => b) V g := by
  induction V using Finset.induction_on with
  | empty =>
    obtain ⟨w⟩ := ‹Nonempty R›
    exact ⟨fun _ => w,by simp [labelled]⟩
  | @insert v V hv ih =>
    have su : V ⊆ insert v V := subset_insert _ _
    obtain ⟨g,hg⟩ := ih (fun a h => hd a (su h)) (fun j =>
      (card_le_card (filter_subset_filter _ su)).trans (hc j)) (fun a h => hn a (su h))
    have bd (j) (hj : j ∈ U v) : (loadAt U V j).card < 2*d j :=
      lt_of_lt_of_le (load_lt su hv (mem_insert_self _ _) hj) (hc _)
    have he : ((U v).biUnion fun j => (loadAt U V j).image g).card ≤
        ∑ j ∈ U v, (2*d j-1) := card_biUnion_le.trans (sum_le_sum
      (fun j hj => card_image_le.trans (Nat.le_sub_one_of_lt (bd j hj))))
    have hl := hs _ (hn v (mem_insert_self _ _)) (hd v (mem_insert_self _ _))
      (fun j hj => by have := bd j hj; omega) b
    obtain ⟨z,hz,hnot⟩ := exists_mem_notMem_of_card_lt_card (he.trans_lt hl)
    refine ⟨_,hg.more hv (x := z) (mem_filter.mp hz).2 ?_⟩
    intro i hi a ha hia eq
    exact hnot (mem_biUnion.mpr ⟨a,ha,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨hi,hia⟩,eq⟩⟩)

private def touches (x y : E → J) (e : E) : Finset J := {x e,y e}

private def assigned (P Q : J → R → Bool) (x y : E → J) (r : E → E) (b : Bool) (g : E → R) :=
  (∀ e, g (r e) = g e) ∧
  (∀ e j, j ∈ touches x y e → suitable P Q j b (g e)) ∧
  ∀ i e j, j ∈ touches x y i → j ∈ touches x y e → g i = g e → i = e ∨ i = r e

variable [Fintype J] [Fintype E] [DecidableEq E]

omit [Fintype J] in
private theorem pair_paint {x y : E → J} {r : E → E} (hr : Function.Involutive r)
    (h : enough P Q d)
    (hx : ∀ j, (univ.filter fun e => x e = j).card ≤ d j)
    (hy : ∀ j, (univ.filter fun e => y e = j).card ≤ d j) (b : Bool) :
    ∃ g : E → R, assigned P Q x y r b g := by
  let block := fun e => ({e,r e} : Finset E)
  let V := univ.image block
  let U := fun t : Finset E => t.biUnion (touches x y)
  have same (i : E) : block (r i) = block i := by simp [block,hr i,pair_comm]
  have self (i) : i ∈ block i := mem_insert_self _ _
  have mem (i) : block i ∈ V := mem_image_of_mem _ (mem_univ _)
  have contains (i j) (he : j ∈ touches x y i) : j ∈ U (block i) :=
    mem_biUnion.mpr ⟨i,self i,he⟩
  have nemp (t) (ht : t ∈ V) : (U t).Nonempty := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact ⟨x i,contains _ _ (mem_insert_self _ _)⟩
  have cap (t) (ht : t ∈ V) : (U t).card ≤ 4 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have htwo {α : Type} [DecidableEq α] (a b : α) : ({a,b} : Finset α).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact (card_biUnion_le_card_mul _ _ 2 (fun a _ => htwo (x a) (y a))).trans
      (Nat.mul_le_mul_right _ (htwo _ _))
  have cnt (j : J) : (loadAt U V j).card ≤ 2*d j := by
    let S := (univ.filter fun e => x e = j) ∪ (univ.filter fun e => y e = j)
    have le : loadAt U V j ⊆ S.image block := by
      intro t ht
      obtain ⟨hm,hh⟩ := mem_filter.mp ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp hm
      obtain ⟨e,he,he'⟩ := mem_biUnion.mp hh
      refine mem_image.mpr ⟨e,?_,?_⟩
      · simpa [S,touches,eq_comm] using he'
      · simp only [block,mem_insert,mem_singleton] at he
        rcases he with rfl|rfl
        · rfl
        exact same _
    have hs : S.card ≤ d j+d j := (card_union_le _ _).trans (Nat.add_le_add (hx j) (hy j))
    rw [two_mul]
    exact (card_le_card le).trans (card_image_le.trans hs)
  obtain ⟨g,hg⟩ := paint U V b cap cnt h nemp
  refine ⟨g ∘ block,fun i => congrArg g (same i),
    fun e j he => hg.1 _ (mem e) j (contains _ _ he),?_⟩
  intro i e j hi he h'
  have eq := hg.2 _ (mem i) _ (mem e) j (contains _ _ hi) (contains _ _ he) h'
  have hm := self i
  rw [eq] at hm
  simpa only [block,mem_insert,mem_singleton] using hm

end Coloring

section Ribbon

variable [DecidableEq R]

private def extent (x y a b c d : R) : Finset R := {x,y,a,b,c,d}

private def joinAt (x a b : R) := arc x a + arc x b
private def band (x y a b c d : R) : R → R → ℤ :=
  joinAt x a b - joinAt y c d + (arc a d - arc c b)

private def piece (p q : R → Bool) (s : Finset R) (v : R → R → ℤ) :=
  ∃ u w, patch p s u ∧ patch q s w ∧ u+w = v

private theorem ribbon {x y a b c d : R} {p q : R → Bool}
    (hx : p x = true ∧ q x = true) (hy : p y = false ∧ q y = false)
    (ha : p a = true ∧ q a = false) (hb : p b = false ∧ q b = true)
    (hc : p c = true ∧ q c = false) (hd : p d = false ∧ q d = true)
    (he : a = c ↔ b = d) : piece p q (extent x y a b c d) (band x y a b c d) := by
  have xa : x ≠ a := fun h => (Ne.symm Bool.false_ne_true) (hx.2.symm.trans ((congrArg q h).trans ha.2))
  have yb : y ≠ b := fun h => Bool.false_ne_true (hy.2.symm.trans ((congrArg q h).trans hb.2))
  have xb : x ≠ b := fun h => (Ne.symm Bool.false_ne_true) (hx.1.symm.trans ((congrArg p h).trans hb.1))
  have ya : y ≠ a := fun h => Bool.false_ne_true (hy.1.symm.trans ((congrArg p h).trans ha.1))
  by_cases eq : a = c
  · have eq' := he.mp eq
    subst c d
    have ep := patch2 hx.1 hb.1 ha.1 hy.1 ⟨xa,yb.symm⟩
    have eq := patch2 hx.2 ha.2 hb.2 hy.2 ⟨xb,ya.symm⟩
    have h0 : extent x y a b a b = {x,b,a,y} := by
      ext; simp [extent, or_left_comm, or_comm]
    have h1 : ({x,a,b,y} : Finset R) = {x,b,a,y} := by rw [insert_comm a b]
    rw [h1] at eq
    rw [h0]
    refine ⟨_,_,ep,eq,?_⟩
    unfold band joinAt
    rw [back y a,back y b]
    abel
  have xc : x ≠ c := fun h => (Ne.symm Bool.false_ne_true) (hx.2.symm.trans ((congrArg q h).trans hc.2))
  have yd : y ≠ d := fun h => Bool.false_ne_true (hy.2.symm.trans ((congrArg q h).trans hd.2))
  have xd : x ≠ d := fun h => (Ne.symm Bool.false_ne_true) (hx.1.symm.trans ((congrArg p h).trans hd.1))
  have yc : y ≠ c := fun h => Bool.false_ne_true (hy.1.symm.trans ((congrArg p h).trans hc.1))
  have ep := patch3 hx.1 hb.1 ha.1 hd.1 hc.1 hy.1
    ⟨xa,xc,eq,he.not.mp eq,yb.symm,yd.symm⟩
  have eq' := patch3 hx.2 ha.2 hb.2 hc.2 hd.2 hy.2
    ⟨xb,xd,he.not.mp eq,eq,ya.symm,yc.symm⟩
  rw [show ({x,b,a,d,c,y} : Finset R) = extent x y a b c d by
    ext; simp only [extent,mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at ep
  rw [show ({x,a,b,c,d,y} : Finset R) = extent x y a b c d by
    ext; simp only [extent,mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl] at eq'
  refine ⟨_,_,ep,eq',?_⟩
  unfold band joinAt
  rw [back y c,back y d,back c b]
  abel

private theorem combine_bands {p q : R → Bool} {s : Finset E} (U : E → Finset R)
    (F : E → R → R → ℤ) (hc : ∀ e ∈ s, piece p q (U e) (F e))
    (hd : ∀ i ∈ s, ∀ j ∈ s, ∀ z ∈ U i, z ∈ U j → i = j) :
    piece p q (s.biUnion U) (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,biUnion_empty]
    exact ⟨_,_,patch_empty _,patch_empty _,zero_add _⟩
  | @insert a s ha ih =>
    have su : s ⊆ insert a s := subset_insert _ _
    obtain ⟨u,v,hu,hv,he⟩ := hc a (mem_insert_self _ _)
    obtain ⟨c,d,h1,h2,ht⟩ := ih (fun e h => hc e (su h))
      (fun i hi j hj => hd i (su hi) j (su hj))
    have dis : Disjoint (U a) (s.biUnion U) := by
      apply disjoint_left.mpr
      intro z hz h
      obtain ⟨i,hi,hz'⟩ := mem_biUnion.mp h
      exact ha ((hd i (su hi) a (mem_insert_self _ _) z hz' hz) ▸ hi)
    rw [sum_insert ha,biUnion_insert]
    exact ⟨_,_,patch_join hu h1 dis,patch_join hv h2 dis,by rw [add_add_add_comm,he,ht]⟩

end Ribbon

private def tours {E J : Type} (x y : E → J) (t r : E → E) : Prop :=
  Function.Bijective t ∧ Function.Involutive r ∧ (∀ e, x (t e) = y e) ∧
  (∀ e, t (r (t e)) = r e) ∧ (∀ e, x (r e) = x e → r e = e) ∧
  (∀ e, y (r e) = y e → r e = e) ∧ ∀ e, x (r e) = y e → r e = t e

private theorem tour_exists [DecidableEq J] [Fintype E] {x y : E → J}
    (h : circular x y univ) : ∃ t r, tours x y t r := by
  classical
  obtain ⟨t,r,hr⟩ := make_cycles h
  have hs := fun e => (hr e (mem_univ _)).2.2
  have hi : Function.Involutive r := fun e => (hs e).2.1
  have eq := fun e => (hs e).2.2.1
  have ht : Function.Injective t := by
    intro i j he
    exact hi.injective (by rw [← eq i,he,eq j])
  exact ⟨t,r,Finite.injective_iff_bijective.mp ht,hi,fun e => (hs e).1,eq,
    fun e => (hs e).2.2.2.1,fun e => (hs e).2.2.2.2.1,fun e => (hs e).2.2.2.2.2⟩

section Proof

variable [DecidableEq J] {x y : E → J} {t r : E → E}
  {P Q : J → R → Bool} {g : Bool} {u : E → R}

private theorem incident (x y : E → J) (t : E → E) (ht : ∀ i, x (t i) = y i)
    (e i : E) (h : i = e ∨ i = t e) : y e ∈ touches x y i := by
  rcases h with rfl|rfl <;> simp [touches,ht]


private theorem separate (H : tours x y t r) (hne : ∀ i, x i ≠ y i)
    (hg : assigned P Q x y r g u)
    {i j e f : E} (hi : i = e ∨ i = t e) (hj : j = f ∨ j = t f)
    (he : y e = y f) (eq : u i = u j) : e = f := by
  obtain ⟨ht,_,hx,htr,rx,ry,hxy⟩ := H
  have he1 := incident x y t hx e i hi
  have he2 := incident x y t hx f j hj
  have rel := hg.2.2 i j (y f) (he ▸ he1) he2 eq
  have sub (h : t e = r f) : e = f := by
    apply ht.1
    exact h.trans (hxy _ (by rw [← h,hx,he]))
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> rw [hi,hj] at rel
  · exact rel.elim id (fun h => h.trans (ry _ (by rw [← h,he])))
  · rcases rel with h|h
    · exact (hne e (by rw [he,h,hx])).elim
    · exact sub (by rw [h,htr])
  · rcases rel with h|h
    · exact (hne f (by rw [← he,← h,hx])).elim
    · exact sub h
  · apply ht.1
    rcases rel with h|h
    · exact h
    exact h.trans (rx _ (by rw [← h,hx,hx,he]))


variable [DecidableEq R] {z a b : E → R}

private def scope (z a b : E → R) (t : E → E) (e : E) :=
  extent (z e) (z (t e)) (a e) (b e) (a (t e)) (b (t e))

private def weight (z a b : E → R) (t : E → E) (e : E) :=
  band (z e) (z (t e)) (a e) (b e) (a (t e)) (b (t e))

private def ends (P Q : J → R → Bool) (x y : E → J) (z : E → R) :=
  (∀ i, P (x i) (z i) = false ∧ Q (x i) (z i) = false) ∧
  (∀ i, P (y i) (z i) = true ∧ Q (y i) (z i) = true) ∧
  (∀ i j, x i = x j → z i = z j → i = j) ∧
  (∀ i j, y i = y j → z i = z j → i = j)

private def remaining (P Q : J → R → Bool) (x y : E → J) (z : E → R) (C : J → Finset R) :=
  ∀ j v, P j v = Q j v → ((∃ i, (x i = j ∨ y i = j) ∧ z i = v) ↔ v ∉ C j)

omit [DecidableEq R] [DecidableEq J] in
private theorem ends.ne (h : ends P Q x y z) (i : E) : x i ≠ y i := by
  intro e
  have ht := (h.1 i).1
  rw [e,(h.2.1 _).1] at ht
  contradiction

private theorem corner (H : tours x y t r) (h : ends P Q x y z)
    (ha : assigned P Q x y r true a) (hb : assigned P Q x y r false b) (i : E) :
    piece (P (y i)) (Q (y i)) (scope z a b t i) (weight z a b t i) := by
  have hi : y i ∈ touches x y i := by simp [touches]
  have hj : y i ∈ touches x y (t i) := by simp [touches,H.2.2.1]
  have prev := h.1 (t i)
  rw [H.2.2.1] at prev
  refine ribbon (h.2.1 i) prev (ha.2.1 _ _ hi) (hb.2.1 _ _ hi)
    (ha.2.1 _ _ hj) (hb.2.1 _ _ hj) ?_
  constructor
  · intro e
    rcases ha.2.2 i _ _ hi hj e with e'|e'
    · exact congrArg b e'
    · exact (congrArg b e').trans (hb.1 _)
  · intro e
    rcases hb.2.2 i _ _ hi hj e with e'|e'
    · exact congrArg a e'
    · exact (congrArg a e').trans (ha.1 _)

private theorem foot_imp (H : tours x y t r) (h : ends P Q x y z)
    (ha : assigned P Q x y r true a) (hb : assigned P Q x y r false b)
    {i : E} {j : J} (hi : y i = j) {v : R} (hv : v ∈ scope z a b t i) :
    (P j v = true ∧ Q j v = true → v = z i) ∧
    (P j v = false ∧ Q j v = false → v = z (t i)) ∧
    (P j v = true ∧ Q j v = false → ∃ u, (u = i ∨ u = t i) ∧ v = a u) ∧
    (P j v = false ∧ Q j v = true → ∃ u, (u = i ∨ u = t i) ∧ v = b u) := by
  subst j
  have he := h.2.1 i
  have ht := h.1 (t i)
  rw [H.2.2.1] at ht
  have hi : y i ∈ touches x y i := by simp [touches]
  have hj : y i ∈ touches x y (t i) := by simp [touches,H.2.2.1]
  have aa : P (y i) (a i) = true ∧ Q (y i) (a i) = false := ha.2.1 _ _ hi
  have bb : P (y i) (b i) = false ∧ Q (y i) (b i) = true := hb.2.1 _ _ hi
  have cc : P (y i) (a (t i)) = true ∧ Q (y i) (a (t i)) = false := ha.2.1 _ _ hj
  have dd : P (y i) (b (t i)) = false ∧ Q (y i) (b (t i)) = true := hb.2.1 _ _ hj
  simp only [scope,extent,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  · simp [he]
  · simp [ht]
  · simp [aa]
  · simp [bb]
  · simp [cc]
  · simp [dd]

private theorem separated (H : tours x y t r) (h : ends P Q x y z)
    (ha : assigned P Q x y r true a) (hb : assigned P Q x y r false b)
    {i l : E} {j : J} (hi : y i = j) (hl : y l = j)
    (v) (hv : v ∈ scope z a b t i) (hv' : v ∈ scope z a b t l) : i = l := by
  obtain ⟨px,nx,ax,bx⟩ := foot_imp H h ha hb hi hv
  obtain ⟨py,ny,ay,by'⟩ := foot_imp H h ha hb hl hv'
  cases hp : P j v <;> cases hq : Q j v
  · apply H.1.1
    exact h.2.2.1 _ _ (by rw [H.2.2.1,H.2.2.1,hi,hl])
      ((nx ⟨hp,hq⟩).symm.trans (ny ⟨hp,hq⟩))
  · obtain ⟨u,hu,e⟩ := bx ⟨hp,hq⟩
    obtain ⟨w,hw,f⟩ := by' ⟨hp,hq⟩
    exact separate H h.ne hb hu hw (hi.trans hl.symm) (e.symm.trans f)
  · obtain ⟨u,hu,e⟩ := ax ⟨hp,hq⟩
    obtain ⟨w,hw,f⟩ := ay ⟨hp,hq⟩
    exact separate H h.ne ha hu hw (hi.trans hl.symm) (e.symm.trans f)
  · exact h.2.2.2 i l (hi.trans hl.symm) ((px ⟨hp,hq⟩).symm.trans (py ⟨hp,hq⟩))


variable [Fintype E]

omit [DecidableEq J] in
private theorem cancellation (H : tours x y t r) (z a b : E → R)
    (ha : ∀ e, a (r e) = a e) (hb : ∀ e, b (r e) = b e) :
    (∑ i, weight z a b t i) = 0 := by
  have e : (∑ i, joinAt (z i) (a i) (b i)) =
      ∑ i, joinAt (z (t i)) (a (t i)) (b (t i)) := by
    symm
    exact Fintype.sum_bijective t H.1 _ (fun i => joinAt (z i) (a i) (b i)) (by intros; rfl)
  have e' : (∑ i, arc (a i) (b (t i))) = ∑ i, arc (a (t i)) (b i) := by
    apply Fintype.sum_bijective (r ∘ t) (H.2.1.bijective.comp H.1)
    intro i
    simp only [Function.comp_apply,H.2.2.2.1,ha,hb]
  simp only [weight,band,sum_add_distrib,sum_sub_distrib,e,e',sub_self,add_zero]

variable [Fintype R] [Fintype J]

variable {C : J → Finset R} {w : J → R → R → ℤ}

private def packed (P Q : J → R → Bool) (C : J → Finset R) (w : J → R → R → ℤ) :=
  (∀ j v, v ∈ C j → P j v = Q j v) ∧
  (∀ j, piece (P j) (Q j) (C j) (w j)) ∧ ∑ j, w j = 0

private theorem filled (H : tours x y t r) (h : ends P Q x y z)
    (hm : remaining P Q x y z C) (hc : packed P Q C w)
    (ha : assigned P Q x y r true a) (hb : assigned P Q x y r false b) (j : J)
    (hp : valid (P j)) :
    w j + (∑ i ∈ univ.filter (fun i => y i = j), weight z a b t i) ∈
      choices (P j) + choices (Q j) := by
  classical
  let s := univ.filter fun i => y i = j
  have ok (i) (hi : i ∈ s) : piece (P j) (Q j) (scope z a b t i) (weight z a b t i) := by
    have hi' := (mem_filter.mp hi).2
    rw [← hi']
    exact corner H h ha hb i
  obtain ⟨u,v,hu,hv,eq⟩ := combine_bands _ _ ok
    (fun _ hi _ hl => separated H h ha hb (mem_filter.mp hi).2 (mem_filter.mp hl).2)
  have dis : Disjoint (C j) (s.biUnion (scope z a b t)) := by
    apply disjoint_left.mpr
    intro v hh hv
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hv
    have he := hc.1 j v hh
    have hy := (mem_filter.mp hi).2
    obtain ⟨ap,an,_⟩ := foot_imp H h ha hb hy hi'
    apply (hm _ _ he).mp _ hh
    cases e : P j v
    · exact ⟨t i,Or.inl ((H.2.2.1 _).trans hy),(an ⟨e,he.symm.trans e⟩).symm⟩
    exact ⟨i,Or.inr hy,(ap ⟨e,he.symm.trans e⟩).symm⟩
  obtain ⟨u',v',hu',hv',eq'⟩ := hc.2.1 j
  rw [← eq,← eq',add_add_add_comm]
  apply complete_pair hp _ (patch_join hu' hu dis) (patch_join hv' hv dis)
  intro v hv
  apply Bool.eq_not_iff.mpr
  intro he
  obtain ⟨i,hi,rfl⟩ := (hm j v he.symm).mpr (fun h' => hv (mem_union_left _ h'))
  apply hv
  apply mem_union_right
  rcases hi with hi|hi
  · obtain ⟨l,e⟩ := H.1.2 i
    subst i
    rw [H.2.2.1] at hi
    exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hi⟩,by simp [scope,extent]⟩
  exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,by simp [scope,extent]⟩

private theorem lay_out [Nonempty R] {d : J → ℕ} (h : enough P Q d)
    (hp : ∀ j, valid (P j)) (hd : ends P Q x y z)
    (hm : remaining P Q x y z C) (hw : packed P Q C w)
    (hx : ∀ j, (univ.filter fun e => x e = j).card ≤ d j)
    (hc : circular x y univ) :
    0 ∈ ∑ j, (choices (P j) + choices (Q j)) := by
  classical
  have hy (j) : (univ.filter fun e => y e = j).card ≤ d j := by rw [← hc j];exact hx _
  obtain ⟨t,r,H⟩ := tour_exists hc
  obtain ⟨a,ha⟩ := pair_paint H.2.1 h hx hy true
  obtain ⟨b,hb⟩ := pair_paint H.2.1 h hx hy false
  apply (Set.mem_fintype_sum _ _).mpr
  refine ⟨_,fun j => filled H hd hm hw ha hb j (hp j),?_⟩
  rw [sum_add_distrib,hw.2.2,zero_add]
  exact (sum_fiberwise univ y _).trans (cancellation H z a b ha.1 hb.1)

end Proof

section Source

variable [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]
  {P Q : J → R → Bool}

omit [DecidableEq J] [Fintype R] [DecidableEq R] in
private theorem signs_equal {p q : J → Bool} (h : ∑ j, (vec p j + vec q j) = 0) :
    (common p q false).card = (common p q true).card := by
  have eq (j) : vec p j + vec q j = 2 * (if p j = true ∧ q j = true then (1:ℤ) else 0) -
      2 * (if p j = false ∧ q j = false then (1:ℤ) else 0) := by
    unfold vec
    cases p j <;> cases q j <;> decide
  rw [sum_congr rfl (fun j _ => eq j),sum_sub_distrib,← mul_sum,← mul_sum,
    sum_boole,sum_boole] at h
  unfold common
  omega

omit [DecidableEq J] [Fintype R] [DecidableEq R] in
private theorem balance_after {p q : J → Bool} {D : J → Prop} [DecidablePred D]
    (h : ∑ j, (vec p j + vec q j) = 0)
    (hd : ∑ j, (if D j then vec p j + vec q j else 0) = 0) :
    (univ.filter (fun j => ¬D j ∧ p j = false ∧ q j = false)).card =
    (univ.filter (fun j => ¬D j ∧ p j = true ∧ q j = true)).card := by
  have eq (j) : vec p j + vec q j - (if D j then vec p j + vec q j else 0) =
      2 * (if ¬D j ∧ p j = true ∧ q j = true then (1:ℤ) else 0) -
      2 * (if ¬D j ∧ p j = false ∧ q j = false then (1:ℤ) else 0) := by
    by_cases t : D j
    · simp [t]
    simp only [t,if_false,not_false_eq_true,true_and,sub_zero,vec]
    cases p j <;> cases q j <;> decide
  have ee := sum_congr (s₁ := univ) rfl (fun j _ => eq j)
  rw [sum_sub_distrib,h,hd,sum_sub_distrib,← mul_sum,← mul_sum,sum_boole,sum_boole] at ee
  omega

omit [DecidableEq J] [Fintype J] in
private theorem patch_charge {p : R → Bool} {s : Finset R} {u : R → R → ℤ}
    (h : patch p s u) (v) : ∑ t, u v t = if v ∈ s then vec p v else 0 := by
  obtain ⟨f,_,e⟩ := h
  by_cases hv : v ∈ s <;> simp [← e,net,hv]

private def requests (P Q : J → R → Bool) (C : J → Finset R) (j : J) (b : Bool) :=
  univ.filter fun v => v ∉ C j ∧ P j v = b ∧ Q j v = b

private def repairable (P Q : J → R → Bool) :=
  ∃ C w, packed P Q C w ∧ enough P Q (fun j => (requests P Q C j true).card)

omit [DecidableEq J] in
private theorem no_packing {k : ℕ} (h : aligned P Q k) : repairable P Q := by
  refine ⟨fun _ => ∅,fun _ => 0,⟨by simp,fun j =>
      ⟨_,_,patch_empty _,patch_empty _,zero_add _⟩,by simp⟩,uniform_supply h.2 ?_⟩
  intro j
  simpa only [requests,notMem_empty,not_false_eq_true,true_and,common] using h.1 j

omit [Fintype J] in
private theorem tally [Fintype E] {v : E → J} {z : E → R} {C : J → Finset R}
    (sep : ∀ i j, v i = v j → z i = z j → i = j)
    (j : J) (b : Bool)
    (hit : ∀ w, (∃ i, v i = j ∧ z i = w) ↔ w ∉ C j ∧ P j w = b ∧ Q j w = b) :
    (univ.filter fun e => v e = j).card = (requests P Q C j b).card := by
  apply card_bij (fun i _ => z i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(hit _).mp ⟨i,(mem_filter.mp hi).2,rfl⟩⟩
  · intro i hi l hl e
    exact sep i l ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm) e
  · intro w hw
    obtain ⟨i,h1,h2⟩ := (hit _).mpr (mem_filter.mp hw).2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,h1⟩,h2⟩

private theorem residual_pairs [Nonempty R] (h : repairable P Q)
    (hp : ∀ j, valid (P j)) (hq : ∀ j, valid (Q j))
    (hz : ∀ w, ∑ j, (vec (P j) w + vec (Q j) w) = 0) :
    0 ∈ ∑ j, (choices (P j) + choices (Q j)) := by
  classical
  obtain ⟨C,u,hu,hs⟩ := h
  have closed (w : R) : ∑ j, (if w ∈ C j then vec (P j) w + vec (Q j) w else 0) = 0 := by
    have val (j) : (if w ∈ C j then vec (P j) w + vec (Q j) w else 0) =
        ∑ t, u j w t := by
      obtain ⟨a,b,ha,hb,e⟩ := hu.2.1 j
      rw [← e]
      simp only [Pi.add_apply,sum_add_distrib,patch_charge ha,patch_charge hb]
      split <;> simp
    rw [sum_congr rfl (fun j _ => val j),sum_comm]
    refine sum_eq_zero fun t _ => ?_
    simpa only [Finset.sum_apply,Pi.zero_apply] using congrFun (congrFun hu.2.2 w) t
  let V := fun w b => univ.filter fun j => w ∉ C j ∧ P j w = b ∧ Q j w = b
  let g (w) : V w false ≃ V w true := Finset.equivOfCardEq
    (balance_after (p := fun j => P j w) (q := fun j => Q j w)
      (D := fun j => w ∈ C j) (hz w) (closed w))
  let E := (w : R) × ↥(V w false)
  let x := fun a : E => a.2.val
  let y := fun a : E => (g a.1 a.2).val
  let z := fun a : E => a.1
  have hh (a : E) : z a ∉ C (x a) ∧ P (x a) (z a) = false ∧ Q (x a) (z a) = false :=
    (mem_filter.mp a.2.property).2
  have hv (a : E) : z a ∉ C (y a) ∧ P (y a) (z a) = true ∧ Q (y a) (z a) = true :=
    (mem_filter.mp (g a.1 a.2).property).2
  have sx (a b : E) (he : x a = x b) (hl : z a = z b) : a = b := by
    rcases a with ⟨u,i⟩
    rcases b with ⟨v,j⟩
    change u = v at hl
    subst v
    exact congrArg (Sigma.mk u) (show i = j from Subtype.ext he)
  have sy (a b : E) (he : y a = y b) (hl : z a = z b) : a = b := by
    rcases a with ⟨u,i⟩
    rcases b with ⟨v,j⟩
    change u = v at hl
    subst v
    exact congrArg (Sigma.mk u) (show i = j from (g u).injective (Subtype.ext he))
  have ox (j w) : (∃ a : E, x a = j ∧ z a = w) ↔ w ∉ C j ∧ P j w = false ∧ Q j w = false := by
    constructor
    · rintro ⟨a,rfl,rfl⟩; exact hh _
    · exact fun e => ⟨⟨w,⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩⟩,rfl,rfl⟩
  have oy (j w) : (∃ a : E, y a = j ∧ z a = w) ↔ w ∉ C j ∧ P j w = true ∧ Q j w = true := by
    constructor
    · rintro ⟨a,rfl,rfl⟩; exact hv _
    · intro e
      let a : V w true := ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      exact ⟨⟨w,(g w).symm a⟩,congrArg Subtype.val ((g w).apply_symm_apply a),rfl⟩
  have eq (j) : (requests P Q C j false).card = (requests P Q C j true).card := by
    obtain ⟨a,b,ha,hb,_⟩ := hu.2.1 j
    apply balance_after (p := P j) (q := Q j) (D := fun x => x ∈ C j)
    · rw [sum_add_distrib,show ∑ x, vec (P j) x = 0 from hp j,
        show ∑ x, vec (Q j) x = 0 from hq j,zero_add]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,patch_zero ha,
      patch_zero hb,zero_add]
  have hd : ends P Q x y z := ⟨fun i => (hh i).2,fun i => (hv i).2,sx,sy⟩
  have hrem : remaining P Q x y z C := by
    intro j w e
    constructor
    · rintro ⟨a,ha,rfl⟩
      rcases ha with rfl|rfl
      · exact (hh a).1
      exact (hv a).1
    intro k
    cases t : P j w
    · obtain ⟨i,hi,he⟩ := (ox j w).mpr ⟨k,t,e.symm.trans t⟩
      exact ⟨i,Or.inl hi,he⟩
    · obtain ⟨i,hi,he⟩ := (oy j w).mpr ⟨k,t,e.symm.trans t⟩
      exact ⟨i,Or.inr hi,he⟩
  apply lay_out hs hp hd hrem hu
  · intro j
    rw [tally sx j false (ox j),eq]
  · intro j
    rw [tally sx j false (ox j),tally sy j true (oy j),eq]

end Source

section Tables

variable [Fintype I] [Fintype R] [DecidableEq R] [Nonempty R] [Fintype J] [DecidableEq J]

private theorem residual_table (A : I → R → Bool) (e : (J ⊕ J) ≃ I)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (h : repairable (fun j => A (e (.inl j))) (fun j => A (e (.inr j)))) :
    0 ∈ flows (tab A) := by
  have hh (i) := hg (A i) (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  have hc (w) : ∑ j, (vec (A (e (.inl j))) w + vec (A (e (.inr j))) w) = 0 := by
    have ht := congrFun hz w
    rw [charge_tab,← e.sum_comp,Fintype.sum_sum_type,Pi.add_apply,
      Finset.sum_apply,Finset.sum_apply,Pi.zero_apply] at ht
    rwa [sum_add_distrib]
  have eq : flows (tab A) = ∑ i, choices (A i) := by
    rw [sum_eq_multiset_sum];simp [flows,tab]
  rw [eq,← e.sum_comp,Fintype.sum_sum_type,← sum_add_distrib]
  exact residual_pairs h (fun j => hh _) (fun j => hh _) hc

private theorem aligned_table {k : ℕ} (A : I → R → Bool) (e : (J ⊕ J) ≃ I)
    (hg : good (tab A)) (hz : charge (tab A) = 0)
    (h : aligned (fun j => A (e (.inl j))) (fun j => A (e (.inr j))) k) :
    0 ∈ flows (tab A) := residual_table A e hg hz (no_packing h)

omit [Nonempty R] [DecidableEq R] in
private theorem equal_errors {p v : R → Bool} (hp : valid p) (hv : valid v) (b : Bool) :
    2 * (univ.filter (fun x => v x = b ∧ p x ≠ b)).card =
      (univ.filter fun x => p x ≠ v x).card := by
  classical
  let S := univ.filter (fun x => p x ≠ v x)
  let u := fun x => !(p x)
  have hu : valid u := by
    have h : vec u = -vec p := by ext; simp [vec,u,sgn_neg]
    rw [valid,h];simpa [valid] using hp
  have eq (c) : S.filter (fun x => v x = c) = common v u c := by
    ext x
    simp only [S,u,common,mem_filter,mem_univ,true_and]
    cases v x <;> cases p x <;> cases c <;> decide
  have eq' : univ.filter (fun x => v x = b ∧ p x ≠ b) = common v u b := by
    ext x
    simp only [u,common,mem_filter,mem_univ,true_and]
    cases p x <;> cases v x <;> cases b <;> decide
  have hh := card_filter_add_card_filter_not (s := S) (fun x => v x = true)
  simp only [Bool.not_eq_true,eq] at hh
  have he : (common v u false).card = (common v u true).card :=
    signs_equal (by rw [sum_add_distrib,show (∑ x, vec v x) = 0 from hv,
      show (∑ x, vec u x) = 0 from hu,zero_add])
  change _ = S.card
  rw [eq']
  cases b <;> omega

omit [Fintype I] [Nonempty R] [DecidableEq J] [Fintype J] in
private theorem nearby {P Q : J → R → Bool} {v : R → Bool} {k h : ℕ}
    (hp : ∀ j, valid (P j)) (hq : ∀ j, valid (Q j)) (hv : valid v)
    (hm : Fintype.card R = 2*h) (hk : 12*k ≤ h+3)
    (hd : ∀ j, (univ.filter fun x => P j x ≠ v x).card +
      (univ.filter fun x => Q j x = v x).card ≤ 2*k) : aligned P Q k := by
  classical
  let T (j : J) (b : Bool) := univ.filter fun x => v x = b ∧ ¬ (P j x = b ∧ Q j x = !b)
  have small (j b) : (T j b).card ≤ k := by
    let q := fun x => !Q j x
    have hvq : valid q := by
      simp only [valid,vec,q,sgn_neg,sum_neg_distrib,neg_eq_zero]
      exact hq j
    let X := univ.filter fun x => v x = b ∧ P j x ≠ b
    let Y := univ.filter fun x => v x = b ∧ q x ≠ b
    have le : T j b ⊆ X ∪ Y := by
      intro x hx
      simp only [X,Y,T,q,mem_union,mem_filter,mem_univ,true_and] at hx ⊢
      revert hx
      cases v x <;> cases P j x <;> cases Q j x <;> cases b <;> decide
    have r := (card_le_card le).trans (card_union_le _ _)
    have h1 : 2*X.card = (univ.filter fun x => P j x ≠ v x).card := equal_errors (hp j) hv b
    have h2 : 2*Y.card = (univ.filter fun x => Q j x = v x).card := by
      rw [show 2*Y.card = _ from equal_errors hvq hv b]
      congr 1
      apply filter_congr
      intro x _
      unfold q
      cases Q j x <;> cases v x <;> decide
    have := hd j
    omega
  have cap (b : Bool) : (univ.filter fun x => v x = b).card = h :=
    Width.half_card hv hm b
  constructor
  · intro j
    let S := univ.filter fun x => v x = true
    let X := univ.filter fun x => P j x = true ∧ Q j x = false
    have sub : S \ T j true ⊆ X := by
      intro x hx
      have h1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h1,fun t =>
        hn (mem_filter.mpr ⟨mem_univ _,t⟩)⟩)
    have ht := (le_card_sdiff _ _).trans (card_le_card sub)
    have hX : (common (P j) (Q j) true).card + X.card = h := by
      have e := card_filter_add_card_filter_not
        (s := univ.filter fun x => P j x = true) (fun x => Q j x = true)
      rw [Width.half_card (hp j) hm true] at e
      simpa only [filter_filter,Bool.not_eq_true,common,X] using e
    have hs : S.card = h := cap true
    have := small j true
    omega
  · intro s _ hs b
    let X := univ.filter fun x => v x = b
    have sub : X \ s.biUnion (fun j => T j b) ⊆ basket P Q s (fun _ => b) := by
      intro x hx
      have hx' := (mem_filter.mp (mem_sdiff.mp hx).1).2
      rw [basket,mem_filter]
      refine ⟨mem_univ _,fun j hj => ?_⟩
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
        ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hx',hn⟩⟩)
    have he := (le_card_sdiff _ _).trans (card_le_card sub)
    have le := (card_biUnion_le_card_mul s (fun j => T j b) k
      (fun j _ => small j b)).trans (Nat.mul_le_mul_right _ hs)
    have hx : X.card = h := cap b
    omega

end Tables

end Reflection

/-- A distribution-free criterion for multiple demands per pair.
At most T positions in each pair are ++. On every one to four pairs,
at least 8T-3 positions are mixed with the same given first sign on
all those pairs, for each of the two choices of sign. -/
theorem four_way_supply {m n T : ℕ} (hm : 0 < m) (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    {J : Type} [Fintype J] [DecidableEq J] (e : (J ⊕ J) ≃ Fin n)
    (ht : ∀ j, (univ.filter (fun x =>
      A (e (.inl j)) x = true ∧ A (e (.inr j)) x = true)).card ≤ T)
    (hs : ∀ s : Finset J, s.Nonempty → s.card ≤ 4 → ∀ b : Bool, 8*T ≤
      (univ.filter (fun x => ∀ j ∈ s, A (e (.inl j)) x = b ∧ A (e (.inr j)) x = !b)).card + 3) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine (flows_iff _).mp (Reflection.aligned_table A e ((good_iff _).mpr (by simpa using hc))
    ((charge_iff _).mpr (by simpa using hr)) (k := T) ⟨ht,?_⟩)
  intro s hn hl b
  have h := hs s hn hl b
  simpa only [basket,Finset.card_filter] using h

/-- Perturbations of a single reference cut. The Hamming distances of
the two members of each pair to the reference and its opposite have
sum at most 2T. The half-height h only needs to satisfy h+3 ≥ 12T. -/
theorem clustered {m n T : ℕ} (hm : 0 < m) (hem : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    {J : Type} [Fintype J] (e : (J ⊕ J) ≃ Fin n) (v : Fin m → Bool)
    (hv : 2 * (univ.filter (fun x => v x = true)).card = m)
    (hk : 12*T ≤ m/2+3)
    (hd : ∀ j, (univ.filter fun x => A (e (.inl j)) x ≠ v x).card +
      (univ.filter fun x => A (e (.inr j)) x = v x).card ≤ 2*T) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hg (i) : valid (A i) := (valid_iff _).mpr (by simpa using hc i)
  have he : Fintype.card (Fin m) = 2*(m/2) := by
    rw [Fintype.card_fin]; obtain ⟨d,eq⟩ := hem; omega
  refine (flows_iff _).mp (Reflection.aligned_table A e
    ((good_iff _).mpr (by simpa using hc)) ((charge_iff _).mpr (by simpa using hr)) (k := T) ?_)
  exact Reflection.nearby (fun _ => hg _) (fun _ => hg _) ((valid_iff v).mpr
    (by simpa using hv)) he hk hd


/-- Cancel any chosen collection of pure sites first. On them the two
copies may use different involutions, provided the total signed flow
vanishes. On the remaining demands use only the local loads of the
active pairs. Thus pairs emptied at the first step require no supply.
-/
theorem residual_supply {m n : ℕ} (hm : 0 < m) (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    {J : Type} [Fintype J] [DecidableEq J] (e : (J ⊕ J) ≃ Fin n)
    (C : J → Finset (Fin m)) (g : J → Bool → Fin m → Fin m)
    (hp : ∀ j x, x ∈ C j → A (e (.inl j)) x = A (e (.inr j)) x)
    (hg : ∀ j c x, x ∈ C j → g j c x ∈ C j ∧ g j c (g j c x) = x ∧
      A (e (.inl j)) (g j c x) = !(A (e (.inl j)) x))
    (hz : ∀ x y, ∑ j, ∑ c, (if x ∈ C j ∧ g j c x = y then
      (if A (e (.inl j)) x then (1:ℤ) else -1) else 0) = 0)
    (hs : let d := fun j => (univ.filter (fun x => x ∉ C j ∧
            A (e (.inl j)) x = true ∧ A (e (.inr j)) x = true)).card
          ∀ s : Finset J, s.Nonempty → s.card ≤ 4 → (∀ j ∈ s, 0 < d j) →
            ∀ b : Bool, (∑ j ∈ s, (2*d j - 1)) <
              (univ.filter (fun x => ∀ j ∈ s, A (e (.inl j)) x = b ∧ A (e (.inr j)) x = !b)).card) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let U (j : J) (c : Bool) (x y : Fin m) :=
    if x ∈ C j then net (A (e (.inl j))) (g j c) x y else 0
  refine (flows_iff _).mp (Reflection.residual_table A e
    ((good_iff _).mpr (by simpa using hc)) ((charge_iff _).mpr (by simpa using hr))
    ⟨C,fun j => U j true + U j false,⟨hp,?_,?_⟩,?_⟩)
  · intro j
    refine ⟨_,_,⟨g j true,hg j true,fun _ _ => rfl⟩,?_,rfl⟩
    refine ⟨g j false,?_,?_⟩
    · intro x hx
      obtain ⟨h1,h2,h3⟩ := hg j false x hx
      exact ⟨h1,h2,by dsimp only; rw [← hp j _ h1,← hp j _ hx,h3]⟩
    intro x y
    by_cases h : x ∈ C j
    · simp [U,net,vec,h,hp j x h]
    simp [U,h]
  · funext x y
    simp only [Finset.sum_apply,Pi.add_apply,Pi.zero_apply]
    rw [← hz x y]
    apply sum_congr rfl
    intro j _
    by_cases hx : x ∈ C j <;> simp [U,hx,net,vec,sgn]
  intro s hn hl hd b
  simpa only [Reflection.requests,basket,Finset.card_filter] using hs s hn hl hd b

/-! ### Sparse integer covers

A multiplicity is placed on each allowed transition. The constraints are
cell degrees and equality of opposite transition totals. Maximize the sum
of squares among covers of a fixed degree. In the entire integer box below
a maximizer, cell degrees together with signed totals determine every
subcollection. This implies a linear, degree-independent support bound.
-/

namespace Integral

section Counting

variable {X Y : Type} [Fintype Y] [DecidableEq Y]

private theorem geometric (s : Finset (Y → ℕ)) :
    ∑ v ∈ s, ((3:ℚ)/4)^(∑ y, v y) ≤ 4^Fintype.card Y := by
  let d := s.sup fun v => ∑ y, v y
  let q := (3:ℚ)/4
  have sub : s ⊆ Fintype.piFinset (fun _ => range (d+1)) := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro y
    exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (f := v)
      (fun _ _ => Nat.zero_le _) (mem_univ y)).trans (le_sup (f := fun v => ∑ y, v y) hv)))
  have hr : (∑ i ∈ range (d+1), q^i) ≤ 4 := by
    have h := geom_sum_mul q (d+1)
    have hn : 0 ≤ q^(d+1) := by unfold q; positivity
    unfold q at *
    linarith
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
  simp only [← prod_pow_eq_pow_sum]
  rw [sum_prod_piFinset (range (d+1)) (fun (_ : Y) i => q^i),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold q; positivity) hr _

/-- For three-incidence signatures the choice q=3/4 gives
(1+q³)^4 > 1/(1-q), hence fewer than four terms per statistic on average. -/
private theorem sparse_image (s : Finset X) (F : Finset X → Y → ℕ)
    (hi : Set.InjOn F ↑s.powerset) (he : ∀ t ∈ s.powerset, (∑ y, F t y) = 3*t.card) :
    s.card ≤ 4 * Fintype.card Y := by
  let q := (3:ℚ)/4
  have h := geometric (s.powerset.image F)
  rw [sum_image hi] at h
  have hu : (1+q^3)^s.card ≤ 4^Fintype.card Y := by
    rw [← prod_const,prod_one_add (f := fun _ => q^3)]
    apply le_trans _ h
    exact le_of_eq (sum_congr rfl fun t ht => by rw [he t ht,pow_mul,prod_const])
  have hx : (1+q^3)^4 ≥ 4 := by norm_num [q]
  have hl : 1 < 1+q^3 := by norm_num [q]
  apply (pow_le_pow_iff_right₀ hl).mp
  rw [pow_mul]
  exact hu.trans (pow_le_pow_left₀ (by norm_num) hx _)

end Counting


private abbrev Transfer (I R : Type) := I × R × R → ℕ

private def legal (A : I → R → Bool) (w : Transfer I R) :=
  ∀ i x y, 0 < w (i,x,y) → A i x = true ∧ A i y = false

section Arithmetic

variable [Fintype I] [Fintype R]

private def degree (w : Transfer I R) (i : I) (x : R) :=
  ∑ y, (w (i,x,y) + w (i,y,x))

private def traffic (w : Transfer I R) (x y : R) := ∑ i, w (i,x,y)

private def cover (A : I → R → Bool) (d : ℕ) (w : Transfer I R) :=
  legal A w ∧ (∀ i x, degree w i x = d) ∧ ∀ x y, traffic w x y = traffic w y x

private def tight (w : Transfer I R) :=
  ∀ u v : Transfer I R, u ≤ w → v ≤ w → (∀ i x, degree u i x = degree v i x) →
    (∀ x y, traffic u x y + traffic v y x = traffic v x y + traffic u y x) → u = v

private def score (w : Transfer I R) := ∑ z, (w z)^2

private def active (w : Transfer I R) := univ.filter (fun z => 0 < w z)

variable {A : I → R → Bool} {w u v : Transfer I R} {d : ℕ}

omit [Fintype I] in
private theorem degree_add (w u : Transfer I R) (i x) :
    degree (w+u) i x = degree w i x + degree u i x := by
  simp only [degree,Pi.add_apply,sum_add_distrib]
  ac_rfl

omit [Fintype R] in
private theorem traffic_add (w u : Transfer I R) (x y) :
    traffic (w+u) x y = traffic w x y + traffic u x y :=
  sum_add_distrib

private theorem move (hw : cover A d w) (hu : u ≤ w) (hv : v ≤ w)
    (hd : ∀ i x, degree u i x = degree v i x)
    (ht : ∀ x y, traffic u x y + traffic v y x = traffic v x y + traffic u y x) :
    cover A d (w-u+v) := by
  have he : w-u+u = w := tsub_add_cancel_of_le hu
  refine ⟨?_,?_,?_⟩
  · intro i x y h
    have hh : v (i,x,y) ≤ w (i,x,y) := hv _
    simp only [Pi.add_apply,Pi.sub_apply] at h
    exact hw.1 i x y (by omega)
  · intro i x
    rw [degree_add,← hd,← degree_add,he,hw.2.1]
  intro x y
  have hh := hw.2.2 x y
  rw [← he,traffic_add,traffic_add] at hh
  rw [traffic_add,traffic_add]
  have := ht x y
  omega

private theorem peak_tight (hw : cover A d w)
    (maximal : ∀ f, cover A d f → score f ≤ score w) : tight w := by
  intro u v hu hv hd ht
  have h1 := maximal _ (move hw hu hv hd ht)
  have h2 := maximal _ (move hw hv hu (fun i x => (hd i x).symm) (fun x y => (ht x y).symm))
  let a := w-u+v
  let b := w-v+u
  have eq (x) : (a x)^2 + (b x)^2 = (w x)^2 + (w x)^2 + ((u x-v x)^2 + (u x-v x)^2) +
      ((v x-u x)^2 + (v x-u x)^2) := by
    have h := hu x
    have h' := hv x
    simp only [a,b,Pi.add_apply,Pi.sub_apply]
    rcases le_total (u x) (v x) with he|he
    · obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le he
      obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le h'
      rw [show w x-u x = t+r by omega,show w x-v x = r by omega,
        show u x-v x = 0 by omega,show v x-u x = t by omega,f,e]
      ring
    obtain ⟨t,e⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨r,f⟩ := Nat.exists_eq_add_of_le h
    rw [show w x-v x = t+r by omega,show w x-u x = r by omega,
      show v x-u x = 0 by omega,show u x-v x = t by omega,f,e]
    ring
  have h3 : score a + score b = score w + score w +
      (score (u-v) + score (u-v)) + (score (v-u) + score (v-u)) := by
    unfold score
    simp only [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => eq x)
  have ha : score a ≤ score w := h1
  have hb : score b ≤ score w := h2
  funext x
  have hm (z : Transfer I R) : z x ^ 2 ≤ score z :=
    single_le_sum (f := fun t => (z t)^2) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have h4 := hm (u-v)
  have h5 := hm (v-u)
  simp only [Pi.sub_apply] at h4 h5
  have l1 : (u x-v x)^2 = 0 := by omega
  have l2 : (v x-u x)^2 = 0 := by omega
  simp only [sq_eq_zero_iff] at l1 l2
  omega


private theorem peak (ex : ∃ f, cover A d f) :
    ∃ w, cover A d w ∧ tight w ∧ (∀ f, cover A d f → score f ≤ score w) := by
  classical
  let S : Finset (Transfer I R) := Fintype.piFinset (fun _ => range (d+1))
  let L := S.filter (fun w => cover A d w)
  have mem (w) (h : cover A d w) : w ∈ L := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,h⟩
    rintro ⟨i,x,y⟩
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [← h.2.1 i x]
    exact (Nat.le_add_right _ (w (i,y,x))).trans (single_le_sum
      (f := fun t => w (i,x,t) + w (i,t,x)) (fun _ _ => Nat.zero_le _) (mem_univ y))
  obtain ⟨f,hf⟩ := ex
  obtain ⟨w,hw,h⟩ := exists_max_image L score ⟨f,mem f hf⟩
  have hc : cover A d w := (mem_filter.mp hw).2
  have hm := fun z hz => h z (mem z hz)
  exact ⟨w,hc,peak_tight hc hm,hm⟩

private def signature (w : Transfer I R) : ((I × R) ⊕ (R × R)) → ℕ :=
  Sum.elim (fun e => degree w e.1 e.2) (fun e => traffic w e.1 e.2)

private theorem signature_weight (w : Transfer I R) :
    ∑ y, signature w y = 3 * ∑ x, w x := by
  rw [Fintype.sum_sum_type]
  simp only [signature,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,degree,traffic,
    sum_add_distrib]
  have hs (i) : (∑ x, ∑ y, w (i,y,x)) = ∑ x, ∑ y, w (i,x,y) := sum_comm
  have hr : (∑ x, ∑ y, ∑ i, w (i,x,y)) = ∑ i, ∑ x, ∑ y, w (i,x,y) := by
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun _ _ => sum_comm
  simp only [hs,hr]
  ring


/-- Restricting to an arbitrary selection of transitions forces the
same sparsity estimate using only the statistics touched by them. -/
private def touched [DecidableEq I] [DecidableEq R] (s : Finset (I × R × R)) :=
  univ.filter (fun y => 0 < signature (fun z => if z ∈ s then 1 else 0) y)

private theorem local_bound [DecidableEq I] [DecidableEq R] (h : tight w) (s : Finset (I × R × R)) (hs : s ⊆ active w) :
    s.card ≤ 4 * (touched s).card := by
  classical
  let g : Finset (I × R × R) → Transfer I R := fun t e => if e ∈ t then 1 else 0
  let Y := touched s
  let f := fun t => signature (g t)
  have le (t) (ht : t ∈ s.powerset) : g t ≤ w := by
    intro e
    dsimp only [g]
    split
    next he => exact (mem_filter.mp (hs (mem_powerset.mp ht he))).2
    exact Nat.zero_le _
  have van (t) (ht : t ∈ s.powerset) (y) (hy : y ∉ Y) : f t y = 0 := by
    have hp (a) : g t a ≤ g s a := by
      by_cases he : a ∈ t
      · simp [g,he,mem_powerset.mp ht he]
      simp [g,he]
    have hle : f t y ≤ f s y := by
      cases y with
      | inl z => exact sum_le_sum fun _ _ => Nat.add_le_add (hp _) (hp _)
      | inr z => exact sum_le_sum fun _ _ => hp _
    exact Nat.eq_zero_of_not_pos fun ha =>
      hy (mem_filter.mpr ⟨mem_univ _,ha.trans_le hle⟩)
  let F := fun t (y : Y) => f t y
  have hi : Set.InjOn F ↑s.powerset := by
    intro a ha b hb e
    have he (y) : f a y = f b y := by
      by_cases hy : y ∈ Y
      · exact congrFun e ⟨y,hy⟩
      rw [van a ha y hy,van b hb y hy]
    have hh (x y) : traffic (g a) x y = traffic (g b) x y := he (.inr (x,y))
    have eq := h _ _ (le _ ha) (le _ hb)
      (fun i x => he (.inl (i,x))) (by intros; rw [hh,hh])
    ext z
    have heq := congrFun eq z
    by_cases x : z ∈ a <;> by_cases y : z ∈ b <;> simp [g,x,y] at heq ⊢
  have ha (t) (ht : t ∈ s.powerset) : ∑ y, F t y = 3*t.card := by
    calc
      _ = ∑ y ∈ Y, f t y := (sum_subtype Y (fun x => Iff.rfl) (f t)).symm
      _ = ∑ y, f t y := sum_subset (subset_univ _) (fun y _ hy => van t ht y hy)
      _ = _ := by unfold f;rw [signature_weight];simp [g]
  simpa only [Fintype.card_coe] using sparse_image s F hi ha

private theorem support_bound (h : tight w) :
    (active w).card ≤ 4 * (Fintype.card I * Fintype.card R + Fintype.card R ^ 2) := by
  classical
  have hle := card_le_univ (touched (active w))
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,← sq] at hle
  exact (local_bound h _ (Subset.refl _)).trans (Nat.mul_le_mul_left 4 hle)

section Assignment

variable [DecidableEq I] [DecidableEq R]

private def coords (z : I × R × R) : Finset ((I × R) ⊕ (R × R)) :=
  {.inl (z.1,z.2.1),.inl (z.1,z.2.2),.inr z.2}

private def named (w : Transfer I R) :=
  ∃ f : ↥(active w) ↪ (((I × R) ⊕ (R × R)) × Fin 4), ∀ z, (f z).1 ∈ coords z.val

/-- Each active transition can be charged to one of its two cells or
to its ordered label pair, with at most four charges per coordinate. -/
private theorem assignment (h : tight w) : named w := by
  let N := fun z : ↥(active w) => coords z.val ×ˢ (univ : Finset (Fin 4))
  have hall (s : Finset ↥(active w)) : s.card ≤ (s.biUnion N).card := by
    let t := s.image Subtype.val
    have st : t ⊆ active w := by
      intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact a.property
    have sub : touched t ×ˢ (univ : Finset (Fin 4)) ⊆ s.biUnion N := by
      rintro ⟨y,r⟩ he
      have hv := (mem_filter.mp (mem_product.mp he).1).2
      suffices ∃ z ∈ t, y ∈ coords z by
        obtain ⟨z,hz,hy⟩ := this
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
        exact mem_biUnion.mpr ⟨a,ha,mem_product.mpr ⟨hy,mem_univ r⟩⟩
      cases y with
      | inl e =>
        simp only [signature,Sum.elim_inl,degree] at hv
        obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero hv.ne'
        by_cases h1 : (e.1,e.2,b) ∈ t
        · exact ⟨_,h1,by simp [coords]⟩
        have h2 : (e.1,b,e.2) ∈ t := by by_contra hn;simp [hn,h1] at hb
        exact ⟨_,h2,by simp [coords]⟩
      | inr e =>
        simp only [signature,Sum.elim_inr,traffic] at hv
        obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hv.ne'
        have h1 : (i,e.1,e.2) ∈ t := by by_contra hn;simp [hn] at hi
        exact ⟨_,h1,by simp [coords]⟩
    have he := card_le_card sub
    rw [card_product,card_univ,Fintype.card_fin,mul_comm] at he
    have ht : t.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← ht]
    exact (local_bound h t st).trans he
  obtain ⟨f,hf,hz⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hall
  exact ⟨⟨f,hf⟩,fun z => (mem_product.mp (hz z)).1⟩

end Assignment

end Arithmetic


section Extraction

variable [Fintype R] [DecidableEq R]

/-- Hall's inequality on both copies of the complete label set. -/
private theorem supported {d : ℕ} (hd : 0 < d) (M : R → R → ℕ)
    (hm : ∀ x y, M x y = M y x) (hs : ∀ x, (∑ y, M x y) = d) :
    ∃ f : Equiv.Perm R, ∀ x, 0 < M x (f x) := by
  let B := fun x => univ.filter fun y => 0 < M x y
  have hall (S : Finset R) : S.card ≤ (S.biUnion B).card := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      S.card*d = ∑ x ∈ S, ∑ y ∈ S.biUnion B, M x y := by
        have he (x) (hx : x ∈ S) : (∑ y ∈ S.biUnion B, M x y) = d := by
          rw [← hs x]
          refine sum_subset (subset_univ _) ?_
          intro y _ hy
          exact Nat.eq_zero_of_not_pos (fun h => hy
            (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
        exact (sum_const_nat he).symm
      _ ≤ ∑ y ∈ S.biUnion B, ∑ x, M y x := by
        rw [sum_comm]
        apply sum_le_sum
        intro y _
        rw [sum_congr rfl (fun x _ => hm x y)]
        exact sum_le_sum_of_subset (subset_univ _)
      _ = (S.biUnion B).card*d := sum_const_nat (fun y _ => hs y)
  obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),fun x =>
    (mem_filter.mp (he x)).2⟩

private theorem one_factor {d : ℕ} (hd : 0 < d) {p : R → Bool} (M : R → R → ℕ)
    (hm : ∀ x y, M x y = M y x) (hs : ∀ x, (∑ y, M x y) = d)
    (hk : ∀ x y, 0 < M x y → p y = !p x) :
    ∃ f, across p f ∧ ∀ x, 0 < M x (f x) := by
  obtain ⟨σ,hσ⟩ := supported hd M hm hs
  have hp (x) : 0 < M x (σ.symm x) := by
    rw [hm]
    simpa using hσ (σ.symm x)
  let f := fun x => if p x then σ x else σ.symm x
  refine ⟨f,fun x => ?_,fun x => ?_⟩
  · cases h : p x
    · have he := hk x _ (hp x)
      simp [f,h,he]
    have he := hk x _ (hσ x)
    simp [f,h,he]
  unfold f
  split
  · exact hσ x
  exact hp x

private theorem two_factors {p : R → Bool} (M : R → R → ℕ)
    (hm : ∀ x y, M x y = M y x) (hs : ∀ x, (∑ y, M x y) = 2)
    (hk : ∀ x y, 0 < M x y → p y = !p x) :
    ∃ f g, across p f ∧ across p g ∧
      ∀ x y, M x y = (if f x = y then 1 else 0) + (if g x = y then 1 else 0) := by
  obtain ⟨f,hf,hpos⟩ := one_factor (by decide : 0 < 2) M hm hs hk
  let N := fun x y => M x y - (if f x = y then 1 else 0)
  have eq (x y) : M x y = (if f x = y then 1 else 0) + N x y := by
    by_cases he : f x = y
    · subst y
      have := hpos x
      simp only [N,if_true];omega
    simp [N,he]
  have sym (x y) : N x y = N y x := by
    have iff : f x = y ↔ f y = x :=
      ⟨by rintro rfl;exact (hf _).1,by rintro rfl;exact (hf _).1⟩
    simp only [N,hm x y,iff]
  have sm (x) : ∑ y, N x y = 1 := by
    have hh := hs x
    rw [sum_congr rfl (fun y _ => eq x y),sum_add_distrib] at hh
    simp only [sum_ite_eq,mem_univ,if_true] at hh
    omega
  obtain ⟨g,hg,hg'⟩ := one_factor (by decide : 0 < 1) N sym sm (p := p) (fun x y h =>
    hk x y (by rw [eq]; omega))
  refine ⟨f,g,hf,hg,fun x y => ?_⟩
  rw [eq]
  congr 1
  have hb := sm x
  rw [← add_sum_erase _ _ (mem_univ (g x))] at hb
  have hh := hg' x
  by_cases he : g x = y
  · subst y
    rw [if_pos rfl];omega
  rw [if_neg he]
  have hl := single_le_sum (f := N x) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨Ne.symm he,mem_univ y⟩ : y ∈ univ.erase (g x))
  omega


variable [Fintype I] {A : I → R → Bool} {w : Transfer I R}

private theorem two_layers (h : cover A 2 w) : ∃ f g, doubled A f g := by
  let M := fun i x y => w (i,x,y) + w (i,y,x)
  have sign (i x y) (he : 0 < M i x y) : A i y = !A i x := by
    rcases Nat.add_pos_iff_pos_or_pos.mp he with hn|hn
    · obtain ⟨hh,hk⟩ := h.1 i x y hn
      rw [hh,hk];rfl
    obtain ⟨hh,hk⟩ := h.1 i y x hn
    rw [hh,hk];rfl
  choose f g hf hg he using (fun i => two_factors (M i) (fun x y => Nat.add_comm _ _)
    (h.2.1 i) (sign i))
  refine ⟨f,g,hf,hg,fun x y => ?_⟩
  have val (i) : net (A i) (f i) x y + net (A i) (g i) x y =
      (w (i,x,y) : ℤ) - (w (i,y,x) : ℤ) := by
    have e := he i x y
    dsimp only [M] at e
    cases hx : A i x with
    | false =>
      have hz : w (i,x,y) = 0 := Nat.eq_zero_of_not_pos (fun hn =>
        Bool.false_ne_true (hx.symm.trans (h.1 _ _ _ hn).1))
      simp only [net,vec,sgn,hx,hz]
      split_ifs at * <;> omega
    | true =>
      have hz : w (i,y,x) = 0 := Nat.eq_zero_of_not_pos (fun hn =>
        Bool.false_ne_true ((h.1 _ _ _ hn).2.symm.trans hx))
      simp only [net,vec,sgn,hx,hz]
      split_ifs at * <;> omega
  rw [sum_congr rfl (fun i _ => val i),sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
  exact sub_eq_zero.mpr (congrArg Nat.cast (h.2.2 x y))

omit [DecidableEq R] in
private theorem duplicate (h : cover A 1 w) : cover A 2 (w+w) := by
  refine ⟨?_,fun i x => by rw [degree_add,h.2.1],fun x y => by
    rw [traffic_add,traffic_add,h.2.2 x y]⟩
  intro i x y he
  simp only [Pi.add_apply] at he
  exact h.1 _ _ _ (by omega)

end Extraction


section Start

variable [Fintype I] [Fintype R] {A : I → R → Bool}

/-- The all-ones transition array has degree half the height. -/
private theorem start {k : ℕ} (hm : Fintype.card R = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0) : ∃ w, cover A k w := by
  let w : Transfer I R := fun z => if A z.1 z.2.1 = true ∧ A z.1 z.2.2 = false then 1 else 0
  refine ⟨w,?_,?_,?_⟩
  · intro i x y h
    by_contra hn
    simp [w,hn] at h
  · intro i x
    have hv : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
    unfold degree
    cases hx : A i x
    · simpa [w,hx] using Width.half_card hv hm true
    simpa [w,hx] using Width.half_card hv hm false
  intro x y
  have ht (z) : 2 * (univ.filter (fun i => A i z = true)).card = Fintype.card I :=
    (charge_iff _).mp hz z
  let u := fun i => if A i x = true ∧ A i y = true then 1 else 0
  have a (i) : w (i,x,y)+u i = if A i x = true then 1 else 0 := by
    simp only [w,u]
    cases A i x <;> cases A i y <;> decide
  have b (i) : w (i,y,x)+u i = if A i y = true then 1 else 0 := by
    simp only [w,u]
    cases A i x <;> cases A i y <;> decide
  unfold traffic
  apply Nat.add_right_cancel (m := ∑ i, u i)
  rw [← sum_add_distrib,← sum_add_distrib,sum_congr rfl (fun i _ => a i),
    sum_congr rfl (fun i _ => b i),sum_boole,sum_boole]
  have hx := ht x
  have hy := ht y
  simp only [Nat.cast_id]
  omega

variable {d : ℕ} {w : Transfer I R}

/-- No two proper subarrays have equal net flow and degrees differing
by a positive constant. This is stronger than having no subcover. -/
private def indivisible (w : Transfer I R) (d : ℕ) :=
  ∀ u v : Transfer I R, u ≤ w → v ≤ w →
    (∀ x y, traffic u x y + traffic v y x = traffic v x y + traffic u y x) →
    ∀ c, 0 < c → c < d → ¬∀ i x, degree u i x = degree v i x + c

private theorem shortest (hw : cover A d w)
    (minimal : ∀ t, 0 < t → (∃ z, cover A t z) → d ≤ t) : indivisible w d := by
  intro u v hu hv ht c hc hc' he
  have hh : cover A (d-c) (w-u+v) := by
    have eq : w-u+u = w := tsub_add_cancel_of_le hu
    refine ⟨?_,?_,?_⟩
    · intro i x y h
      have hle : v (i,x,y) ≤ w (i,x,y) := hv _
      simp only [Pi.add_apply,Pi.sub_apply] at h
      exact hw.1 _ _ _ (by omega)
    · intro i x
      have h := hw.2.1 i x
      rw [← eq,degree_add,he] at h
      rw [degree_add];omega
    intro x y
    have h := hw.2.2 x y
    rw [← eq,traffic_add,traffic_add] at h
    rw [traffic_add,traffic_add]
    have := ht x y
    omega
  have := minimal _ (by omega : 0 < d-c) ⟨_,hh⟩
  omega

end Start

end Integral


namespace Integral
section OtherSide

variable [Fintype I] [LinearOrder I] [Fintype R] [DecidableEq R] {A : I → R → Bool}

/-- A second initial degree using the shorter axis, including width ten.
A common matching for every two rows pairs their disagreement sites. -/
private theorem dual_start {k : ℕ} (hn : Fintype.card I = 2*k)
    (hg : good (tab A)) (hz : charge (tab A) = 0) : ∃ w, cover A k w := by
  have ok (i) : valid (A i) := hg _ (Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  choose g h1 h2 using (fun i j => cross_two (ok i) (ok j))
  let f := fun i j => g (min i j) (max i j)
  have sym (i j) : f i j = f j i := by unfold f;rw [min_comm,max_comm]
  have hf (i j) : across (A i) (f i j) := by
    rcases le_total i j with e|e
    · simpa only [f,min_eq_left e,max_eq_right e] using h1 i j
    simpa only [f,min_eq_right e,max_eq_left e] using h2 j i
  let D (i j : I) (x y : R) := if A i x = true ∧ A j x = false ∧ f i j x = y then 1 else 0
  have rev (i j x y) : D i j x y = D j i y x := by
    have rel : f j i y = x ↔ f i j x = y := by
      rw [sym j i]
      exact ⟨by rintro rfl;exact (hf _ _ _).1,by rintro rfl;exact (hf _ _ _).1⟩
    by_cases hx : f i j x = y
    · subst y
      have hh := (hf j i x).2
      rw [sym j i] at hh
      simp [D,rel,(hf i j x).2,hh,and_comm]
    simp [D,rel,hx]
  let w : Transfer I R := fun z => ∑ j, D z.1 j z.2.1 z.2.2
  refine ⟨w,?_,?_,?_⟩
  · intro i x y h
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, D i j x y ≠ 0 from h.ne')
    simp only [D,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hj
    exact ⟨hj.1,by rw [← hj.2.2,(hf _ _ _).2,hj.1]; rfl⟩
  · intro i x
    have hv : valid (fun j => A j x) := (valid_iff _).mpr ((charge_iff _).mp hz x)
    have hD (i j) : (∑ y, D i j x y) = if A i x = true ∧ A j x = false then 1 else 0 := by
      cases e : A i x <;> cases e' : A j x <;> simp [D,e,e']
    have hE (i j) : (∑ y, (D i j x y + D i j y x)) =
        if A j x = !A i x then 1 else 0 := by
      rw [sum_add_distrib,sum_congr rfl (fun y _ => rev i j y x),hD,hD]
      cases A i x <;> cases A j x <;> decide
    change ∑ y, ((∑ j, D i j x y) + (∑ j, D i j y x)) = k
    simp only [← sum_add_distrib]
    rw [sum_comm,sum_congr rfl (fun j _ => hE i j),sum_boole]
    exact Width.half_card hv hn (!A i x)
  intro x y
  change (∑ i, ∑ j, D i j x y) = ∑ i, ∑ j, D i j y x
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => rev i j x y

end OtherSide
end Integral

/-! ### An all-orders local replacement using single demands

A collection of single demands with net charge x to z can be fused with
a reverse column. A relay vertex need only occur as a possible break in
the demands. Different vertices can have different witnessing splits.
-/

namespace Relay

variable [Fintype R] [DecidableEq R] {k : ℕ} {x y z a b : R}
  {B S T : Multiset (R → Bool)} {p q : R → Bool}

private inductive strands : Multiset (R → Bool) → Prop
  | nil : strands 0
  | cons {p q : R → Bool} {i j : R} {S : Multiset (R → Bool)} :
    single p q i j → strands S → strands (p ::ₘ q ::ₘ S)

private def oppositeTable (S : Multiset (R → Bool)) :=
  S.map (fun p x => !p x)

omit [DecidableEq R] in
private theorem strands.opp (h : strands S) : strands (oppositeTable S) := by
  induction h with
  | nil => exact .nil
  | @cons p q i j S d _ ih =>
    simp only [oppositeTable, Multiset.map_cons]
    refine .cons (i := j) (j := i) ?_ ih
    obtain ⟨e,f,u,v,w,r,t⟩ := d
    refine ⟨?_,?_,by simp [w],by simp [r],by simp [u],by simp [v],?_⟩
    · simpa only [valid,vec,sgn_neg,sum_neg_distrib,neg_eq_zero] using e
    · simpa only [valid,vec,sgn_neg,sum_neg_distrib,neg_eq_zero] using f
    exact fun x a b => congrArg Bool.not (t x b a)

omit [DecidableEq R] [Fintype R] in
private theorem opposite_charge (S : Multiset (R → Bool)) : charge (oppositeTable S) = -charge S := by
  induction S using Multiset.induction_on with
  | empty => simp [oppositeTable]
  | cons p S ih =>
    unfold oppositeTable at ih
    simp only [oppositeTable,Multiset.map_cons,charge_cons,ih,neg_add]
    funext v
    simp [vec,sgn_neg]

omit [Fintype R] in
private theorem undo {v} (h : v ∈ flows (oppositeTable S)) : -v ∈ flows S := by
  induction S using Multiset.induction_on generalizing v with
  | empty => simpa [oppositeTable] using h
  | cons p S ih =>
    rw [oppositeTable,Multiset.map_cons,flows_cons] at h
    obtain ⟨u,⟨f,hf,rfl⟩,w,hw,rfl⟩ := Set.mem_add.mp h
    rw [flows_cons,neg_add]
    refine Set.mem_add.mpr ⟨_,⟨f,fun x => ⟨(hf x).1,?_⟩,rfl⟩,_,ih hw,?_⟩
    · simpa using congrArg Bool.not (hf x).2
    funext x y
    simp [net,vec,sgn_neg,neg_ite]

private theorem strands.route_all (hc : Fintype.card R = 2*k+2) (h : strands S) :
    Routed k S := by
  induction h with
  | nil => exact .closed charge_nil (by simp)
  | @cons p q i j S d _ ih =>
    rw [show p ::ₘ q ::ₘ S = (p ::ₘ q ::ₘ (0 : Multiset (R → Bool))) + S by simp]
    exact .add (single_ne d) (by simpa only [charge_cons,charge_nil,add_zero] using single_charge d)
      (by simp only [flows_cons,flows_nil,add_zero]
          exact ⟨rich_one hc d,fun _ _ => rich_step hc d⟩) ih

private theorem rich_total (hc : Fintype.card R = 2*k+2) (h : strands S)
    (e : charge S = delta x z) (ne : x ≠ z) : rich k x z (flows S) := by
  have hp : 0 < charge S x := by simp [e,delta,ne]
  obtain ⟨U,T,y,eq,ht,hy,hu,hr⟩ := route (strands.route_all hc h) hp
  have he : y = z := by
    by_contra hn
    simp [e,delta,hn] at hy
    split at hy <;> omega
  subst y
  have hh : charge T = 0 := by
    rw [eq,charge_add,hu] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  have inc : flows U ⊆ flows S := by
    intro v hv
    rw [eq,flows_add]
    exact Set.mem_add.mpr ⟨_,hv,_,ht.balanced hh,add_zero _⟩
  exact ⟨inc hr.1,fun a ha => enough (hr.2.1 a ha)
    (fun _ h => ⟨h.1,h.2.1,inc h.2.2⟩),fun b hb => enough (hr.2.2 b hb)
      (fun _ h => ⟨h.1,h.2.1,inc h.2.2⟩)⟩


private def via (S : Multiset (R → Bool)) (x z y : R) :=
  ∃ B T, S = B+T ∧ strands B ∧ strands T ∧ charge B = delta x y ∧ charge T = delta y z

private theorem through (hc : Fintype.card R = 2*k+2) (hx : x ≠ z)
    (hy : mixed x z y) (ha : mixed x z a) (hn : y ≠ a)
    (v : via S x z y) : fork x z y a ∈ flows S := by
  obtain ⟨U,V,rfl,hu,hv,eu,ev⟩ := v
  have e : charge (oppositeTable U) = delta y x := by
    rw [opposite_charge,eu];funext b;simp [delta]
  have r := rich_total hc hu.opp e hy.1
  have s := rich_total hc hv ev hy.2
  rw [flows_add]
  by_cases e1 : bend y x z a ∈ flows (oppositeTable U)
  · refine Set.mem_add.mpr ⟨_,undo e1,_,s.1,?_⟩
    unfold bend twice fork
    rw [back x y,back x a,back a z]
    abel
  by_cases e2 : bend y z x a ∈ flows V
  · refine Set.mem_add.mpr ⟨_,undo r.1,_,e2,?_⟩
    unfold bend twice fork
    rw [back x y];abel
  obtain ⟨L,hl,pl⟩ := r.2.2 a ⟨hn.symm,ha.1⟩
  obtain ⟨D,hd,pd⟩ := s.2.2 a ⟨hn.symm,ha.2⟩
  have h : ¬ Disjoint L D := by
    intro he
    let W : Finset R := {x,y,z,a}
    have dis : Disjoint (L ∪ D) W := by
      refine disjoint_left.mpr ?_
      intro b hb
      rcases mem_union.mp hb with h|h
      · obtain ⟨⟨n1,n2⟩,n3,ok⟩ := pl _ h
        have n4 : b ≠ z := by rintro rfl;contradiction
        simp [W,n1,n2,n3,n4]
      obtain ⟨⟨n1,n2⟩,n3,ok⟩ := pd _ h
      have n4 : b ≠ x := by rintro rfl;contradiction
      simp [W,n1,n2,n3,n4]
    have h4 : W.card = 4 := by
      simp [W,hx,hy.1.symm,hy.2,ha.1.symm,ha.2.symm,hn]
    have := card_le_univ ((L ∪ D) ∪ W)
    rw [card_union_of_disjoint dis,card_union_of_disjoint he,h4,hc] at this
    omega
  obtain ⟨b,hb,hb'⟩ := not_disjoint_iff.mp h
  refine Set.mem_add.mpr ⟨_,undo (pl b hb).2.2,_,(pd b hb').2.2,?_⟩
  unfold bend fork
  rw [back x y,back x a];abel


/-- Retain the chosen transitions off a closed set of positions. -/
private theorem replace_on {f : R → R} (hf : across q f)
    {s : Finset R} (hs : ∀ t ∈ s, f t ∈ s)
    (he : ∀ t ∉ s, p t = q t) {v w}
    (hp : patch p s v) (hw : w ∈ flows S)
    (hv : Width.restrictNet q f s = v+w) : net q f ∈ flows (p ::ₘ S) := by
  have hc : patch p sᶜ (Width.restrictNet q f sᶜ) := by
    refine ⟨f,?_,?_⟩
    · intro t ht
      have h0 := mem_compl.mp ht
      have h1 : f t ∉ s := fun h => h0 (by simpa only [(hf t).1] using hs _ h)
      exact ⟨mem_compl.mpr h1,(hf t).1,by rw [he _ h1,he _ h0,(hf t).2]⟩
    intro t u
    by_cases h : t ∈ s
    · simp [Width.restrictNet,h]
    simp [Width.restrictNet,h,net,vec,he _ h]
  have h := patch_join hp hc disjoint_compl_right
  rw [union_compl] at h
  rw [flows_cons]
  refine Set.mem_add.mpr ⟨_,patch_finish h,_,hw,?_⟩
  rw [add_right_comm,← hv,← Width.restrict_union disjoint_compl_right,union_compl]
  funext t u
  simp [Width.restrictNet]

private theorem lift_choice {f : R → R} (hf : across q f) (hx : q x = true) (hz : q z = false)
    (hp : p x = false) (hn : p z = true) (he : ∀ t, mixed x z t → p t = q t)
    (hd : twice x z ∈ flows S)
    (hfks : ∀ a b, mixed x z a → mixed x z b → p a = false → p b = true →
      fork x z a b ∈ flows S) : net q f ∈ flows (p ::ₘ S) := by
  have h1 := Width.restrict_pair hf x hx
  by_cases h : f x = z
  · rw [h] at h1
    have pv := patch_arc hn hp
    rw [pair_comm] at pv
    refine replace_on hf ?_ ?_ pv hd ?_
    · intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · simp [h]
      rw [mem_singleton.mp ht,← h,(hf x).1];simp
    · intro t ht
      apply he; simpa [mixed] using ht
    rw [h1,twice,back x z];abel
  let a := f x
  let b := f z
  have qa : q a = false := by unfold a;rw [(hf x).2,hx];rfl
  have qb : q b = true := by unfold b;rw [(hf z).2,hz];rfl
  have fa : f a = x := (hf x).1
  have fb : f b = z := (hf z).1
  have ax : a ≠ x := by intro e;rw [e,hx] at qa;contradiction
  have az : a ≠ z := h
  have bx : b ≠ x := fun e => h ((congrArg f e).symm.trans fb)
  have bz : b ≠ z := by intro e;rw [e,hz] at qb;contradiction
  have ab : a ≠ b := by intro e;rw [e,qb] at qa;contradiction
  have xz : x ≠ z := by intro e;rw [e,hz] at hx;contradiction
  have pa : p a = false := (he a ⟨ax,az⟩).trans qa
  have pb : p b = true := (he b ⟨bx,bz⟩).trans qb
  have h2 := Width.restrict_pair hf b qb
  rw [fb] at h2
  have dis : Disjoint ({x,a} : Finset R) {b,z} := by
    simp [bx,ab.symm,xz.symm,az.symm]
  have pp := patch_join (patch_arc pb hp) (patch_arc hn pa)
    (by simp [bz.symm,xz.symm,ab,ax])
  have eq : ({b,x} : Finset R) ∪ {z,a} = {x,a} ∪ {b,z} := by
    ext; simp only [mem_union,mem_insert,mem_singleton]; apply Iff.of_eq; ac_rfl
  rw [eq] at pp
  refine replace_on hf ?_ ?_ pp (hfks a b ⟨ax,az⟩ ⟨bx,bz⟩ pa pb) ?_
  · intro t ht
    have fx : f x = a := rfl
    have fz : f z = b := rfl
    simp only [mem_union,mem_insert,mem_singleton] at ht
    rcases ht with (rfl|rfl)|(rfl|rfl) <;> simp [fx,fz,fa,fb]
  · intro t ht
    exact he t ⟨by rintro rfl;simp at ht,by rintro rfl;simp at ht⟩
  rw [Width.restrict_union dis,h2]
  change Width.restrictNet q f {x,a} = arc x a at h1
  rw [h1,fork,back x b,back a z]
  abel


/-- A universal replacement of an odd block by one balanced column.
At least one of each pair of opposite exterior signs must be a break vertex. -/
private theorem replacement (hc : Fintype.card R = 2*k+2)
    (hs : strands S) (hu : charge S = delta x z) (hp : valid p)
    (hx : p x = false) (hz : p z = true)
    (reach : ∀ a b, mixed x z a → mixed x z b → p a = false → p b = true →
      via S x z a ∨ via S x z b) :
    ∃ q, valid q ∧ vec q = charge (p ::ₘ S) ∧ choices q ⊆ flows (p ::ₘ S) := by
  have xz : x ≠ z := by intro h;rw [h,hz] at hx; contradiction
  let q := fun t => if t = x then true else if t = z then false else p t
  have he (t) (h : mixed x z t) : p t = q t := by simp [q,h.1,h.2]
  have hq : vec q = charge (p ::ₘ S) := by
    rw [charge_cons,hu]
    funext t
    by_cases h : t = x
    · subst t; simp [vec,q,xz,hx,sgn,delta]
    by_cases h' : t = z
    · subst t;simp [vec,q,h,hz,sgn,delta]
    simp [q,vec,h,h',delta]
  have hv : valid q := by
    unfold valid
    rw [hq,charge_cons,hu]
    simp only [Pi.add_apply,sum_add_distrib,show ∑ t, vec p t = 0 from hp,zero_add,
      delta,sum_sub_distrib]
    simp
  refine ⟨q,hv,hq,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  apply lift_choice hf (by simp [q]) (by simp [q,xz.symm]) hx hz he
    (rich_total hc hs hu xz).1
  intro a b ha hb pa pb
  have ab : a ≠ b := by intro h; rw [h,pb] at pa; contradiction
  rcases reach a b ha hb pa pb with h|h
  · exact through hc xz ha hb ab h
  rw [fork_swap]; exact through hc xz hb ha ab.symm h

end Relay


/-- A block of single-demand pairs and one reverse column may coexist
with seven wholly unrestricted columns if every opposite pair of exterior
signs contains a possible break vertex for the demands. -/
theorem relay_seven {m n : ℕ} (hm : 0 < m) (em : Even m)
    (A : Fin n → Fin m → Bool)
    (hc : ∀ i, 2 * (univ.filter (fun x => A i x = true)).card = m)
    (hr : ∀ x, 2 * (univ.filter (fun i => A i x = true)).card = n)
    {p : Fin m → Bool} {x z : Fin m} {S T : Multiset (Fin m → Bool)}
    (he : tab A = (p ::ₘ S) + T) (ht : T.card ≤ 7)
    (hs : Relay.strands S) (hu : charge S = delta x z) (hx : p x = false) (hz : p z = true)
    (reach : ∀ a b, mixed x z a → mixed x z b → p a = false → p b = true →
      Relay.via S x z a ∨ Relay.via S x z b) :
    ∃ f : Fin n → Fin m → Fin m, (∀ i x, f i (f i x) = x ∧ A i (f i x) = !(A i x)) ∧
      ∀ x y, (univ.filter (fun i => A i x = true ∧ f i x = y)).card =
             (univ.filter (fun i => A i y = true ∧ f i y = x)).card := by
  have hg := (good_iff A).mpr (by simpa using hc)
  have h0 := (charge_iff A).mpr (by simpa using hr)
  rw [he,good_add,good_cons] at hg
  rw [he,charge_add] at h0
  have hcard : Fintype.card (Fin m) = 2*(m/2-1)+2 := by
    obtain ⟨a,ha⟩ := em
    rw [Fintype.card_fin]
    omega
  obtain ⟨q,hq,h1,lift⟩ := Relay.replacement hcard hs hu hg.1.1 hx hz reach
  apply (flows_iff _).mp
  rw [he]
  apply contract lift
  have hy : charge (q ::ₘ T) = 0 := by rw [charge_cons,h1,h0]
  have hG := (good_cons _ _).mpr ⟨hq,hg.2⟩
  let L := q ::ₘ T
  have hl : L.card = T.card+1 := Multiset.card_cons _ _
  obtain ⟨B,hb⟩ := as_table L
  change 0 ∈ flows L
  rw [← hb]
  have hB : good (tab B) := by rw [hb];exact hG
  have hzB : charge (tab B) = 0 := by rw [hb];exact hy
  have ev : Even L.card := by
    have h := (charge_iff B).mp hzB ⟨0,hm⟩
    rw [Fintype.card_fin] at h
    exact ⟨_,by rw [← h,two_mul]⟩
  let C := fun t i => B i t
  have hf := small (m := L.card) (by omega) ev (by omega) (tab C)
    ((good_iff _).mpr ((charge_iff B).mp hzB)) ((charge_iff _).mpr ((good_iff B).mp hB))
  exact (flows_iff _).mpr (FourCycles.transpose (A := C) ((flows_iff _).mp hf))

/-! ### The irreducible range

A split can create a ten-column component even though the parent target
excludes dimension ten. Keep it in the terminal range, without assuming
the sibling result. At larger sizes split in both directions.
-/

private def structured {m n : ℕ} (A : Fin n → Fin m → Bool) : Prop :=
  (∃ e : (Fin 4 ⊕ (Fin (n/2-2) ⊕ Fin (n/2-2))) ≃ Fin n,
    (∀ x, ∃ i j, A (e (.inl i)) x ≠ A (e (.inl j)) x) ∧
    ∀ i, (common (A (e (.inr (.inl i)))) (A (e (.inr (.inr i)))) true).card ≤ 1) ∨
  ∃ e : (Fin (n/2) ⊕ Fin (n/2)) ≃ Fin n,
    let p := fun j => A (e (.inl j))
    let q := fun j => A (e (.inr j))
    Reflection.repairable p q ∨
    (∃ r, ∀ i, i ≠ r → (common (p i) (q i) true).card ≤ 1) ∨
      ∃ (l t D T : ℕ) (U : Fin l → Finset (Fin (n/2))) (K : Fin l → Fin (n/2) → ℕ)
        (B : Fin l → Bool) (b : (Fin t × Bool) ↪ Fin l)
        (W : Fin (n/2) → List (Paths.Run (Fin m) (Fin l))), Paths.scheme p q D T U K B b W

private def balancedTable {m n : ℕ} (A : Fin n → Fin m → Bool) :=
  good (tab A) ∧ charge (tab A) = 0

private def flip {m n : ℕ} (A : Fin n → Fin m → Bool) := fun x i => A i x

/-- No proper block can be shortened by a balanced-column replacement
with the same charge and allowing all its matchings to be lifted. -/
private def reduced {R : Type} [Fintype R] [DecidableEq R] (S : Multiset (R → Bool)) :=
  atom S ∧ ∀ B < S, ∀ T : Multiset (R → Bool), good T → charge T = charge B →
    flows T ⊆ flows B → B.card ≤ T.card

/-- In a reduced table any such reverse column forces opposite exterior
signs for which neither position is a possible break vertex. -/
private theorem reduced.obstruction {R : Type} [Fintype R] [DecidableEq R]
    {U S : Multiset (R → Bool)} {k : ℕ} {p : R → Bool} {x z : R}
    (h : reduced U) (hc : Fintype.card R = 2*k+2) (hlt : p ::ₘ S < U)
    (hs : Relay.strands S) (hu : charge S = delta x z) (hp : valid p)
    (hx : p x = false) (hz : p z = true) :
    ∃ a b, mixed x z a ∧ mixed x z b ∧ p a = false ∧ p b = true ∧
      ¬ Relay.via S x z a ∧ ¬ Relay.via S x z b := by
  by_contra! bad
  have reach (a b) (ha : mixed x z a) (hb : mixed x z b) (pa : p a = false)
      (pb : p b = true) : Relay.via S x z a ∨ Relay.via S x z b :=
    or_iff_not_imp_left.mpr (bad a b ha hb pa pb)
  obtain ⟨q,hq,he,hf⟩ := Relay.replacement hc hs hu hp hx hz reach
  have hh := h.2 _ hlt (q ::ₘ 0) (by simp [hq,good])
    (by rw [charge_cons,charge_nil,add_zero,he]) (by rw [flows_cons,flows_nil,add_zero];exact hf)
  have hn : x ≠ z := by intro e;rw [e,hz] at hx;contradiction
  have hh' : 0 < charge S x := by simp [hu,delta,hn]
  have hs' := Multiset.card_pos.mpr (show S ≠ 0 by rintro rfl;simp at hh')
  simp only [Multiset.card_cons,Multiset.card_zero] at hh
  omega

private def core {m n : ℕ} (A : Fin n → Fin m → Bool) : Prop :=
  12 ≤ m ∧ 10 ≤ n ∧ (n = 10 ∨ m ≤ n) ∧ Even m ∧ Even n ∧ balancedTable A ∧
    reduced (tab A) ∧ (12 ≤ n → reduced (tab (flip A))) ∧
    ¬ structured A ∧ ¬ structured (flip A) ∧
    (∀ i, crossing A i) ∧ (∀ x, crossing (flip A) x) ∧
    n^2 < min (m^13) (4*m^12*Nat.log 2 m) ∧
    m^2 < min (n^13) (4*n^12*Nat.log 2 n)

section Minimum

variable {m n : ℕ} {A : Fin n → Fin m → Bool}

private theorem balancedTable.symm (h : balancedTable A) : balancedTable (flip A) :=
  ⟨(good_iff _).mpr ((charge_iff _).mp h.2),(charge_iff _).mpr ((good_iff _).mp h.1)⟩

private theorem balancedTable.even (h : balancedTable A) (hm : 0 < m) : Even n := by
  have he := (charge_iff A).mp h.2 ⟨0,hm⟩
  rw [Fintype.card_fin] at he
  exact ⟨_,by rw [← he,two_mul]⟩

private theorem symm_solve (h : 0 ∈ flows (tab (flip A))) : 0 ∈ flows (tab A) :=
  (flows_iff _).mpr (FourCycles.transpose (A := flip A) ((flows_iff _).mp h))

private theorem apply_structure (h : balancedTable A) (hm : 0 < m) (hem : Even m)
    (hs : structured A) : 0 ∈ flows (tab A) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases hs with ⟨e,hv,hp⟩ | ⟨e,hs⟩
  · exact (flows_iff _).mpr (four_unrestricted hm hem A
      (by simpa using (good_iff A).mp h.1) (by simpa using (charge_iff A).mp h.2) e hv hp)
  dsimp only at hs
  rcases hs with halign|⟨r,hp⟩|⟨l,t,D,T,U,K,B,b,W,hd⟩
  · exact Reflection.residual_table A e h.1 h.2 halign
  · have eq : Fintype.card (Fin m) = 2 * (m/2 - 1) + 2 := by
      obtain ⟨u,hu⟩ := hem
      rw [Fintype.card_fin]
      omega
    exact one_free eq A h.1 h.2 e r hp
  · rw [tab_pairs A e]
    exact Paths.polygon_supply (fun j => h.1 _ (Multiset.mem_map.mpr
      ⟨e (.inl j),by simp,rfl⟩)) hd

private def fails (m n : ℕ) : Prop :=
  12 ≤ m ∧ 10 ≤ n ∧ ∃ A : Fin n → Fin m → Bool,
    balancedTable A ∧ 0 ∉ flows (tab A)

private theorem order_failure (h : fails m n) :
    ∃ a b, a+b = m+n ∧ (b = 10 ∨ a ≤ b) ∧ fails a b := by
  obtain ⟨hm,hn,A,ha,hno⟩ := h
  have he := ha.even (by omega)
  by_cases hb : n = 10 ∨ m ≤ n
  · exact ⟨m,n,rfl,hb,hm,hn,A,ha,hno⟩
  obtain ⟨t,ht⟩ := he
  exact ⟨n,m,by omega,by omega,by omega,by omega,flip A,ha.symm,fun e => hno (symm_solve e)⟩

private theorem min_atom (hm : 12 ≤ m) (hn : 10 ≤ n) (ha : balancedTable A)
    (hno : 0 ∉ flows (tab A)) (hmin : ∀ a b, fails a b → m+n ≤ a+b) :
    reduced (tab A) := by
  have solve (S : Multiset (Fin m → Bool)) (hg : good S) (hz : charge S = 0)
      (hs : S.card < n) : 0 ∈ flows S := by
    obtain ⟨C,hc⟩ := as_table S
    have hh : balancedTable C := by unfold balancedTable; rw [hc]; exact ⟨hg,hz⟩
    have he := hh.even (by omega)
    by_cases hb : S.card = 0
    · rw [Multiset.card_eq_zero.mp hb]; simp
    rw [← hc]
    by_cases hl : 10 ≤ S.card
    · by_contra hc'
      have := hmin m S.card ⟨hm,hl,C,hh,hc'⟩
      omega
    apply symm_solve
    obtain ⟨t,ht⟩ := he
    exact small (by omega) ⟨t,ht⟩ (by omega) _ hh.symm.1 hh.symm.2
  have hn' : (tab A).card = n := by simp
  constructor
  case right =>
    intro B hB U hgU hcU hf
    by_contra! hlt
    obtain ⟨V,he⟩ := Multiset.le_iff_exists_add.mp hB.le
    rw [he,Multiset.card_add] at hn'
    have hg := ha.1
    have hz := ha.2
    rw [he,good_add] at hg
    rw [he,charge_add] at hz
    have sol := solve (U+V) ((good_add _ _).mpr ⟨hgU,hg.2⟩)
      (by rw [charge_add,hcU,hz]) (by rw [Multiset.card_add];omega)
    rw [flows_add] at sol
    obtain ⟨a,ha,b,hb,e⟩ := Set.mem_add.mp sol
    apply hno
    rw [he,flows_add]
    exact Set.mem_add.mpr ⟨a,hf ha,b,hb,e⟩
  refine ⟨Multiset.card_pos.mp (by omega),fun S hs hz => ?_⟩
  by_contra hne
  obtain ⟨T,he⟩ := Multiset.le_iff_exists_add.mp hs.le
  have lt := Multiset.card_lt_card hs
  have hl : T.card < n := by
    rw [he,Multiset.card_add] at hn'
    have := Multiset.card_pos.mpr hne
    omega
  obtain ⟨hg,h0⟩ := ha
  rw [he, good_add] at hg
  rw [he,charge_add,hz,zero_add] at h0
  rw [he] at hno
  exact hno (merge (solve S hg.1 hz (by omega)) (solve T hg.2 h0 hl))

private theorem narrow (hm : 0 < m) (em : Even m) (ha : balancedTable A)
    (hno : 0 ∉ flows (tab A)) : n^2 < min (m^13) (4*m^12*Nat.log 2 m) := by
  apply lt_min
  · by_contra! h
    exact hno ((flows_iff _).mpr (wide_square hm h em A
      (by simpa using (good_iff A).mp ha.1) (by simpa using (charge_iff A).mp ha.2)))
  · by_contra! h
    exact hno ((flows_iff _).mpr (wide_logarithmic hm h em A
      (by simpa using (good_iff A).mp ha.1) (by simpa using (charge_iff A).mp ha.2)))

private theorem core_suffices
    (hcore : ∀ a b, ∀ B : Fin b → Fin a → Bool, core B → 0 ∈ flows (tab B))
    (hm : 12 ≤ m) (hn : 10 ≤ n) (ha : balancedTable A) : 0 ∈ flows (tab A) := by
  classical
  by_contra hbad
  have ex : ∃ sz, ∃ a b, a+b = sz ∧ fails a b := ⟨_,m,n,rfl,hm,hn,A,ha,hbad⟩
  obtain ⟨u,v,he,hf⟩ := Nat.find_spec ex
  obtain ⟨a,b,hab,ho,ha',hb',B,hB,hno⟩ := order_failure hf
  have hmin (c d) (h : fails c d) : a+b ≤ c+d :=
    by rw [hab,he]; exact Nat.find_min' ex ⟨c,d,rfl,h⟩
  have hflip : 0 ∉ flows (tab (flip B)) := fun h => hno (symm_solve h)
  have ea := hB.symm.even (by omega)
  have eb := hB.even (by omega)
  apply hno
  refine hcore a b B ⟨ha',hb',ho,ea,eb,hB,min_atom ha' hb' hB hno hmin,?_,?_,?_,?_,?_,
    narrow (by omega) ea hB hno, narrow (by omega) eb hB.symm hflip⟩
  · exact fun h => min_atom h (by omega) hB.symm hflip
      (fun c d hcd => by rw [add_comm b a]; exact hmin c d hcd)
  · exact fun h => hno (apply_structure hB (by omega) ea h)
  · exact fun h => hflip (apply_structure hB.symm (by omega) eb h)

  · exact fun i => by_contra fun h => hno (laminar_solution hB.1 hB.2 (a := i) h)
  · exact fun x => by_contra fun h => hflip (laminar_solution hB.symm.1 hB.symm.2 (a := x) h)

end Minimum

/-- The fractional cut constraints in the same order as the table. -/
private def blossoms {m n : ℕ} (A : Fin n → Fin m → Bool) : Prop :=
  let D := fun i j => univ.filter (fun x => A i x = true ∧ A j x = false)
  let w := fun i j => (1:ℚ)/(((n/2:ℕ):ℚ)*(D i j).card)
  (∀ i x, (∑ j, ((∑ _y ∈ D j i, if x ∈ D i j then w i j else 0) +
    ∑ _y ∈ D i j, if x ∈ D j i then w j i else 0)) = 1) ∧
  ∀ S : Fin n → Fin m → Bool, Odd (∑ i, (univ.filter fun x => S i x = true).card) →
    2 ≤ ∑ i, ∑ j, ∑ x ∈ D i j, ∑ y ∈ D j i,
      if (S i x ^^ S j x) ≠ (S i y ^^ S j y) then w i j else 0

private theorem certified {m n : ℕ} {A : Fin n → Fin m → Bool}
    (h : core A) : blossoms A := by
  obtain ⟨_,hn,_,em,en,ha,_⟩ := h
  obtain ⟨t,ht⟩ := en
  apply OddCut.edmonds_odd_cuts (n/2) (by omega) (by simp; omega)
    (by simpa using em) A ((good_iff _).mp ha.1)
  intro x
  have h1 := (charge_iff A).mp ha.2 x
  rw [Fintype.card_fin] at h1
  omega

private theorem reduce_degree {m n : ℕ} {A : Fin n → Fin m → Bool}
    (h : core A)
    (step : ∀ d : ℕ, 3 ≤ d → 2*d ≤ min m n → ∀ w : Integral.Transfer (Fin n) (Fin m),
      Integral.cover A d w → Integral.tight w → Integral.indivisible w d →
      Integral.named w → (Integral.active w).card ≤ 4*(n*m + m^2) →
        (∃ t, 0 < t ∧ t < d ∧ ∃ z, Integral.cover A t z) ∨
        (∃ z, Integral.cover A d z ∧ Integral.score w < Integral.score z)) :
    ∃ f g, doubled A f g := by
  classical
  obtain ⟨hm,hn,_,em,en,ha,_⟩ := h
  obtain ⟨j,hj⟩ := em
  obtain ⟨k,hk⟩ := en
  let P := fun d => 0 < d ∧ ∃ w, Integral.cover A d w
  have h1 : P j := ⟨by omega,Integral.start (by simp;omega) ha.1 ha.2⟩
  have h2 : P k := ⟨by omega,Integral.dual_start (by simp;omega) ha.1 ha.2⟩
  have ex : ∃ d, P d := ⟨j,h1⟩
  let d := Nat.find ex
  obtain ⟨hd,hw⟩ := show P d from Nat.find_spec ex
  have minD (t) (ht : P t) : d ≤ t := Nat.find_min' ex ht
  have hle : 2*d ≤ min m n := by
    have hu := minD j h1
    have hv := minD k h2
    omega
  obtain ⟨w,hc,ht,hmax⟩ := Integral.peak hw
  by_cases hh : 3 ≤ d
  · have hi := Integral.shortest hc (fun t h z => minD t ⟨h,z⟩)
    rcases step d hh hle w hc ht hi (Integral.assignment ht)
      (by simpa using Integral.support_bound ht) with
      ⟨t,hp,hl,z⟩|⟨z,hz,he⟩
    · exact (hl.not_ge (minD t ⟨hp,z⟩)).elim
    exact (he.not_ge (hmax z hz)).elim
  rcases show d = 1 ∨ d = 2 by omega with he|he
  · rw [he] at hc
    exact Integral.two_layers (Integral.duplicate hc)
  rw [he] at hc
  exact Integral.two_layers hc


end CutFlow

namespace OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1_H2_R1

open Finset CutFlow
open scoped Pointwise

/-- In a sparse cover of degree at least three, either decrease
the positive degree, or increase the sum of squares at that degree.
Only transitions on the original cuts are allowed. Existing edges can
be reassigned. Both the degree and the support have explicit bounds. -/
def H1 : Prop :=
  ∀ m n, ∀ A : Fin n → Fin m → Bool, core A → blossoms A →
    ∀ d : ℕ, 3 ≤ d → 2*d ≤ min m n → ∀ w : Integral.Transfer (Fin n) (Fin m),
      Integral.cover A d w → Integral.tight w → Integral.indivisible w d →
      Integral.named w → (Integral.active w).card ≤ 4*(n*m + m^2) →
        (∃ t, 0 < t ∧ t < d ∧ ∃ z, Integral.cover A t z) ∨
        (∃ z, Integral.cover A d z ∧ Integral.score w < Integral.score z)

/-- Remove an obstruction to integral rounding. The signs in rigidity
are constant on each alternating component of the two matchings.
Only when *no* signed subcollection cancels is a new trade needed.
The trade has to improve the overlap, not necessarily finish the job. -/
def H2 : Prop :=
  ∀ m n, ∀ A : Fin n → Fin m → Bool, core A →
    ∀ f g : Fin n → Fin m → Fin m, doubled A f g → f ≠ g → rigid A f g →
      ∃ u v : Fin n → Fin m → Fin m, doubled A u v ∧
        (changes u v).card < (changes f g).card

theorem main : H1 → H2 → OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1.H2 := by
  intro h₁ h₂ m n hm hmn h10 _ em _ A hc hr
  have ha : balancedTable A := ⟨(good_iff A).mpr (by simpa using hc),
    (charge_iff A).mpr (by simpa using hr)⟩
  apply (flows_iff _).mp
  by_cases h : m ≤ 8
  · exact small hm em h _ ha.1 ha.2
  obtain ⟨k,hk⟩ := em
  refine core_suffices ?_ (by omega) (by omega) ha
  intro a b B hB
  obtain ⟨f,g,hd,hmin,hri⟩ := minimize_double (reduce_degree hB (h₁ a b B hB (certified hB)))
  by_cases he : f = g
  · subst g
    exact equal_layers hd
  obtain ⟨u,v,hu,lt⟩ := h₂ a b B hB f g hd he hri
  exact (not_lt_of_ge (hmin _ _ hu) lt).elim

end OMA.R_brualdi_shen_directed_four_cycle_decomposition_R1_H2_R1
