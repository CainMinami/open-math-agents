import OMAStatements.S_mo_308706_c2

namespace Counter308706
open OMA.S_mo_308706_c2 Subgroup
open scoped commutatorElement


/- S₄ in lexicographic order of the image tuples, sorted stably into
V₄, A₄ ∖ V₄, (01)V₄, and the rest. Each table entry occupies five bits,
least significant first, in row-major order. -/
def P := Fin 24
instance : Fintype P := inferInstanceAs (Fintype (Fin 24))
instance : DecidableEq P := inferInstanceAs (DecidableEq (Fin 24))
def checkAll (p : Fin 24 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  inferInstance

instance (p : P → Prop) [d : DecidablePred p] : Decidable (∀ x, p x) :=
  @checkAll p d

def idx (x : P) : ℕ := (show Fin 24 from x).val
def elt (i : ℕ) : P := (⟨i % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24)
def table : ℕ :=
  0x152209943220eb646ae6cacf85277408272006b498aaa39b3831f7aca3658c0438448514c9bbd909b5d4b465509943015223ac886cacf646ae9de14124a01a8c1411677562c7da4da42f32006b408272a926831f7a39b38dab23844858c04325459b5d4bbd90956d11a8c1124a059d047da4d7562cbce9031c854a16a0804394e11ad2f66b1cf290e652d09004628c272b5e95635ee52d09290e618801b5e958c2727b98d4a16a31c8510c20ad2f694e1173dacab991935f6a4277488053046a410eb6ce8e642ef9563609d0201163324aa642ef6ce8e8da550116309d022a8c9b3db28b1d5bce1450c262804959c888b1d5b3db2852f32804950c26221677de0c7526db46b21ac80120e1515267526d7de0cacad1120e11ac8049945935f6ab9919de903046a488053ad0484653a56d7635cf214c74254b004439ca30bdab46b1ee398a45a92808062a56d78465373d8d4254b214c710c01bdab49ca307b9ac5a928398a418820
def inverses : ℕ := 0xbcab3a5a3073dac49d665208518820
def x : P := elt 13

def entry (t i : ℕ) := elt ((t >>> (5 * i)) % 32)
def prod (a b : P) := entry table (idx a * 24 + idx b)
def rev (a : P) := entry inverses (idx a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
instance : Group P where
  mul := prod
  one := elt 0
  inv := rev
  mul_assoc := by change ∀ a b c, prod (prod a b) c = prod a (prod b c); decide +kernel
  one_mul := by change ∀ a, prod (elt 0) a = a; decide +kernel
  mul_one := by change ∀ a, prod a (elt 0) = a; decide +kernel
  inv_mul_cancel := by change ∀ a, prod (rev a) a = elt 0; decide +kernel

def small (a : P) := idx a < 4
def evenP (a : P) := idx a < 12
def two (a : P) := idx a < 4 ∨ 12 ≤ idx a ∧ idx a < 16

def V : Subgroup P where
  carrier := {a | small a}
  one_mem' := by change small 1; unfold small; decide +kernel
  mul_mem' := by
    change ∀ {a b : P}, small a → small b → small (a * b)
    unfold small
    decide +kernel
  inv_mem' := by
    change ∀ {a : P}, small a → small a⁻¹
    unfold small
    decide +kernel

def A : Subgroup P where
  carrier := {a | evenP a}
  one_mem' := by change evenP 1; unfold evenP; decide +kernel
  mul_mem' := by
    change ∀ {a b : P}, evenP a → evenP b → evenP (a * b)
    unfold evenP
    decide +kernel
  inv_mem' := by
    change ∀ {a : P}, evenP a → evenP a⁻¹
    unfold evenP
    decide +kernel

def D : Subgroup P where
  carrier := {a | two a}
  one_mem' := by change two 1; unfold two; decide +kernel
  mul_mem' := by
    change ∀ {a b : P}, two a → two b → two (a * b)
    unfold two
    decide +kernel
  inv_mem' := by
    change ∀ {a : P}, two a → two a⁻¹
    unfold two
    decide +kernel

instance : V.Normal where
  conj_mem := by
    change ∀ a : P, small a → ∀ g : P, small (g * a * g⁻¹)
    unfold small
    decide +kernel

instance : A.Normal where
  conj_mem := by
    change ∀ a : P, evenP a → ∀ g : P, evenP (g * a * g⁻¹)
    unfold evenP
    decide +kernel

lemma extend {K L : Subgroup P} [K.Normal] (h : Series K) (i : K ≤ L)
    (c : ∀ a ∈ L, ∀ b ∈ L, ⁅a,b⁆ ∈ K) : Series L := by
  refine .step h i (by rw [normalizer_eq_top]; exact le_top) ?_
  intro s _ hs
  exact ⟨1, (lowerCentralSeries_mono 1 ((closure_le _).mpr hs)).trans
    (show L.lowerCentralSeries 1 ≤ K from commutator_le.mpr c)⟩

lemma series : Series (⊤ : Subgroup P) := by
  have v : Series V := by
    apply extend .base bot_le
    change ∀ a : P, small a → ∀ b : P, small b → ⁅a,b⁆ = 1
    unfold small
    decide +kernel
  have a : Series A := by
    refine extend v (fun {_} h => lt_trans h (show 4 < 12 by decide)) ?_
    change ∀ a : P, evenP a → ∀ b : P, evenP b → small ⁅a,b⁆
    unfold evenP small
    decide +kernel
  apply extend a le_top
  have h : ∀ a b : P, idx ⁅a,b⁆ < 12 := by decide +kernel
  exact fun a _ b _ => h a b

lemma nil {K : Subgroup P} (h : K ≤ D) : Group.IsNilpotent K := by
  have e : ∀ a : P, two a → a ^ 4 = 1 := by unfold two; decide +kernel
  apply IsPGroup.isNilpotent (p := 2)
  intro a
  exact ⟨2, Subtype.ext (e a (h a.property))⟩

lemma vd : V ≤ D := fun {_} h => Or.inl h

/- A nonidentity central element of a normal subgroup commutes with
every conjugate of each member. This forces each member into V₄. -/
lemma radical : HirschPlotkin V := by
  refine ⟨inferInstance, fun s _ hs => nil (((closure_le _).mpr hs).trans vd), ?_⟩
  intro N hn hl a ha
  by_contra bad
  have ne : a ≠ 1 := fun e => bad (e.symm ▸ V.one_mem)
  let : Nontrivial N := ⟨⟨⟨a, ha⟩, 1, fun e => ne (congrArg Subtype.val e)⟩⟩
  have : Group.IsNilpotent N := by
    have h := hl N (Set.toFinite _) (Set.Subset.refl _)
    rwa [closure_eq] at h
  apply Group.IsNilpotent.center_ne_bot N
  apply eq_bot_iff.mpr
  intro z hz
  have test : ∀ a z : P, ¬ small a →
      (∀ g : P, (g * a * g⁻¹) * z = z * (g * a * g⁻¹)) → z = 1 := by
    unfold small
    decide +kernel
  apply Subtype.ext
  apply test a z bad
  intro g
  exact congrArg Subtype.val (mem_center_iff.mp hz ⟨_, hn.conj_mem a ha g⟩)

end Counter308706

open Counter308706 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308706_c2.main) := by
  intro claim
  have out : x ∉ V := by change ¬ idx x < 4; decide +kernel
  apply out
  apply claim P series V radical
  intro h hh
  apply nil
  apply (Subgroup.closure_le _).mpr
  have hx : x ∈ D := by change two x; unfold two; decide +kernel
  exact Set.insert_subset (vd hh) (Set.singleton_subset_iff.mpr hx)
