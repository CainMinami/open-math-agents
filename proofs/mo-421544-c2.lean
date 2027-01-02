import OMAStatements.S_mo_421544_c2
import Mathlib

/-!
Proof of mo-421544-c2. The result is Lemma 2.4 of Marek and Srebrny, Gaps in the constructible universe (1973); the
idea (a real of `L_β` that codes `L_β`, definably, and then Cantor's diagonal procedure) is explained in the thread
https://mathoverflow.net/questions/421544 by Andreas Blass, Noah Schweber and the answer
https://mathoverflow.net/a/470327. The details below were worked out for this file.

1. A gap ordinal `β` is greater than `ω`. Over `(L_β, ∈)` with `β > ω` the graph of `Nat.pair` is definable, through
   finite sets of triples, which belong to `L_ω`. So the family `P` of the reals of `L_β` is closed under comprehension
   for formulas with quantifiers over numbers and over `P`, because `β` is a gap ordinal.
2. Hence `P` is closed under recursion along well-founded relations of `P` (`recP`).
3. If `X ∈ P` codes a well-ordering `R`, constructible sets get names (level in the field of `R`, formula, parameters).
   The satisfaction relation of all levels along `R` is one set of numbers `SF`, given by a recursion along `R`, so it
   is in `P`; likewise the relation `NF` saying that a name denotes a given numeral.
4. If the type of `R` were at least `β`, every real of `L_β` would have a name `s`; the diagonal real
   `{s : s ∉ (the set named s)}` is in `P` and has no name, a contradiction.
-/

namespace MS
open FirstOrder OMA.S_mo_421544_c2

abbrev Le (α : Ordinal.{0}) := constructibleLevel α

theorem Le_zero : Le 0 = ∅ := Ordinal.limitRecOn_zero _ _ _
theorem Le_succ (α : Ordinal.{0}) : Le (α + 1) = definablePowerset (Le α) :=
  Ordinal.limitRecOn_add_one _ _ _ _
theorem Le_limit (α : Ordinal.{0}) (h : Order.IsSuccLimit α) : Le α = ⋃ γ : Set.Iio α, Le γ.1 :=
  Ordinal.limitRecOn_limit _ _ _ _ h

/-! ### Base layer: definability over `(M, ∈)` -/

section base
variable {M : Set ZFSet.{0}}

/-- definable with parameters, in infinitely many variables -/
def Bd (φ : (ℕ → M) → Prop) : Prop := (Set.univ : Set M).Definable setLanguage {v | φ v}

def cn (x : M) (v : ℕ → M) : ℕ → M := fun n => Nat.casesOn n x v

theorem Bd.congr {φ ψ : (ℕ → M) → Prop} (h : Bd φ) (e : ∀ v, ψ v ↔ φ v) : Bd ψ := by
  have : ψ = φ := funext fun v => propext (e v)
  rwa [this]

theorem Bd.and {φ ψ : (ℕ → M) → Prop} (h : Bd φ) (k : Bd ψ) : Bd (fun v => φ v ∧ ψ v) :=
  Set.Definable.inter h k
theorem Bd.or {φ ψ : (ℕ → M) → Prop} (h : Bd φ) (k : Bd ψ) : Bd (fun v => φ v ∨ ψ v) :=
  Set.Definable.union h k
theorem Bd.not {φ : (ℕ → M) → Prop} (h : Bd φ) : Bd (fun v => ¬ φ v) :=
  Set.Definable.compl h
theorem Bd.imp {φ ψ : (ℕ → M) → Prop} (h : Bd φ) (k : Bd ψ) : Bd (fun v => φ v → ψ v) :=
  (h.not.or k).congr fun v => by tauto
theorem Bd.iff {φ ψ : (ℕ → M) → Prop} (h : Bd φ) (k : Bd ψ) : Bd (fun v => φ v ↔ ψ v) :=
  ((h.imp k).and (k.imp h)).congr fun v => by tauto
theorem Bd.false : Bd (M := M) (fun _ => False) := Set.definable_empty

theorem Bd.ren {φ : (ℕ → M) → Prop} (h : Bd φ) (r : ℕ → ℕ) : Bd (fun v => φ (fun k => v (r k))) :=
  Set.Definable.preimage_comp r h

theorem Bd.mem (i j : ℕ) : Bd (M := M) (fun v => (v i : ZFSet) ∈ (v j : ZFSet)) := by
  refine Set.definable_iff_exists_formula_sum.2 ?_
  let R : setLanguage.Relations 2 := MemSymbol.mem
  refine ⟨Language.Relations.formula₂ R (Language.Term.var (Sum.inr i)) (Language.Term.var (Sum.inr j)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [Language.Formula.realize_rel₂]
  rfl

theorem Bd.ex {φ : M → (ℕ → M) → Prop} (h : Bd (fun v => φ (v 0) (fun k => v (k+1)))) :
    Bd (fun v => ∃ x, φ x v) := by
  obtain ⟨f, hf⟩ := Set.definable_iff_exists_formula_sum.1 h
  let g : (↥(Set.univ : Set M) ⊕ ℕ) → (↥(Set.univ : Set M) ⊕ ℕ) ⊕ Fin 1 := fun s => match s with
    | .inl a => .inl (.inl a)
    | .inr 0 => .inr 0
    | .inr (k+1) => .inl (.inr k)
  refine Set.definable_iff_exists_formula_sum.2 ⟨(Language.BoundedFormula.relabel (n := 1) (k := 0) g f).ex, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [Language.Formula.Realize, Language.BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  have h1 : (φ x v) ↔ (cn x v) ∈ {v : ℕ → M | φ (v 0) (fun k => v (k+1))} := Iff.rfl
  rw [h1, hf, Set.mem_ofPred_eq, Language.BoundedFormula.realize_relabel, Language.Formula.Realize]
  have e1 : (Sum.elim (Sum.elim (Subtype.val) v) (Fin.snoc default x ∘ Fin.castAdd 0) ∘ g : _ → M)
      = Sum.elim Subtype.val (cn x v) := by
    funext s
    rcases s with a | (_ | k) <;> rfl
  rw [e1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

theorem Bd.all {φ : M → (ℕ → M) → Prop} (h : Bd (fun v => φ (v 0) (fun k => v (k+1)))) :
    Bd (fun v => ∀ x, φ x v) :=
  (Bd.ex (φ := fun x v => ¬ φ x v) h.not).not.congr fun v => by push Not; rfl

theorem Bd.eqc (i : ℕ) (p : M) : Bd (fun v => v i = p) := by
  have := (Set.Definable.singleton (L := setLanguage) p)
  have h2 : (Set.univ : Set M).Definable setLanguage {x : Fin 1 → M | x 0 = p} := by
    refine Set.definable_iff_exists_formula_sum.2 ?_
    refine ⟨Language.Term.equal (Language.Term.var (Sum.inr 0)) (Language.Term.var (Sum.inl ⟨p, Set.mem_univ p⟩)), ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq]
    rw [Language.Formula.realize_equal]
    rfl
  exact Set.Definable.preimage_comp (fun _ : Fin 1 => i) h2

theorem Bd.eq (i j : ℕ) : Bd (M := M) (fun v => v i = v j) := by
  refine Set.definable_iff_exists_formula_sum.2 ?_
  refine ⟨Language.Term.equal (Language.Term.var (Sum.inr i)) (Language.Term.var (Sum.inr j)), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [Language.Formula.realize_equal]
  rfl

theorem Bd.memc (i : ℕ) (p : M) : Bd (M := M) (fun v => (v i : ZFSet) ∈ (p : ZFSet)) :=
  (Bd.ex (φ := fun x v => x = p ∧ (v i : ZFSet) ∈ (x : ZFSet)) ((Bd.eqc 0 p).and (Bd.mem _ _))).congr fun v => by simp

/-- a definable unary predicate carves out an element of the next level -/
theorem Bd.toDef {ψ : M → Prop} (h : Bd (fun v => ψ (v 0))) (x : ZFSet.{0})
    (hx : ∀ z, z ∈ x ↔ ∃ h : z ∈ M, ψ ⟨z, h⟩) : x ∈ definablePowerset M :=
  ⟨{z | ψ z}, Set.Definable.preimage_comp (fun _ : ℕ => (0 : Fin 1)) h, hx⟩

end base

/-! ### Elementary facts about the hierarchy -/

theorem sub_of_def {M : Set ZFSet.{0}} {x : ZFSet.{0}} (h : x ∈ definablePowerset M) {z} (hz : z ∈ x) : z ∈ M := by
  obtain ⟨S, -, h2⟩ := h
  exact ((h2 z).1 hz).1

theorem sub_def {M : Set ZFSet.{0}} (ht : ∀ x ∈ M, ∀ z ∈ x, z ∈ M) : M ⊆ definablePowerset M := by
  intro x hx
  exact (Bd.memc 0 (⟨x, hx⟩ : M)).toDef (ψ := fun z => (z : ZFSet) ∈ x) x
    fun z => ⟨fun h => ⟨ht x hx z h, h⟩, fun ⟨_, h⟩ => h⟩

theorem Le_main (α : Ordinal.{0}) : (∀ x, x ∈ Le α ↔ ∃ γ < α, x ∈ definablePowerset (Le γ)) ∧
    (∀ x ∈ Le α, ∀ z ∈ x, z ∈ Le α) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
  have key : ∀ x, x ∈ Le α ↔ ∃ γ < α, x ∈ definablePowerset (Le γ) := by
    induction α using Ordinal.limitRecOn with
    | zero => intro x; rw [Le_zero]; simp
    | add_one α _ =>
      intro x
      rw [Le_succ]
      constructor
      · intro h; exact ⟨α, by simp, h⟩
      · rintro ⟨γ, hγ, h⟩
        obtain ⟨h1, h2⟩ := ih α (by simp)
        rcases (Order.lt_add_one_iff.1 hγ).eq_or_lt with rfl | hlt
        · exact h
        · exact sub_def h2 ((h1 x).2 ⟨γ, hlt, h⟩)
    | limit α hα _ =>
      intro x
      rw [Le_limit α hα]
      simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio, exists_prop]
      constructor
      · rintro ⟨γ, hγ, h⟩
        obtain ⟨δ, hδ, h⟩ := ((ih γ hγ).1 x).1 h
        exact ⟨δ, hδ.trans hγ, h⟩
      · rintro ⟨γ, hγ, h⟩
        exact ⟨γ + 1, hα.add_one_lt hγ, by rw [Le_succ]; exact h⟩
  refine ⟨key, fun x hx z hz => ?_⟩
  obtain ⟨γ, hγ, h⟩ := (key x).1 hx
  have h3 := sub_of_def h hz
  obtain ⟨δ, hδ, h4⟩ := ((ih γ hγ).1 z).1 h3
  exact (key z).2 ⟨δ, hδ.trans hγ, h4⟩

theorem mem_Le {α : Ordinal.{0}} {x} : x ∈ Le α ↔ ∃ γ < α, x ∈ definablePowerset (Le γ) := (Le_main α).1 x
theorem Le_trans {α : Ordinal.{0}} {x z} (hx : x ∈ Le α) (hz : z ∈ x) : z ∈ Le α := (Le_main α).2 x hx z hz
theorem Le_mono {α β : Ordinal.{0}} (h : α ≤ β) {x} (hx : x ∈ Le α) : x ∈ Le β := by
  obtain ⟨γ, hγ, hx⟩ := mem_Le.1 hx
  exact mem_Le.2 ⟨γ, hγ.trans_le h, hx⟩

theorem insert_Le {α : Ordinal.{0}} {x y} (hx : x ∈ Le α) (hy : y ∈ Le α) : insert x y ∈ Le (α + 1) := by
  rw [Le_succ]
  refine Bd.toDef (ψ := fun z => z = (⟨x, hx⟩ : Le α) ∨ (z : ZFSet) ∈ y)
    ((Bd.eqc 0 _).or (Bd.memc 0 (⟨y, hy⟩ : Le α))) _ fun z => ?_
  rw [ZFSet.mem_insert_iff]
  constructor
  · rintro (rfl | h)
    · exact ⟨hx, .inl rfl⟩
    · exact ⟨Le_trans hy h, .inr h⟩
  · rintro ⟨h, h2 | h2⟩
    · exact .inl (congrArg Subtype.val h2)
    · exact .inr h2

theorem empty_Le_one : (∅ : ZFSet.{0}) ∈ Le 1 := by
  have : (1 : Ordinal.{0}) = 0 + 1 := by simp
  rw [this, Le_succ]
  exact Bd.toDef (ψ := fun _ => False) Bd.false _ fun z => by simp

theorem num_Le (n : ℕ) : numeral n ∈ Le ((n : Ordinal.{0}) + 1) := by
  induction n with
  | zero => simpa [numeral] using empty_Le_one
  | succ n ih => push_cast; exact insert_Le ih ih

theorem num_not_Le (n : ℕ) : numeral n ∉ Le (n : Ordinal.{0}) := by
  induction n with
  | zero => simp [Le_zero]
  | succ n ih =>
    intro h
    push_cast at h
    rw [Le_succ] at h
    exact ih (sub_of_def h (by simp [numeral]))

theorem insert_omega {x y} (hx : x ∈ Le Ordinal.omega0) (hy : y ∈ Le Ordinal.omega0) :
    insert x y ∈ Le Ordinal.omega0 := by
  rw [Le_limit _ Ordinal.isSuccLimit_omega0] at hx hy
  simp only [Set.mem_iUnion, Subtype.exists, Set.mem_Iio, exists_prop] at hx hy
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  have hm : max a b < Ordinal.omega0 := max_lt ha hb
  exact Le_mono (Ordinal.isSuccLimit_omega0.add_one_lt hm).le
    (insert_Le (Le_mono (le_max_left _ _) hx) (Le_mono (le_max_right _ _) hy))

theorem empty_omega : (∅ : ZFSet.{0}) ∈ Le Ordinal.omega0 :=
  Le_mono (by exact_mod_cast (Ordinal.natCast_lt_omega0 1).le) empty_Le_one

theorem num_omega (n : ℕ) : numeral n ∈ Le Ordinal.omega0 := by
  induction n with
  | zero => exact empty_omega
  | succ n ih => exact insert_omega ih ih

theorem mem_omega {x : ZFSet.{0}} : x ∈ ZFSet.omega ↔ ∃ n, x = numeral n := by
  constructor
  · refine Quotient.inductionOn x fun x => ?_
    rintro ⟨⟨n⟩, h⟩
    refine ⟨n, (ZFSet.sound h).trans ?_⟩
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      show insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) = _
      erw [ih]; rfl
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact ZFSet.omega_zero
    | succ n ih => exact ZFSet.omega_succ ih

theorem mem_num {x : ZFSet.{0}} {n : ℕ} : x ∈ numeral n ↔ ∃ m < n, x = numeral m := by
  induction n with
  | zero => simp [numeral]
  | succ n ih =>
    rw [numeral, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨m, h, h2⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨m, by omega, h2⟩
    · rintro ⟨m, h, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact .inr ⟨m, h, h2⟩
      · exact .inl h2

theorem num_mem_num {m n : ℕ} : numeral m ∈ numeral n ↔ m < n := by
  constructor
  · intro h
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with rfl | h2
    · exact ZFSet.mem_irrefl _ h
    · exact ZFSet.mem_asymm h (mem_num.2 ⟨n, h2, rfl⟩)
  · intro h; exact mem_num.2 ⟨m, h, rfl⟩

theorem num_inj {m n : ℕ} (h : numeral m = numeral n) : m = n := by
  rcases lt_trichotomy m n with h1 | h1 | h1
  · have := num_mem_num.2 h1; rw [h] at this; exact (ZFSet.mem_irrefl _ this).elim
  · exact h1
  · have := num_mem_num.2 h1; rw [h] at this; exact (ZFSet.mem_irrefl _ this).elim

end MS

namespace MS
open FirstOrder OMA.S_mo_421544_c2

/-! ### Finite sets and the graph of the pairing function over `L_β`, `β > ω` -/

theorem succ_inj' {x y : ZFSet.{0}} (h : (insert x x : ZFSet) = insert y y) : x = y := by
  have h1 : x ∈ (insert y y : ZFSet) := by rw [← h]; simp
  have h2 : y ∈ (insert x x : ZFSet) := by rw [h]; simp
  rw [ZFSet.mem_insert_iff] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · rcases h2 with h2 | h2
    · exact h2.symm
    · exact (ZFSet.mem_asymm h1 h2).elim

theorem pair_omega {x y} (hx : x ∈ Le Ordinal.omega0) (hy : y ∈ Le Ordinal.omega0) :
    ZFSet.pair x y ∈ Le Ordinal.omega0 := by
  have s1 : ∀ z ∈ Le Ordinal.omega0, ({z} : ZFSet) ∈ Le Ordinal.omega0 := by
    intro z hz
    have : ({z} : ZFSet) = insert z ∅ := by ext w; simp
    rw [this]; exact insert_omega hz empty_omega
  exact insert_omega (s1 x hx) (s1 _ (insert_omega hx (s1 y hy)))

def tri (k : ℕ) : ZFSet.{0} :=
  ZFSet.pair (numeral k) (ZFSet.pair (numeral k.unpair.1) (numeral k.unpair.2))

theorem fin_tri (n : ℕ) : ∃ F ∈ Le Ordinal.omega0, ∀ z, z ∈ F ↔ ∃ k ≤ n, z = tri k := by
  have ht : ∀ k, tri k ∈ Le Ordinal.omega0 := fun k => pair_omega (num_omega _) (pair_omega (num_omega _) (num_omega _))
  induction n with
  | zero =>
    refine ⟨insert (tri 0) ∅, insert_omega (ht 0) empty_omega, fun z => ?_⟩
    simp
  | succ n ih =>
    obtain ⟨F, hF, h⟩ := ih
    refine ⟨insert (tri (n+1)) F, insert_omega (ht _) hF, fun z => ?_⟩
    rw [ZFSet.mem_insert_iff, h]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n+1, le_rfl, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      rcases hk.eq_or_lt with rfl | hk
      · exact .inl h
      · exact .inr ⟨k, by omega, h⟩

def st (p q a b : ℕ) : Prop :=
  (a = p + 1 ∧ a < q ∧ b = q) ∨ (q = p + 1 ∧ a = q ∧ b = 0) ∨ (q < p ∧ a = p ∧ b = q + 1) ∨
    (p = q ∧ a = 0 ∧ b = p + 1)

theorem st_pair {p q a b : ℕ} (h : st p q a b) : Nat.pair a b = Nat.pair p q + 1 := by
  rcases h with ⟨rfl, h, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [Nat.pair, Nat.pair, if_pos h, if_pos (by omega)]; ring
  · rw [Nat.pair, Nat.pair, if_neg (by omega), if_pos (by omega)]; ring
  · rw [Nat.pair, Nat.pair, if_neg (by omega), if_neg (by omega)]; ring
  · rw [Nat.pair, Nat.pair, if_pos (by omega), if_neg (by omega)]; ring

theorem st_ex (p q : ℕ) : ∃ a b, st p q a b := by
  rcases lt_trichotomy p q with h | h | h
  · rcases Nat.lt_or_ge (p+1) q with h2 | h2
    · exact ⟨p+1, q, .inl ⟨rfl, h2, rfl⟩⟩
    · exact ⟨q, 0, .inr (.inl ⟨by omega, rfl, rfl⟩)⟩
  · exact ⟨0, p+1, .inr (.inr (.inr ⟨h, rfl, rfl⟩))⟩
  · exact ⟨p, q+1, .inr (.inr (.inl ⟨h, rfl, rfl⟩))⟩

theorem st_unpair (k : ℕ) : st k.unpair.1 k.unpair.2 (k+1).unpair.1 (k+1).unpair.2 := by
  obtain ⟨a, b, h⟩ := st_ex k.unpair.1 k.unpair.2
  have := st_pair h
  rw [Nat.pair_unpair] at this
  rw [← this, Nat.unpair_pair]
  exact h

section graph
variable {β : Ordinal.{0}}

def isSucc (x y : Le β) : Prop := ∀ t : Le β, (t : ZFSet) ∈ (x : ZFSet) ↔ (t = y ∨ (t : ZFSet) ∈ (y : ZFSet))
def isE (x : Le β) : Prop := ∀ t : Le β, ¬ (t : ZFSet) ∈ (x : ZFSet)
def isUp (z x y : Le β) : Prop := ∀ t : Le β, (t : ZFSet) ∈ (z : ZFSet) ↔ (t = x ∨ t = y)
def isOp (z x y : Le β) : Prop := ∃ p q : Le β, isUp p x x ∧ isUp q x y ∧ isUp z p q
def inT (F k a b : Le β) : Prop := ∃ w z : Le β, isOp w a b ∧ isOp z k w ∧ (z : ZFSet) ∈ (F : ZFSet)
def stp (p q a b : Le β) : Prop :=
  (isSucc a p ∧ (a : ZFSet) ∈ (q : ZFSet) ∧ b = q) ∨ (isSucc q p ∧ a = q ∧ isE b) ∨
    ((q : ZFSet) ∈ (p : ZFSet) ∧ a = p ∧ isSucc b q) ∨ (p = q ∧ isE a ∧ isSucc b p)
def goodF (F : Le β) : Prop := ∀ k a b : Le β, inT F k a b →
  (isE k ∧ isE a ∧ isE b) ∨ ∃ k' a' b' : Le β, inT F k' a' b' ∧ isSucc k k' ∧ stp a' b' a b
def prM (a b c : Le β) : Prop := ∃ F : Le β, goodF F ∧ inT F c a b

theorem extM {x : Le β} {y : ZFSet.{0}} (hy : ∀ t ∈ y, t ∈ Le β)
    (h : ∀ t : Le β, (t : ZFSet) ∈ (x : ZFSet) ↔ (t : ZFSet) ∈ y) : (x : ZFSet) = y := by
  ext z
  constructor
  · intro hz; exact (h ⟨z, Le_trans x.2 hz⟩).1 hz
  · intro hz; exact (h ⟨z, hy z hz⟩).2 hz

theorem isSucc_iff {x y : Le β} : isSucc x y ↔ (x : ZFSet) = insert (y : ZFSet) (y : ZFSet) := by
  constructor
  · intro h
    refine extM ?_ fun t => ?_
    · intro t ht
      rcases ZFSet.mem_insert_iff.1 ht with rfl | h
      · exact y.2
      · exact Le_trans y.2 h
    · rw [h t, ZFSet.mem_insert_iff, Subtype.ext_iff]
  · intro h t
    rw [h, ZFSet.mem_insert_iff, Subtype.ext_iff]

theorem isE_iff {x : Le β} : isE x ↔ (x : ZFSet) = ∅ := by
  constructor
  · intro h
    exact extM (by simp) fun t => by simpa using h t
  · intro h t; rw [h]; simp

theorem isUp_iff {z x y : Le β} : isUp z x y ↔ (z : ZFSet) = {(x : ZFSet), (y : ZFSet)} := by
  constructor
  · intro h
    refine extM ?_ fun t => ?_
    · intro t ht
      rcases ZFSet.mem_pair.1 ht with rfl | rfl
      · exact x.2
      · exact y.2
    · rw [h t, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]
  · intro h t
    rw [h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

theorem isOp_iff {z x y : Le β} : isOp z x y ↔ (z : ZFSet) = ZFSet.pair x y := by
  have e : ∀ x : ZFSet.{0}, ({x, x} : ZFSet) = {x} := fun x => by ext; simp
  constructor
  · rintro ⟨p, q, h1, h2, h3⟩
    rw [isUp_iff] at h1 h2 h3
    rw [h3, h1, h2, e]; rfl
  · intro h
    have h1 : ({(x : ZFSet)} : ZFSet) ∈ Le β := Le_trans z.2 (by rw [h]; simp [ZFSet.pair])
    have h2 : ({(x : ZFSet), (y : ZFSet)} : ZFSet) ∈ Le β := Le_trans z.2 (by rw [h]; simp [ZFSet.pair])
    refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ?_, ?_, ?_⟩
    · rw [isUp_iff, e]
    · rw [isUp_iff]
    · rw [isUp_iff, h]; rfl

theorem inT_iff {F k a b : Le β} : inT F k a b ↔ ZFSet.pair k (ZFSet.pair a b) ∈ (F : ZFSet) := by
  constructor
  · rintro ⟨w, z, h1, h2, h3⟩
    rw [isOp_iff] at h1 h2
    rwa [h2, h1] at h3
  · intro h
    have h1 := Le_trans F.2 h
    have h2 : ({(k : ZFSet), (ZFSet.pair a b : ZFSet)} : ZFSet) ∈ Le β := Le_trans h1 (by simp [ZFSet.pair])
    have h3 : ZFSet.pair a b ∈ Le β := Le_trans h2 (by simp)
    exact ⟨⟨_, h3⟩, ⟨_, h1⟩, isOp_iff.2 rfl, isOp_iff.2 rfl, h⟩

theorem bd_isSucc (i j : ℕ) : Bd (M := Le β) (fun v => isSucc (v i) (v j)) :=
  Bd.all (φ := fun t v => (t : ZFSet) ∈ (v i : ZFSet) ↔ (t = v j ∨ (t : ZFSet) ∈ (v j : ZFSet)))
    ((Bd.mem 0 (i+1)).iff ((Bd.eq 0 (j+1)).or (Bd.mem 0 (j+1))))
theorem bd_isE (i : ℕ) : Bd (M := Le β) (fun v => isE (v i)) :=
  Bd.all (φ := fun t v => ¬ (t : ZFSet) ∈ (v i : ZFSet)) (Bd.mem 0 (i+1)).not
theorem bd_isUp (i j k : ℕ) : Bd (M := Le β) (fun v => isUp (v i) (v j) (v k)) :=
  Bd.all (φ := fun t v => (t : ZFSet) ∈ (v i : ZFSet) ↔ (t = v j ∨ t = v k))
    ((Bd.mem 0 (i+1)).iff ((Bd.eq 0 (j+1)).or (Bd.eq 0 (k+1))))
theorem bd_isOp (i j k : ℕ) : Bd (M := Le β) (fun v => isOp (v i) (v j) (v k)) :=
  Bd.ex (φ := fun p v => ∃ q, isUp p (v j) (v j) ∧ isUp q (v j) (v k) ∧ isUp (v i) p q)
    (Bd.ex (φ := fun q v => isUp (v 0) (v (j+1)) (v (j+1)) ∧ isUp q (v (j+1)) (v (k+1)) ∧ isUp (v (i+1)) (v 0) q)
      ((bd_isUp 1 (j+2) (j+2)).and ((bd_isUp 0 (j+2) (k+2)).and (bd_isUp (i+2) 1 0))))
theorem bd_inT (i j k l : ℕ) : Bd (M := Le β) (fun v => inT (v i) (v j) (v k) (v l)) :=
  Bd.ex (φ := fun w v => ∃ z : Le β, isOp w (v k) (v l) ∧ isOp z (v j) w ∧ (z : ZFSet) ∈ (v i : ZFSet))
    (Bd.ex (φ := fun z v => isOp (v 0) (v (k+1)) (v (l+1)) ∧ isOp z (v (j+1)) (v 0) ∧ (z : ZFSet) ∈ (v (i+1) : ZFSet))
      ((bd_isOp 1 (k+2) (l+2)).and ((bd_isOp 0 (j+2) 1).and (Bd.mem 0 (i+2)))))
theorem bd_stp (i j k l : ℕ) : Bd (M := Le β) (fun v => stp (v i) (v j) (v k) (v l)) :=
  ((bd_isSucc k i).and ((Bd.mem k j).and (Bd.eq l j))).or
    (((bd_isSucc j i).and ((Bd.eq k j).and (bd_isE l))).or
      (((Bd.mem j i).and ((Bd.eq k i).and (bd_isSucc l j))).or
        ((Bd.eq i j).and ((bd_isE k).and (bd_isSucc l i)))))
theorem bd_goodF (i : ℕ) : Bd (M := Le β) (fun v => goodF (v i)) := by
  refine Bd.all (Bd.all (Bd.all ?_))
  refine (bd_inT (i+3) 2 1 0).imp (((bd_isE 2).and ((bd_isE 1).and (bd_isE 0))).or ?_)
  refine Bd.ex (Bd.ex (Bd.ex ?_))
  exact (bd_inT (i+6) 2 1 0).and ((bd_isSucc 5 2).and (bd_stp 1 0 4 3))
theorem bd_prM (i j k : ℕ) : Bd (M := Le β) (fun v => prM (v i) (v j) (v k)) := by
  refine Bd.ex ?_
  exact (bd_goodF 0).and (bd_inT 0 (k+1) (i+1) (j+1))

variable (hβ : Ordinal.omega0 < β)

def N (n : ℕ) : Le β := ⟨numeral n, Le_mono hβ.le (num_omega n)⟩

theorem N_inj {a b : ℕ} : N hβ a = N hβ b ↔ a = b :=
  ⟨fun h => num_inj (congrArg Subtype.val h), fun h => h ▸ rfl⟩

theorem succ_N {n : ℕ} {y : Le β} : isSucc (N hβ (n+1)) y ↔ y = N hβ n := by
  rw [isSucc_iff]
  constructor
  · intro h; exact Subtype.ext (succ_inj' h).symm
  · rintro rfl; rfl
theorem succ_N' {n : ℕ} {y : Le β} : isSucc y (N hβ n) ↔ y = N hβ (n+1) := by
  rw [isSucc_iff, Subtype.ext_iff]; rfl
theorem isE_N {y : Le β} : isE y ↔ y = N hβ 0 := by
  rw [isE_iff, Subtype.ext_iff]; rfl
theorem not_succ_zero {y : Le β} : ¬ isSucc (N hβ 0) y := by
  rw [isSucc_iff]
  intro h
  have : (y : ZFSet) ∈ numeral 0 := by
    show (y : ZFSet) ∈ (N hβ 0 : ZFSet)
    rw [h]; simp
  simp [numeral] at this
theorem N_mem {a b : ℕ} : (N hβ a : ZFSet) ∈ (N hβ b : ZFSet) ↔ a < b := num_mem_num

theorem goodF_sound {F : Le β} (hF : goodF F) (n : ℕ) : ∀ a b : Le β, inT F (N hβ n) a b →
    a = N hβ n.unpair.1 ∧ b = N hβ n.unpair.2 := by
  induction n with
  | zero =>
    intro a b h
    rcases hF _ _ _ h with ⟨_, h1, h2⟩ | ⟨k, _, _, _, h, _⟩
    · rw [isE_N hβ] at h1 h2
      simpa using ⟨h1, h2⟩
    · exact (not_succ_zero hβ h).elim
  | succ n ih =>
    intro a b h
    rcases hF _ _ _ h with ⟨h, _⟩ | ⟨k, p, q, h1, h2, h3⟩
    · rw [isE_N hβ, N_inj] at h; omega
    · rw [succ_N] at h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ih _ _ h1
      have key : ∃ r s, a = N hβ r ∧ b = N hβ s ∧ st n.unpair.1 n.unpair.2 r s := by
        rcases h3 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [succ_N'] at h1; subst h1; rw [N_mem] at h2
          exact ⟨_, _, rfl, h3, .inl ⟨rfl, h2, rfl⟩⟩
        · rw [succ_N', N_inj] at h1; rw [isE_N hβ] at h3
          exact ⟨_, _, h2, h3, .inr (.inl ⟨h1, rfl, rfl⟩)⟩
        · rw [N_mem] at h1; rw [succ_N'] at h3
          exact ⟨_, _, h2, h3, .inr (.inr (.inl ⟨h1, rfl, rfl⟩))⟩
        · rw [N_inj] at h1; rw [succ_N'] at h3; rw [isE_N hβ] at h2
          exact ⟨_, _, h2, h3, .inr (.inr (.inr ⟨h1, rfl, rfl⟩))⟩
      obtain ⟨r, s, rfl, rfl, hst⟩ := key
      have := st_pair hst
      rw [Nat.pair_unpair] at this
      rw [← this, Nat.unpair_pair]
      exact ⟨rfl, rfl⟩

theorem prM_iff (a b c : ℕ) : prM (N hβ a) (N hβ b) (N hβ c) ↔ c = Nat.pair a b := by
  constructor
  · rintro ⟨F, hF, h⟩
    obtain ⟨h1, h2⟩ := goodF_sound hβ hF c _ _ h
    rw [N_inj] at h1 h2
    rw [h1, h2, Nat.pair_unpair]
  · rintro rfl
    obtain ⟨F, hF, h⟩ := fin_tri (Nat.pair a b)
    refine ⟨⟨F, Le_mono hβ.le hF⟩, ?_, ?_⟩
    · intro k p q hk
      rw [inT_iff] at hk
      obtain ⟨n, hn, e⟩ := (h _).1 hk
      rw [tri, ZFSet.pair_inj, ZFSet.pair_inj] at e
      obtain ⟨e1, e2, e3⟩ := e
      have e1 : k = N hβ n := Subtype.ext e1
      have e2 : p = N hβ n.unpair.1 := Subtype.ext e2
      have e3 : q = N hβ n.unpair.2 := Subtype.ext e3
      subst e1 e2 e3
      rcases n with _ | n
      · left
        rw [isE_N hβ, isE_N hβ, isE_N hβ]
        simp
      · right
        refine ⟨N hβ n, N hβ n.unpair.1, N hβ n.unpair.2, ?_, (succ_N hβ).2 rfl, ?_⟩
        · rw [inT_iff]
          exact (h _).2 ⟨n, by omega, rfl⟩
        · rcases st_unpair n with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
          · exact .inl ⟨by rw [succ_N', h1], by rwa [N_mem], by rw [h3]⟩
          · exact .inr (.inl ⟨by rw [succ_N', N_inj, h1], by rw [h2], by rw [isE_N hβ, h3]⟩)
          · exact .inr (.inr (.inl ⟨by rwa [N_mem], by rw [h2], by rw [succ_N', h3]⟩))
          · exact .inr (.inr (.inr ⟨by rw [h1], by rw [isE_N hβ, h2], by rw [succ_N', h3]⟩))
    · rw [inT_iff]
      refine (h _).2 ⟨Nat.pair a b, le_rfl, ?_⟩
      rw [tri, Nat.unpair_pair]; rfl

end graph
end MS

namespace MS
open FirstOrder OMA.S_mo_421544_c2

/-! ### Second-order definability over `(ℕ, P(ω) ∩ L_β)` -/

/-- the set of numerals of the members of `A` -/
noncomputable def re (A : Set ℕ) : ZFSet.{0} := ZFSet.sep (fun z => ∃ n ∈ A, z = numeral n) ZFSet.omega

theorem mem_re {A : Set ℕ} {x} : x ∈ re A ↔ ∃ n ∈ A, x = numeral n := by
  rw [re, ZFSet.mem_sep, mem_omega]
  exact ⟨fun h => h.2, fun ⟨n, h, h2⟩ => ⟨⟨n, h2⟩, n, h, h2⟩⟩

theorem num_mem_re {A : Set ℕ} {n : ℕ} : numeral n ∈ re A ↔ n ∈ A := by
  rw [mem_re]
  exact ⟨fun ⟨m, h, h2⟩ => num_inj h2 ▸ h, fun h => ⟨n, h, rfl⟩⟩

theorem re_sub (A : Set ℕ) : re A ⊆ ZFSet.omega := fun x h => by
  obtain ⟨n, _, h⟩ := mem_re.1 h
  exact mem_omega.2 ⟨n, h⟩

theorem eq_re {y : ZFSet.{0}} (h : y ⊆ ZFSet.omega) : y = re {n | numeral n ∈ y} := by
  ext x
  rw [mem_re]
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := mem_omega.1 (h hx)
    exact ⟨n, hx, rfl⟩
  · rintro ⟨n, h, rfl⟩; exact h

section D
variable {β : Ordinal.{0}} (hβ : Ordinal.omega0 < β)
include hβ

theorem om_Le : ZFSet.omega ∈ Le (Ordinal.omega0 + 1) := by
  rw [Le_succ]
  have hb : Bd (M := Le Ordinal.omega0) (fun v => ∃ y : Le Ordinal.omega0, (v 0 : ZFSet) ∈ (y : ZFSet) ∧
      ∀ z : Le Ordinal.omega0, (z : ZFSet) ∈ (y : ZFSet) → isE z ∨ ∃ w : Le Ordinal.omega0, (w : ZFSet) ∈ (y : ZFSet) ∧ isSucc z w) := by
    refine Bd.ex ((Bd.mem 1 0).and (Bd.all ((Bd.mem 0 1).imp ((bd_isE 0).or (Bd.ex ?_)))))
    exact (Bd.mem 0 2).and (bd_isSucc 1 0)
  refine hb.toDef (ψ := fun x => ∃ y : Le Ordinal.omega0, (x : ZFSet) ∈ (y : ZFSet) ∧
      ∀ z : Le Ordinal.omega0, (z : ZFSet) ∈ (y : ZFSet) → isE z ∨ ∃ w : Le Ordinal.omega0, (w : ZFSet) ∈ (y : ZFSet) ∧ isSucc z w) _ fun z => ?_
  rw [mem_omega]
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨num_omega n, ⟨_, num_omega (n+1)⟩, by simp [numeral], ?_⟩
    rintro ⟨z, hz⟩ h
    obtain ⟨m, hm, rfl⟩ := mem_num.1 h
    rcases m with _ | m
    · exact .inl (isE_iff.2 rfl)
    · exact .inr ⟨⟨_, num_omega m⟩, num_mem_num.2 (by omega), isSucc_iff.2 rfl⟩
  · rintro ⟨hz, y, hy, h⟩
    have : ∀ z : ZFSet.{0}, z ∈ (y : ZFSet) → ∃ n, z = numeral n := by
      intro z
      induction z using ZFSet.inductionOn with
      | _ z ih =>
      intro hz
      rcases h ⟨z, Le_trans y.2 hz⟩ hz with h | ⟨w, hw, h⟩
      · exact ⟨0, isE_iff.1 h⟩
      · have h := isSucc_iff.1 h
        obtain ⟨n, hn⟩ := ih w (by rw [show z = _ from h]; simp) hw
        exact ⟨n+1, by rw [show z = _ from h, hn]; rfl⟩
    exact this _ hy

theorem om_mem : ZFSet.omega ∈ Le β := Le_mono (Order.add_one_le_of_lt hβ) (om_Le hβ)

def Bd2 (ψ : Le β → Le β → Prop) : Prop := ∀ i j, Bd (fun v => ψ (v i) (v j))

theorem exN {χ : Le β → Prop} : (∃ x : Le β, (x : ZFSet) ∈ ZFSet.omega ∧ χ x) ↔ ∃ n, χ (N hβ n) := by
  constructor
  · rintro ⟨x, h, h2⟩
    obtain ⟨n, h⟩ := mem_omega.1 h
    exact ⟨n, (Subtype.ext h : x = N hβ n) ▸ h2⟩
  · rintro ⟨n, h⟩
    exact ⟨N hβ n, mem_omega.2 ⟨n, rfl⟩, h⟩

theorem bd_om (i : ℕ) : Bd (M := Le β) (fun v => (v i : ZFSet) ∈ ZFSet.omega) :=
  Bd.memc i ⟨_, om_mem hβ⟩

def D (φ : ℕ → Set ℕ → Prop) : Prop := ∃ ψ : Le β → Le β → Prop, Bd2 ψ ∧
  ∀ n Y (h : re Y ∈ Le β), φ n Y ↔ ψ (N hβ n) ⟨re Y, h⟩

def Gr (g : ℕ → ℕ) : Prop := ∃ ψ : Le β → Le β → Prop, Bd2 ψ ∧ ∀ a b, ψ (N hβ a) (N hβ b) ↔ b = g a

variable {hβ}

theorem D.congr {φ ψ : ℕ → Set ℕ → Prop} (h : D hβ φ) (e : ∀ n Y, ψ n Y ↔ φ n Y) : D hβ ψ := by
  have : ψ = φ := funext fun v => funext fun Y => propext (e v Y)
  rwa [this]
theorem D.and {φ ψ : ℕ → Set ℕ → Prop} (h : D hβ φ) (k : D hβ ψ) : D hβ (fun n Y => φ n Y ∧ ψ n Y) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  exact ⟨fun x y => a x y ∧ b x y, fun i j => (ha i j).and (hb i j), fun n Y hY => and_congr (h n Y hY) (k n Y hY)⟩
theorem D.not {φ : ℕ → Set ℕ → Prop} (h : D hβ φ) : D hβ (fun n Y => ¬ φ n Y) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨fun x y => ¬ a x y, fun i j => (ha i j).not, fun n Y hY => not_congr (h n Y hY)⟩
theorem D.or {φ ψ : ℕ → Set ℕ → Prop} (h : D hβ φ) (k : D hβ ψ) : D hβ (fun n Y => φ n Y ∨ ψ n Y) :=
  (h.not.and k.not).not.congr fun n Y => by tauto
theorem D.imp {φ ψ : ℕ → Set ℕ → Prop} (h : D hβ φ) (k : D hβ ψ) : D hβ (fun n Y => φ n Y → ψ n Y) :=
  (h.not.or k).congr fun n Y => by tauto
theorem D.iff {φ ψ : ℕ → Set ℕ → Prop} (h : D hβ φ) (k : D hβ ψ) : D hβ (fun n Y => φ n Y ↔ ψ n Y) :=
  ((h.imp k).and (k.imp h)).congr fun n Y => by tauto

theorem D.ex {φ : ℕ → ℕ → Set ℕ → Prop} (h : D hβ (fun n Y => φ n.unpair.1 n.unpair.2 Y)) :
    D hβ (fun n Y => ∃ m, φ n m Y) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ ∃ t : Le β, (t : ZFSet) ∈ ZFSet.omega ∧ prM x z t ∧ a t y,
    fun i j => ?_, fun n Y hY => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and (Bd.ex ((bd_om hβ 0).and ((bd_prM (i+2) 1 0).and (ha 0 (j+2))))))
  · beta_reduce
    rw [exN hβ]
    refine exists_congr fun m => ?_
    rw [exN hβ]
    have := h (Nat.pair n m) Y hY
    simp only [Nat.unpair_pair] at this
    rw [this]
    constructor
    · intro h; exact ⟨_, (prM_iff hβ _ _ _).2 rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rw [prM_iff] at hk
      rwa [← hk]
theorem D.all {φ : ℕ → ℕ → Set ℕ → Prop} (h : D hβ (fun n Y => φ n.unpair.1 n.unpair.2 Y)) :
    D hβ (fun n Y => ∀ m, φ n m Y) :=
  (D.ex (φ := fun n m Y => ¬ φ n m Y) h.not).not.congr fun n Y => by push Not; rfl

theorem D.comp {φ : ℕ → Set ℕ → Prop} (h : D hβ φ) {g : ℕ → ℕ} (hg : Gr hβ g) : D hβ (fun n Y => φ (g n) Y) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ b x z ∧ a z y, fun i j => ?_, fun n Y hY => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and ((hb (i+1) 0).and (ha 0 (j+1))))
  · beta_reduce
    rw [exN hβ, h _ Y hY]
    constructor
    · intro h; exact ⟨_, (hg _ _).2 rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rw [hg] at hk
      rwa [← hk]

theorem Gr.id : Gr hβ (fun n => n) :=
  ⟨fun x y => y = x, fun i j => Bd.eq j i, fun a b => N_inj hβ⟩
theorem Gr.const (c : ℕ) : Gr hβ (fun _ => c) :=
  ⟨fun _ y => y = N hβ c, fun _ j => Bd.eqc j _, fun _ _ => N_inj hβ⟩
theorem Gr.comp {f g : ℕ → ℕ} (hf : Gr hβ f) (hg : Gr hβ g) : Gr hβ (fun n => f (g n)) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ b x z ∧ a z y, fun i j => ?_, fun n m => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and ((hb (i+1) 0).and (ha 0 (j+1))))
  · beta_reduce
    rw [exN hβ]
    simp [hf, hg]
theorem Gr.succ {f : ℕ → ℕ} (hf : Gr hβ f) : Gr hβ (fun n => f n + 1) :=
  Gr.comp (f := fun n => n + 1) ⟨fun x y => isSucc y x, fun i j => bd_isSucc j i, fun a b => by beta_reduce; rw [succ_N', N_inj]⟩ hf
theorem Gr.fst {f : ℕ → ℕ} (hf : Gr hβ f) : Gr hβ (fun n => (f n).unpair.1) := by
  refine Gr.comp (f := fun n => n.unpair.1) ?_ hf
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ prM y z x, fun i j => ?_, fun n m => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and (bd_prM (j+1) 0 (i+1)))
  · beta_reduce
    rw [exN hβ]
    simp only [prM_iff]
    constructor
    · rintro ⟨k, rfl⟩; simp
    · rintro rfl; exact ⟨n.unpair.2, by simp⟩
theorem Gr.snd {f : ℕ → ℕ} (hf : Gr hβ f) : Gr hβ (fun n => (f n).unpair.2) := by
  refine Gr.comp (f := fun n => n.unpair.2) ?_ hf
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ prM z y x, fun i j => ?_, fun n m => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and (bd_prM 0 (j+1) (i+1)))
  · beta_reduce
    rw [exN hβ]
    simp only [prM_iff]
    constructor
    · rintro ⟨k, rfl⟩; simp
    · rintro rfl; exact ⟨n.unpair.1, by simp⟩
theorem Gr.pair {f g : ℕ → ℕ} (hf : Gr hβ f) (hg : Gr hβ g) : Gr hβ (fun n => Nat.pair (f n) (g n)) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ ∃ t : Le β, (t : ZFSet) ∈ ZFSet.omega ∧
    a x z ∧ b x t ∧ prM z t y, fun i j => ?_, fun n m => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and (Bd.ex ((bd_om hβ 0).and ((ha (i+2) 1).and ((hb (i+2) 0).and (bd_prM 1 0 (j+2)))))))
  · beta_reduce
    rw [exN hβ]
    simp only [exN hβ, hf, hg, prM_iff]
    simp

theorem D.memY {t : ℕ → ℕ} (ht : Gr hβ t) : D hβ (fun n Y => t n ∈ Y) :=
  D.comp (φ := fun n Y => n ∈ Y) ⟨fun x y => (x : ZFSet) ∈ (y : ZFSet), fun i j => Bd.mem i j,
    fun _ _ _ => num_mem_re.symm⟩ ht
theorem D.memA {A : Set ℕ} (hA : re A ∈ Le β) {t : ℕ → ℕ} (ht : Gr hβ t) : D hβ (fun n _ => t n ∈ A) :=
  D.comp (φ := fun n _ => n ∈ A) ⟨fun x _ => (x : ZFSet) ∈ re A, fun i _ => Bd.memc i ⟨_, hA⟩,
    fun _ _ _ => num_mem_re.symm⟩ ht
theorem D.pairfun {t s : ℕ → ℕ} (ht : Gr hβ t) (hs : Gr hβ s) {φ : ℕ → ℕ → Prop}
    (h : D hβ (fun n _ => φ n.unpair.1 n.unpair.2)) : D hβ (fun n _ => φ (t n) (s n)) :=
  (h.comp (ht.pair hs)).congr fun n Y => by simp
theorem D.eq {t s : ℕ → ℕ} (ht : Gr hβ t) (hs : Gr hβ s) : D hβ (fun n _ => t n = s n) := by
  obtain ⟨a, ha, ht⟩ := ht
  obtain ⟨b, hb, hs⟩ := hs
  refine ⟨fun x _ => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ a x z ∧ b x z, fun i j => ?_, fun n m _ => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and ((ha (i+1) 0).and (hb (i+1) 0)))
  · beta_reduce
    rw [exN hβ]
    simp [ht, hs]
theorem D.lt {t s : ℕ → ℕ} (ht : Gr hβ t) (hs : Gr hβ s) : D hβ (fun n _ => t n < s n) := by
  obtain ⟨a, ha, ht⟩ := ht
  obtain ⟨b, hb, hs⟩ := hs
  refine ⟨fun x _ => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ ∃ w : Le β, (w : ZFSet) ∈ ZFSet.omega ∧ a x z ∧ b x w ∧
    (z : ZFSet) ∈ (w : ZFSet), fun i j => ?_, fun n m _ => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and (Bd.ex ((bd_om hβ 0).and ((ha (i+2) 1).and ((hb (i+2) 0).and (Bd.mem 1 0))))))
  · beta_reduce
    rw [exN hβ]
    simp only [exN hβ, ht, hs, N_mem]
    simp

theorem D.exP {φ : ℕ → Set ℕ → Prop} (h : D hβ φ) : D hβ (fun n _ => ∃ Z, re Z ∈ Le β ∧ φ n Z) := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨fun x _ => ∃ z : Le β, (∀ t : Le β, (t : ZFSet) ∈ (z : ZFSet) → (t : ZFSet) ∈ ZFSet.omega) ∧ a x z,
    fun i j => ?_, fun n Y _ => ?_⟩
  · exact Bd.ex ((Bd.all ((Bd.mem 0 1).imp (bd_om hβ 0))).and (ha (i+1) 0))
  · constructor
    · rintro ⟨Z, hZ, h2⟩
      exact ⟨⟨_, hZ⟩, fun t ht => re_sub Z ht, (h n Z hZ).1 h2⟩
    · rintro ⟨z, h1, h2⟩
      have hs : (z : ZFSet) ⊆ ZFSet.omega := fun t ht => h1 ⟨t, Le_trans z.2 ht⟩ ht
      have e := eq_re hs
      have hm : re {n | numeral n ∈ (z : ZFSet)} ∈ Le β := e ▸ z.2
      refine ⟨_, hm, (h n _ hm).2 ?_⟩
      have : z = ⟨_, hm⟩ := Subtype.ext e
      rwa [← this]

/-- comprehension: the reals of `L_β` are closed under second-order definability, for a gap ordinal `β` -/
theorem compr (hg : ∀ x ∈ Le (β + 1), x ⊆ ZFSet.omega → x ∈ Le β) {φ : ℕ → Set ℕ → Prop} (h : D hβ φ) {Y : Set ℕ}
    (hY : re Y ∈ Le β) : re {n | φ n Y} ∈ Le β := by
  obtain ⟨a, ha, h⟩ := h
  refine hg _ ?_ (re_sub _)
  rw [Le_succ]
  have hb : Bd (M := Le β) (fun v => (v 0 : ZFSet) ∈ ZFSet.omega ∧ ∃ y : Le β, y = ⟨_, hY⟩ ∧ a (v 0) y) :=
    (bd_om hβ 0).and (Bd.ex ((Bd.eqc 0 _).and (ha 1 0)))
  refine hb.toDef (ψ := fun x => (x : ZFSet) ∈ ZFSet.omega ∧ ∃ y : Le β, y = ⟨_, hY⟩ ∧ a x y) _ fun z => ?_
  rw [mem_re]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(N hβ n).2, mem_omega.2 ⟨n, rfl⟩, _, rfl, (h n Y hY).1 hn⟩
  · rintro ⟨hz, h1, _, rfl, h2⟩
    obtain ⟨n, rfl⟩ := mem_omega.1 h1
    exact ⟨n, (h n Y hY).2 h2, rfl⟩

theorem re_empty : re ∅ ∈ Le β := by
  have : re ∅ = ∅ := by ext x; simp [mem_re]
  rw [this]
  exact Le_mono hβ.le empty_omega

/-- recursion along a definable well-founded relation stays inside `L_β` -/
theorem recP (hg : ∀ x ∈ Le (β + 1), x ⊆ ZFSet.omega → x ∈ Le β) (lt : ℕ → ℕ → Prop) (wf : WellFounded lt)
    (tr : ∀ a b c, lt a b → lt b c → lt a c) (hlt : D hβ (fun n _ => lt n.unpair.1 n.unpair.2))
    (Φ : ℕ → Set ℕ → Prop) (hΦ : D hβ Φ)
    (loc : ∀ n Y Y', (∀ m, lt m n → (m ∈ Y ↔ m ∈ Y')) → (Φ n Y ↔ Φ n Y'))
    (F : Set ℕ) (hF : ∀ n, n ∈ F ↔ Φ n F) : re F ∈ Le β := by
  let good : ℕ → Set ℕ → Prop := fun m Z => ∀ k, lt k m → (k ∈ Z ↔ Φ k Z)
  have gd : D hβ good := by
    refine D.all ?_
    exact (D.pairfun (Gr.snd Gr.id) (Gr.fst Gr.id) hlt).imp ((D.memY (Gr.snd Gr.id)).iff (hΦ.comp (Gr.snd Gr.id)))
  have g1 : ∀ m Z, good m Z → ∀ k, lt k m → (k ∈ Z ↔ k ∈ F) := by
    intro m Z hZ k
    induction k using wf.induction with
    | _ k ih =>
    intro hk
    rw [hZ k hk, hF k]
    exact loc _ _ _ fun j hj => ih j hj (tr _ _ _ hj hk)
  have g2 : ∀ m Z, good m Z → (Φ m Z ↔ m ∈ F) := fun m Z hZ => by
    rw [hF m]; exact loc _ _ _ (g1 m Z hZ)
  have ψd : D hβ (fun m _ => ∃ Z, re Z ∈ Le β ∧ (good m Z ∧ Φ m Z)) := (gd.and hΦ).exP
  have g3 : ∀ m, re {k | k ∈ F ∧ lt k m} ∈ Le β → (m ∈ F ↔ ∃ Z, re Z ∈ Le β ∧ (good m Z ∧ Φ m Z)) := by
    intro m hm
    constructor
    · intro h
      have hgd : good m {k | k ∈ F ∧ lt k m} := by
        intro k hk
        show (k ∈ F ∧ lt k m) ↔ _
        rw [and_iff_left hk, hF k]
        exact loc _ _ _ fun j hj => ⟨fun h => ⟨h, tr _ _ _ hj hk⟩, fun h => h.1⟩
      exact ⟨_, hm, hgd, (g2 _ _ hgd).2 h⟩
    · rintro ⟨Z, _, h1, h2⟩
      exact (g2 _ _ h1).1 h2
  have all : ∀ n, re {k | k ∈ F ∧ lt k n} ∈ Le β := by
    intro n
    induction n using wf.induction with
    | _ n ih =>
    have := compr hg ((D.pairfun Gr.id (Gr.const n) hlt).and ψd) (re_empty (hβ := hβ))
    convert this using 3
    ext m
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (g3 m (ih m h2)).1 h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨(g3 m (ih m h2)).2 h1, h2⟩
  have := compr hg ψd (re_empty (hβ := hβ))
  convert this using 3
  ext m
  exact g3 m (all m)

theorem Gr.ofD {g : ℕ → ℕ} (h : D hβ (fun p _ => p.unpair.2 = g p.unpair.1)) : Gr hβ g := by
  obtain ⟨a, ha, h⟩ := h
  refine ⟨fun x y => ∃ z : Le β, (z : ZFSet) ∈ ZFSet.omega ∧ prM x y z ∧ ∃ w : Le β, w = ⟨_, re_empty (hβ := hβ)⟩ ∧ a z w,
    fun i j => ?_, fun n m => ?_⟩
  · exact Bd.ex ((bd_om hβ 0).and ((bd_prM (i+1) (j+1) 0).and (Bd.ex ((Bd.eqc 0 _).and (ha 1 0)))))
  · beta_reduce
    rw [exN hβ]
    simp only [prM_iff, exists_eq_left]
    rw [← h]; simp

/-- the `k`-th entry of the infinite sequence coded by `v` -/
def look : ℕ → ℕ → ℕ
  | 0, v => v.unpair.1
  | k+1, v => look k v.unpair.2

theorem Gr.look (hg : ∀ x ∈ Le (β + 1), x ⊆ ZFSet.omega → x ∈ Le β) {t s : ℕ → ℕ} (ht : Gr hβ t) (hs : Gr hβ s) :
    Gr hβ (fun n => look (t n) (s n)) := by
  let F : Set ℕ := {t | t.unpair.2 = MS.look t.unpair.1.unpair.1 t.unpair.1.unpair.2}
  have hF : re F ∈ Le β := by
    refine recP (hβ := hβ) hg (fun a b => a.unpair.1.unpair.1 < b.unpair.1.unpair.1) (InvImage.wf _ Nat.lt_wfRel.wf)
      (fun a b c => Nat.lt_trans)
      (D.lt (((Gr.id.fst).fst).fst) (((Gr.id.snd).fst).fst))
      (fun t Y => (t.unpair.1.unpair.1 = 0 ∧ t.unpair.2 = t.unpair.1.unpair.2.unpair.1) ∨
        ∃ k, t.unpair.1.unpair.1 = k + 1 ∧ Nat.pair (Nat.pair k t.unpair.1.unpair.2.unpair.2) t.unpair.2 ∈ Y) ?_ ?_ F ?_
    · refine ((D.eq Gr.id.fst.fst (Gr.const 0)).and (D.eq Gr.id.snd Gr.id.fst.snd.fst)).or (D.ex ?_)
      exact (D.eq Gr.id.fst.fst.fst Gr.id.snd.succ).and
        (D.memY ((Gr.id.snd.pair Gr.id.fst.fst.snd.snd).pair Gr.id.fst.snd))
    · intro n Y Y' h
      refine or_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk => h _ ?_)
      simp [hk]
    · intro n
      show n.unpair.2 = MS.look n.unpair.1.unpair.1 n.unpair.1.unpair.2 ↔ _
      generalize n.unpair.1.unpair.2 = v
      generalize n.unpair.2 = s
      rcases n.unpair.1.unpair.1 with _ | k
      · simp [MS.look]
      · simp [MS.look, F]
  refine Gr.ofD ?_
  refine (D.memA hF (((ht.comp Gr.id.fst).pair (hs.comp Gr.id.fst)).pair Gr.id.snd)).congr fun n Y => ?_
  simp [F]

end D
end MS

namespace MS
open FirstOrder OMA.S_mo_421544_c2

/-! ### Names for constructible sets along a well-founded relation on `ℕ` -/

@[simp] theorem look_zero (s v : ℕ) : look 0 (Nat.pair s v) = s := by simp [look]
@[simp] theorem look_succ (k s v : ℕ) : look (k+1) (Nat.pair s v) = look k v := by simp [look]

theorem look_ex (h : ℕ → ℕ) (K : ℕ) : ∃ w, ∀ k < K, look k w = h k := by
  induction K generalizing h with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨w, hw⟩ := ih (fun k => h (k+1))
    refine ⟨Nat.pair (h 0) w, ?_⟩
    rintro (_ | k) hk
    · simp
    · simp [hw k (by omega)]

theorem lt_pair (t x : ℕ) (ht : t ≠ 0) : x < Nat.pair t x := by
  rw [Nat.pair]
  split_ifs with h
  · nlinarith [Nat.pos_of_ne_zero ht]
  · nlinarith [Nat.pos_of_ne_zero ht]

theorem dec1 {f : ℕ} (h : f.unpair.1 ≠ 0) : f.unpair.2.unpair.1 < f := by
  have h1 := lt_pair f.unpair.1 f.unpair.2 h
  rw [Nat.pair_unpair] at h1
  exact (Nat.unpair_left_le _).trans_lt h1
theorem dec2 {f : ℕ} (h : f.unpair.1 ≠ 0) : f.unpair.2.unpair.2 < f := by
  have h1 := lt_pair f.unpair.1 f.unpair.2 h
  rw [Nat.pair_unpair] at h1
  exact (Nat.unpair_right_le _).trans_lt h1

section names
variable (R : ℕ → ℕ → Prop)

/-- satisfaction of the formula coded by `f` at stage `b`, for an interpretation `J` of names -/
def satJ (b : ℕ) (J : ℕ → ZFSet.{0}) (f v : ℕ) : Prop :=
  if h0 : f.unpair.1 = 0 then
    R (look f.unpair.2.unpair.1 v).unpair.1 b ∧ R (look f.unpair.2.unpair.2 v).unpair.1 b ∧
      J (look f.unpair.2.unpair.1 v) ∈ J (look f.unpair.2.unpair.2 v)
  else if f.unpair.1 = 1 then ¬ (satJ b J f.unpair.2.unpair.1 v ∧ satJ b J f.unpair.2.unpair.2 v)
  else ∃ s : ℕ, R s.unpair.1 b ∧ satJ b J f.unpair.2.unpair.1 (Nat.pair s v)
termination_by f
decreasing_by
  all_goals first | exact dec1 h0 | exact dec2 h0

theorem satJ_congr (b : ℕ) (J J' : ℕ → ZFSet.{0}) (h : ∀ t, R t.unpair.1 b → J t = J' t) (f : ℕ) :
    ∀ v, satJ R b J f v ↔ satJ R b J' f v := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro v
  conv_lhs => rw [satJ]
  conv_rhs => rw [satJ]
  split_ifs with h0 h1
  · refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
    rw [h _ h1, h _ h2]
  · rw [ih _ (dec1 h0), ih _ (dec2 h0)]
  · exact exists_congr fun s => and_congr_right fun _ => ih _ (dec1 h0) _

variable (wf : WellFounded R)

open Classical in
/-- the constructible set named by `s = ⟨level, formula, parameters⟩` -/
noncomputable def I : ℕ → ZFSet.{0} :=
  (InvImage.wf (fun s : ℕ => s.unpair.1) wf).fix fun s ih =>
    ZFSet.range (fun u : {u : ℕ // R u.unpair.1 s.unpair.1 ∧
        satJ R s.unpair.1 (fun t => if h : R t.unpair.1 s.unpair.1 then ih t h else ∅) s.unpair.2.unpair.1
          (Nat.pair u s.unpair.2.unpair.2)} => ih u.1 u.2.1)

def S (b f v : ℕ) : Prop := satJ R b (I R wf) f v

theorem I_mem {s : ℕ} {z} : z ∈ I R wf s ↔
    ∃ u : ℕ, R u.unpair.1 s.unpair.1 ∧ S R wf s.unpair.1 s.unpair.2.unpair.1 (Nat.pair u s.unpair.2.unpair.2) ∧ I R wf u = z := by
  classical
  have hu : I R wf s = ZFSet.range (fun u : {u : ℕ // R u.unpair.1 s.unpair.1 ∧
        satJ R s.unpair.1 (fun t => if h : R t.unpair.1 s.unpair.1 then I R wf t else ∅) s.unpair.2.unpair.1
          (Nat.pair u s.unpair.2.unpair.2)} => I R wf u.1) := by
    have := WellFounded.fix_eq (InvImage.wf (fun s : ℕ => s.unpair.1) wf) (C := fun _ => ZFSet.{0}) (fun s ih =>
      ZFSet.range (fun u : {u : ℕ // R u.unpair.1 s.unpair.1 ∧
        satJ R s.unpair.1 (fun t => if h : R t.unpair.1 s.unpair.1 then ih t h else ∅) s.unpair.2.unpair.1
          (Nat.pair u s.unpair.2.unpair.2)} => ih u.1 u.2.1)) s
    unfold I
    exact this
  rw [hu, ZFSet.mem_range]
  simp only [Subtype.exists]
  refine exists_congr fun u => ?_
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_, h3⟩
    refine (satJ_congr R _ _ _ ?_ _ _).1 h2
    intro t ht
    simp only [dif_pos ht]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    refine (satJ_congr R _ _ _ ?_ _ _).2 h2
    intro t ht
    simp only [dif_pos ht]

theorem S_eq (b f v : ℕ) : S R wf b f v ↔
    (f.unpair.1 = 0 ∧ R (look f.unpair.2.unpair.1 v).unpair.1 b ∧ R (look f.unpair.2.unpair.2 v).unpair.1 b ∧
      I R wf (look f.unpair.2.unpair.1 v) ∈ I R wf (look f.unpair.2.unpair.2 v)) ∨
    (f.unpair.1 = 1 ∧ ¬ (S R wf b f.unpair.2.unpair.1 v ∧ S R wf b f.unpair.2.unpair.2 v)) ∨
    (1 < f.unpair.1 ∧ ∃ s : ℕ, R s.unpair.1 b ∧ S R wf b f.unpair.2.unpair.1 (Nat.pair s v)) := by
  rw [S, satJ]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1, S]
  · have : 1 < f.unpair.1 := by omega
    simp [h0, h1, this, S]

def mkMem (i j : ℕ) : ℕ := Nat.pair 0 (Nat.pair i j)
def mkNand (i j : ℕ) : ℕ := Nat.pair 1 (Nat.pair i j)
def mkEx (i : ℕ) : ℕ := Nat.pair 2 (Nat.pair i 0)

theorem S_mem (b i j v : ℕ) : S R wf b (mkMem i j) v ↔ R (look i v).unpair.1 b ∧ R (look j v).unpair.1 b ∧
    I R wf (look i v) ∈ I R wf (look j v) := by
  rw [S_eq]; simp [mkMem]
theorem S_nand (b f g v : ℕ) : S R wf b (mkNand f g) v ↔ ¬ (S R wf b f v ∧ S R wf b g v) := by
  rw [S_eq]; simp [mkNand]
theorem S_ex (b f v : ℕ) : S R wf b (mkEx f) v ↔ ∃ s : ℕ, R s.unpair.1 b ∧ S R wf b f (Nat.pair s v) := by
  rw [S_eq]; simp [mkEx]

def mkNot (f : ℕ) : ℕ := mkNand f f
def mkImp (f g : ℕ) : ℕ := mkNand f (mkNot g)
def mkAll (f : ℕ) : ℕ := mkNot (mkEx (mkNot f))
def mkIff (f g : ℕ) : ℕ := mkNot (mkNand (mkImp f g) (mkImp g f))

theorem S_not (b f v : ℕ) : S R wf b (mkNot f) v ↔ ¬ S R wf b f v := by
  rw [mkNot, S_nand]; tauto
theorem S_imp (b f g v : ℕ) : S R wf b (mkImp f g) v ↔ (S R wf b f v → S R wf b g v) := by
  rw [mkImp, S_nand, S_not]; tauto
theorem S_all (b f v : ℕ) : S R wf b (mkAll f) v ↔ ∀ s : ℕ, R s.unpair.1 b → S R wf b f (Nat.pair s v) := by
  rw [mkAll, S_not, S_ex]; simp only [S_not]; push Not; rfl
theorem S_iff (b f g v : ℕ) : S R wf b (mkIff f g) v ↔ (S R wf b f v ↔ S R wf b g v) := by
  rw [mkIff, S_not, S_nand, S_imp, S_imp]; tauto

theorem S_inv (b f : ℕ) : ∀ v v', (∀ k, look k v = look k v' ∨ (R (look k v).unpair.1 b ∧ R (look k v').unpair.1 b ∧
    I R wf (look k v) = I R wf (look k v'))) → (S R wf b f v ↔ S R wf b f v') := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro v v' h
  have key : ∀ k, (R (look k v).unpair.1 b ↔ R (look k v').unpair.1 b) ∧ I R wf (look k v) = I R wf (look k v') := by
    intro k
    rcases h k with h | ⟨h1, h2, h3⟩
    · rw [h]; exact ⟨Iff.rfl, rfl⟩
    · exact ⟨iff_of_true h1 h2, h3⟩
  rw [S_eq, S_eq R wf b f v']
  rw [(key _).1, (key _).1, (key _).2, (key _).2]
  refine or_congr Iff.rfl (or_congr (and_congr_right fun h1 => ?_) (and_congr_right fun h1 => ?_))
  · rw [ih _ (dec1 (by omega)) v v' h, ih _ (dec2 (by omega)) v v' h]
  · refine exists_congr fun s => and_congr_right fun _ => ih _ (dec1 (by omega)) _ _ ?_
    rintro (_ | k)
    · left; simp
    · simpa using h k

section level
variable {M : Set ZFSet.{0}} (c : ℕ) (K : ∀ x, x ∈ M ↔ ∃ u : ℕ, R u.unpair.1 c ∧ I R wf u = x)

/-- evaluation of an environment made of variables, parameters and undefined entries -/
def ev (e : ℕ → Option (ℕ ⊕ M)) (x : ℕ → M) (j : ℕ) : Option M :=
  match e j with
  | none => none
  | some (.inl i) => some (x i)
  | some (.inr p) => some p

theorem bd_ev (e : ℕ → Option (ℕ ⊕ M)) (j i : ℕ) (r : ℕ → ℕ) :
    Bd (M := M) (fun v => ev e (fun k => v (r k)) j = some (v i)) := by
  unfold ev
  rcases e j with _ | (l | p)
  · simpa using Bd.false (M := M)
  · simpa using Bd.eq (M := M) (r l) i
  · exact (Bd.eqc i p).congr fun v => by simp [eq_comm]

def Mat (v : ℕ) (g : ℕ → Option M) : Prop :=
  ∀ k (m : M), g k = some m ↔ (R (look k v).unpair.1 c ∧ I R wf (look k v) = m)

def up (e : ℕ → Option (ℕ ⊕ M)) : ℕ → Option (ℕ ⊕ M)
  | 0 => some (.inl 0)
  | k+1 => match e k with
    | none => none
    | some (.inl i) => some (.inl (i+1))
    | some (.inr p) => some (.inr p)

include K in
theorem sound (f : ℕ) : ∀ e : ℕ → Option (ℕ ⊕ M), ∃ χ : (ℕ → M) → Prop, Bd χ ∧
    ∀ x v, Mat R wf c v (ev e x) → (S R wf c f v ↔ χ x) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
  intro e
  by_cases h0 : f.unpair.1 = 0
  · refine ⟨fun x => ∃ y z : M, ev e x f.unpair.2.unpair.1 = some y ∧ ev e x f.unpair.2.unpair.2 = some z ∧
      (y : ZFSet) ∈ (z : ZFSet), ?_, ?_⟩
    · exact Bd.ex (Bd.ex ((bd_ev e _ 1 (fun k => k+2)).and ((bd_ev e _ 0 (fun k => k+2)).and (Bd.mem 1 0))))
    · intro x v hv
      rw [S_eq]
      simp only [h0, true_and, zero_ne_one, false_and, not_lt_zero, or_false]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨_, (K _).2 ⟨_, h1, rfl⟩⟩, ⟨_, (K _).2 ⟨_, h2, rfl⟩⟩, (hv _ _).2 ⟨h1, rfl⟩, (hv _ _).2 ⟨h2, rfl⟩, h3⟩
      · rintro ⟨y, z, h1, h2, h3⟩
        obtain ⟨h1, e1⟩ := (hv _ _).1 h1
        obtain ⟨h2, e2⟩ := (hv _ _).1 h2
        exact ⟨h1, h2, by rwa [e1, e2]⟩
  by_cases h1 : f.unpair.1 = 1
  · obtain ⟨χ, hχ, h2⟩ := ih _ (dec1 h0) e
    obtain ⟨χ', hχ', h2'⟩ := ih _ (dec2 h0) e
    refine ⟨fun x => ¬ (χ x ∧ χ' x), (hχ.and hχ').not, fun x v hv => ?_⟩
    rw [S_eq, h2 x v hv, h2' x v hv]
    simp [h1]
  · obtain ⟨χ, hχ, h2⟩ := ih _ (dec1 h0) (up e)
    refine ⟨fun x => ∃ y, χ (cn y x), Bd.ex (φ := fun y x => χ (cn y x)) ?_, fun x v hv => ?_⟩
    · refine hχ.congr fun v => ?_
      have : cn (v 0) (fun k => v (k+1)) = v := by funext k; cases k <;> rfl
      rw [this]
    · have hlt : 1 < f.unpair.1 := by omega
      rw [S_eq]
      simp only [h0, h1, hlt, false_and, true_and, false_or]
      have hm : ∀ (s : ℕ) (y : M), R s.unpair.1 c → I R wf s = y → Mat R wf c (Nat.pair s v) (ev (up e) (cn y x)) := by
        intro s y h1 h2
        rintro (_ | k) m
        · simp only [look_zero]
          show some y = some m ↔ _
          rw [Option.some_inj, h2]
          exact ⟨fun h => ⟨h1, congrArg _ h⟩, fun h => Subtype.ext h.2⟩
        · rw [look_succ, ← hv k m]
          unfold ev up
          dsimp only
          rcases e k with _ | (l | p)
          · rfl
          · rfl
          · rfl
      constructor
      · rintro ⟨s, h3, h4⟩
        exact ⟨⟨_, (K _).2 ⟨s, h3, rfl⟩⟩, (h2 _ _ (hm s _ h3 rfl)).1 h4⟩
      · rintro ⟨y, h⟩
        obtain ⟨s, h3, h4⟩ := (K _).1 y.2
        exact ⟨s, h3, (h2 _ _ (hm s _ h3 h4)).2 h⟩

include K in
theorem sound' (s : ℕ) (hs : s.unpair.1 = c) : I R wf s ∈ definablePowerset M := by
  classical
  let e : ℕ → Option (ℕ ⊕ M)
    | 0 => some (.inl 0)
    | k+1 => if h : R (look k s.unpair.2.unpair.2).unpair.1 c then
        some (.inr ⟨I R wf (look k s.unpair.2.unpair.2), (K _).2 ⟨_, h, rfl⟩⟩) else none
  obtain ⟨χ, hχ, h⟩ := sound R wf c K s.unpair.2.unpair.1 e
  have hm : ∀ (u : ℕ) (y : M), R u.unpair.1 c → I R wf u = y →
      Mat R wf c (Nat.pair u s.unpair.2.unpair.2) (ev e (fun _ => y)) := by
    intro u y h1 h2
    rintro (_ | k) m
    · simp only [look_zero]
      show some y = some m ↔ _
      rw [Option.some_inj, h2]
      exact ⟨fun h => ⟨h1, congrArg _ h⟩, fun h => Subtype.ext h.2⟩
    · rw [look_succ]
      unfold ev
      by_cases h : R (look k s.unpair.2.unpair.2).unpair.1 c
      · simp only [e, dif_pos h, Option.some_inj, h, true_and]
        exact Subtype.ext_iff
      · simp only [e, dif_neg h, h, false_and]
        simp
  refine (hχ.ren (fun _ => 0)).toDef (ψ := fun z => χ (fun _ => z)) _ fun z => ?_
  rw [I_mem, hs]
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    exact ⟨(K _).2 ⟨u, h1, rfl⟩, (h _ _ (hm u _ h1 rfl)).1 h2⟩
  · rintro ⟨hz, h2⟩
    obtain ⟨u, h3, h4⟩ := (K _).1 hz
    exact ⟨u, h3, (h _ _ (hm u _ h3 h4)).2 h2, h4⟩

def Nm (u : ℕ) (m : M) : Prop := R u.unpair.1 c ∧ I R wf u = m

/-- the environment `v` lists names of the bound variables, of the free variable, and then the names `0, 1, …, K` -/
def Env (n K : ℕ) (v : ℕ) (xs : Fin n → M) (y : M) : Prop :=
  (∀ i : Fin n, Nm R wf c (look (n - 1 - i) v) (xs i)) ∧ Nm R wf c (look n v) y ∧ ∀ k < K, look (n + 1 + k) v = k

theorem Env.mono {n K K' v : ℕ} {xs : Fin n → M} {y : M} (h : Env R wf c n K v xs y) (hk : K' ≤ K) :
    Env R wf c n K' v xs y := ⟨h.1, h.2.1, fun k hk' => h.2.2 k (by omega)⟩

theorem Env.cons {n K v u : ℕ} {xs : Fin n → M} {y x : M} (h : Env R wf c n K v xs y) (hu : Nm R wf c u x) :
    Env R wf c (n+1) K (Nat.pair u v) (Fin.snoc xs x) y := by
  refine ⟨fun i => ?_, ?_, fun k hk => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hu
    · have : n + 1 - 1 - (i.castSucc : ℕ) = (n - 1 - i) + 1 := by simp; omega
      rw [this, look_succ, Fin.snoc_castSucc]
      exact h.1 i
  · rw [look_succ]; exact h.2.1
  · rw [show n + 1 + 1 + k = (n + 1 + k) + 1 by ring, look_succ]
    exact h.2.2 k hk

abbrev val (y : M) : (↥(Set.univ : Set M) ⊕ Fin 1) → M := Sum.elim Subtype.val (fun _ => y)

include K in
theorem term_name {n : ℕ} (t : setLanguage.Term ((↥(Set.univ : Set M) ⊕ Fin 1) ⊕ Fin n)) :
    ∃ j N : ℕ, ∀ v xs y, Env R wf c n N v xs y → Nm R wf c (look j v) (t.realize (Sum.elim (val y) xs)) := by
  rcases t with ((p | q) | i) | ⟨f, _⟩
  · obtain ⟨u, h1, h2⟩ := (K _).1 p.1.2
    refine ⟨n + 1 + u, u + 1, fun v xs y h => ?_⟩
    rw [h.2.2 u (by omega)]
    exact ⟨h1, h2⟩
  · exact ⟨n, 0, fun v xs y h => h.2.1⟩
  · exact ⟨n - 1 - i, 0, fun v xs y h => h.1 i⟩
  · exact nomatch f

theorem S_mem' {i j v : ℕ} {m m' : M} (h : Nm R wf c (look i v) m) (h' : Nm R wf c (look j v) m') :
    S R wf c (mkMem i j) v ↔ (m : ZFSet) ∈ (m' : ZFSet) := by
  rw [S_mem, h.2, h'.2]
  exact ⟨fun h => h.2.2, fun h2 => ⟨h.1, h'.1, h2⟩⟩

include K in
theorem complete (ht : ∀ x ∈ M, ∀ z ∈ x, z ∈ M) {n : ℕ}
    (ψ : setLanguage.BoundedFormula (↥(Set.univ : Set M) ⊕ Fin 1) n) :
    ∃ f N : ℕ, ∀ v xs y, Env R wf c n N v xs y → (S R wf c f v ↔ ψ.Realize (val y) xs) := by
  induction ψ with
  | falsum =>
    refine ⟨mkMem 0 0, 0, fun v xs y _ => ?_⟩
    rw [S_mem]
    exact iff_of_false (fun h => ZFSet.mem_irrefl _ h.2.2) id
  | equal t1 t2 =>
    obtain ⟨j1, N1, h1⟩ := term_name R wf c K t1
    obtain ⟨j2, N2, h2⟩ := term_name R wf c K t2
    refine ⟨mkAll (mkIff (mkMem 0 (j1+1)) (mkMem 0 (j2+1))), max N1 N2, fun v xs y h => ?_⟩
    have h1 := h1 v xs y (h.mono R wf c (le_max_left _ _))
    have h2 := h2 v xs y (h.mono R wf c (le_max_right _ _))
    rw [S_all]
    have e : ∀ s : ℕ, ∀ hs : R s.unpair.1 c, (S R wf c (mkIff (mkMem 0 (j1+1)) (mkMem 0 (j2+1))) (Nat.pair s v) ↔
        (I R wf s ∈ ((t1.realize (Sum.elim (val y) xs) : M) : ZFSet) ↔ I R wf s ∈ ((t2.realize (Sum.elim (val y) xs) : M) : ZFSet))) := by
      intro s hs
      have h0 : Nm R wf c (look 0 (Nat.pair s v)) (⟨I R wf s, (K _).2 ⟨s, hs, rfl⟩⟩ : M) := by
        rw [look_zero]; exact ⟨hs, rfl⟩
      rw [S_iff, S_mem' R wf c h0 (by rw [look_succ]; exact h1), S_mem' R wf c h0 (by rw [look_succ]; exact h2)]
    show _ ↔ t1.realize (Sum.elim (val y) xs) = t2.realize (Sum.elim (val y) xs)
    constructor
    · intro h
      refine Subtype.ext (ZFSet.ext fun z => ?_)
      constructor
      · intro hz
        obtain ⟨s, hs, rfl⟩ := (K _).1 (ht _ (t1.realize (Sum.elim (val y) xs)).2 z hz)
        exact ((e s hs).1 (h s hs)).1 hz
      · intro hz
        obtain ⟨s, hs, rfl⟩ := (K _).1 (ht _ (t2.realize (Sum.elim (val y) xs)).2 z hz)
        exact ((e s hs).1 (h s hs)).2 hz
    · intro h s hs
      rw [e s hs, h]
  | rel r ts =>
    cases r with
    | mem =>
    obtain ⟨j1, N1, h1⟩ := term_name R wf c K (ts 0)
    obtain ⟨j2, N2, h2⟩ := term_name R wf c K (ts 1)
    refine ⟨mkMem j1 j2, max N1 N2, fun v xs y h => ?_⟩
    rw [S_mem' R wf c (h1 v xs y (h.mono R wf c (le_max_left _ _))) (h2 v xs y (h.mono R wf c (le_max_right _ _)))]
    rfl
  | imp a b iha ihb =>
    obtain ⟨f1, N1, h1⟩ := iha
    obtain ⟨f2, N2, h2⟩ := ihb
    refine ⟨mkImp f1 f2, max N1 N2, fun v xs y h => ?_⟩
    rw [S_imp, h1 v xs y (h.mono R wf c (le_max_left _ _)), h2 v xs y (h.mono R wf c (le_max_right _ _))]
    rfl
  | all a ih =>
    obtain ⟨f, N, h⟩ := ih
    refine ⟨mkAll f, N, fun v xs y hv => ?_⟩
    rw [S_all, Language.BoundedFormula.realize_all]
    constructor
    · intro h2 x
      obtain ⟨s, hs⟩ := (K _).1 x.2
      exact (h _ _ _ (hv.cons R wf c (u := s) hs)).1 (h2 s hs.1)
    · intro h2 s hs
      exact (h _ _ _ (hv.cons R wf c (u := s) (x := ⟨_, (K _).2 ⟨s, hs, rfl⟩⟩) ⟨hs, rfl⟩)).2 (h2 _)

include K in
theorem complete' (ht : ∀ x ∈ M, ∀ z ∈ x, z ∈ M) {x : ZFSet.{0}} (hx : x ∈ definablePowerset M) :
    ∃ s : ℕ, s.unpair.1 = c ∧ I R wf s = x := by
  obtain ⟨S0, hd, hx⟩ := hx
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hd
  obtain ⟨f, N, h⟩ := complete R wf c K ht φ
  obtain ⟨w, hw⟩ := look_ex id N
  have hS : ∀ y : M, y ∈ S0 ↔ Language.BoundedFormula.Realize φ (val y) (default : Fin 0 → M) := by
    intro y
    have : (fun _ => y : Fin 1 → M) ∈ {x : Fin 1 → M | x 0 ∈ S0} ↔
        (fun _ => y : Fin 1 → M) ∈ {v : Fin 1 → M | φ.Realize (Sum.elim Subtype.val v)} := by rw [hφ]
    refine this.trans ?_
    show Language.BoundedFormula.Realize φ (val y) _ ↔ _
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  have hE : ∀ (u : ℕ) (y : M), Nm R wf c u y → Env R wf c 0 N (Nat.pair u w) default y := by
    intro u y hu
    refine ⟨fun i => i.elim0, by rwa [look_zero], fun k hk => ?_⟩
    rw [show 0 + 1 + k = k + 1 by ring, look_succ]
    exact hw k hk
  refine ⟨Nat.pair c (Nat.pair f w), by simp, ?_⟩
  ext z
  rw [I_mem, hx]
  simp only [Nat.unpair_pair]
  constructor
  · rintro ⟨u, h1, h2, rfl⟩
    have hu : Nm R wf c u (⟨_, (K _).2 ⟨u, h1, rfl⟩⟩ : M) := ⟨h1, rfl⟩
    exact ⟨_, (hS _).2 ((h _ _ _ (hE u _ hu)).1 h2)⟩
  · rintro ⟨hz, h2⟩
    obtain ⟨u, hu⟩ := (K _).1 hz
    exact ⟨u, hu.1, (h _ _ _ (hE u ⟨z, hz⟩ hu)).2 ((hS _).1 h2), hu.2⟩

end level

variable (Fld : Set ℕ) (o : ℕ → Ordinal.{0}) (h1 : ∀ b ∈ Fld, ∀ γ, γ < o b ↔ ∃ c, R c b ∧ o c = γ)
  (h2 : ∀ c b, R c b → c ∈ Fld)

include h1 h2 in
theorem levels (b : ℕ) : b ∈ Fld → ∀ x, x ∈ Le (o b) ↔ ∃ u : ℕ, R u.unpair.1 b ∧ I R wf u = x := by
  induction b using wf.induction with
  | _ b ih =>
  intro hb x
  rw [mem_Le]
  constructor
  · rintro ⟨γ, hγ, hx⟩
    obtain ⟨c, hc, rfl⟩ := (h1 b hb γ).1 hγ
    obtain ⟨s, rfl, h⟩ := complete' R wf c (ih c hc (h2 _ _ hc)) (fun x hx z hz => Le_trans hx hz) hx
    exact ⟨s, hc, h⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, (h1 b hb _).2 ⟨_, hu, rfl⟩, sound' R wf _ (ih _ hu (h2 _ _ hu)) u rfl⟩

end names
end MS

namespace MS
open FirstOrder OMA.S_mo_421544_c2

/-! ### The coding of the hierarchy by one real of `L_β`, and the diagonal real -/

section final
variable (R : ℕ → ℕ → Prop)

def Inn (Y : Set ℕ) (d u s : ℕ) : Prop :=
  (s.unpair.1 = d ∧ Nat.pair d (Nat.pair s.unpair.2.unpair.1 (Nat.pair u s.unpair.2.unpair.2)) ∈ Y) ∨
    (R s.unpair.1 d ∧ Nat.pair d (Nat.pair (mkMem 0 1) (Nat.pair u (Nat.pair s 0))) ∈ Y)

def Phi1m (b x y : ℕ) (Y : Set ℕ) : Prop :=
  R x.unpair.1 b ∧ R y.unpair.1 b ∧ ∃ s d : ℕ, R s.unpair.1 y.unpair.1 ∧
    Nat.pair y.unpair.1 (Nat.pair y.unpair.2.unpair.1 (Nat.pair s y.unpair.2.unpair.2)) ∈ Y ∧ R d b ∧
    (R x.unpair.1 d ∨ x.unpair.1 = d) ∧ (R s.unpair.1 d ∨ s.unpair.1 = d) ∧
    ∀ u : ℕ, R u.unpair.1 d → (Inn R Y d u x ↔ Inn R Y d u s)

def Phi1 (t : ℕ) (Y : Set ℕ) : Prop :=
  (t.unpair.2.unpair.1.unpair.1 = 0 ∧
    Phi1m R t.unpair.1 (look t.unpair.2.unpair.1.unpair.2.unpair.1 t.unpair.2.unpair.2)
      (look t.unpair.2.unpair.1.unpair.2.unpair.2 t.unpair.2.unpair.2) Y) ∨
  (t.unpair.2.unpair.1.unpair.1 = 1 ∧
    ¬ (Nat.pair t.unpair.1 (Nat.pair t.unpair.2.unpair.1.unpair.2.unpair.1 t.unpair.2.unpair.2) ∈ Y ∧
      Nat.pair t.unpair.1 (Nat.pair t.unpair.2.unpair.1.unpair.2.unpair.2 t.unpair.2.unpair.2) ∈ Y)) ∨
  (1 < t.unpair.2.unpair.1.unpair.1 ∧ ∃ s : ℕ, R s.unpair.1 t.unpair.1 ∧
    Nat.pair t.unpair.1 (Nat.pair t.unpair.2.unpair.1.unpair.2.unpair.1 (Nat.pair s t.unpair.2.unpair.2)) ∈ Y)

def lt1 (a b : ℕ) : Prop := R a.unpair.1 b.unpair.1 ∨ (a.unpair.1 = b.unpair.1 ∧ a.unpair.2.unpair.1 < b.unpair.2.unpair.1)

variable (wf : WellFounded R)

def SF : Set ℕ := {t | S R wf t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2}
def NF : Set ℕ := {t | I R wf t.unpair.2 = numeral t.unpair.1}

theorem mem_SF {b f v : ℕ} : Nat.pair b (Nat.pair f v) ∈ SF R wf ↔ S R wf b f v := by
  simp [SF]
theorem mem_NF {n u : ℕ} : Nat.pair n u ∈ NF R wf ↔ I R wf u = numeral n := by
  simp [NF]

theorem I_mem' {u s : ℕ} (hu : R u.unpair.1 s.unpair.1) : I R wf u ∈ I R wf s ↔
    S R wf s.unpair.1 s.unpair.2.unpair.1 (Nat.pair u s.unpair.2.unpair.2) := by
  rw [I_mem]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    refine (S_inv R wf _ _ _ _ ?_).1 h2
    rintro (_ | k)
    · right; simpa using ⟨h1, hu, h3⟩
    · left; simp
  · intro h; exact ⟨u, hu, h, rfl⟩

theorem Inn_SF {d u s : ℕ} (hu : R u.unpair.1 d) (hs : R s.unpair.1 d ∨ s.unpair.1 = d) :
    Inn R (SF R wf) d u s ↔ I R wf u ∈ I R wf s := by
  rw [Inn, mem_SF, mem_SF]
  rcases hs with hs | rfl
  · have : s.unpair.1 ≠ d := by
      rintro h; rw [h] at hs; exact wf.irrefl.irrefl _ hs
    rw [S_mem]
    simp only [this, false_and, false_or, hs, true_and, look_zero]
    rw [show look 1 (Nat.pair u (Nat.pair s 0)) = s by rw [show (1:ℕ) = 0 + 1 from rfl, look_succ, look_zero] ]
    simp [hu, hs]
  · have : ¬ R s.unpair.1 s.unpair.1 := wf.irrefl.irrefl _
    rw [I_mem' R wf hu]
    simp [this]

variable (tr : ∀ a b c, R a b → R b c → R a c) (tot : ∀ a b x y, R a x → R b y → R a b ∨ a = b ∨ R b a)

include tr tot in
theorem Phi1m_SF (b x y : ℕ) : Phi1m R b x y (SF R wf) ↔
    (R x.unpair.1 b ∧ R y.unpair.1 b ∧ I R wf x ∈ I R wf y) := by
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  constructor
  · rintro ⟨s, d, h1, h2, h3, h4, h5, h6⟩
    rw [mem_SF, ← I_mem' R wf h1] at h2
    have : I R wf x = I R wf s := by
      have aux : ∀ p, (R p.unpair.1 d ∨ p.unpair.1 = d) → ∀ z ∈ I R wf p, ∃ u : ℕ, R u.unpair.1 d ∧ I R wf u = z := by
        intro p hp z hz
        obtain ⟨u, h7, _, h8⟩ := (I_mem R wf).1 hz
        rcases hp with hp | hp
        · exact ⟨u, tr _ _ _ h7 hp, h8⟩
        · exact ⟨u, hp ▸ h7, h8⟩
      ext z
      constructor
      · intro hz
        obtain ⟨u, h7, rfl⟩ := aux x h4 z hz
        have := h6 u h7
        rw [Inn_SF R wf h7 h4, Inn_SF R wf h7 h5] at this
        exact this.1 hz
      · intro hz
        obtain ⟨u, h7, rfl⟩ := aux s h5 z hz
        have := h6 u h7
        rw [Inn_SF R wf h7 h4, Inn_SF R wf h7 h5] at this
        exact this.2 hz
    rwa [this]
  · intro h
    obtain ⟨s, h1, h2, h3⟩ := (I_mem R wf).1 h
    have hd : ∃ d, R d b ∧ (R x.unpair.1 d ∨ x.unpair.1 = d) ∧ (R s.unpair.1 d ∨ s.unpair.1 = d) := by
      rcases tot _ _ _ _ hx hy with h4 | h4 | h4
      · exact ⟨_, hy, .inl h4, .inl h1⟩
      · exact ⟨_, hy, .inr h4, .inl h1⟩
      · exact ⟨_, hx, .inr rfl, .inl (tr _ _ _ h1 h4)⟩
    obtain ⟨d, h4, h5, h6⟩ := hd
    refine ⟨s, d, h1, (mem_SF R wf).2 h2, h4, h5, h6, fun u hu => ?_⟩
    rw [Inn_SF R wf hu h5, Inn_SF R wf hu h6, h3]

include tr tot in
theorem SF_eq (t : ℕ) : t ∈ SF R wf ↔ Phi1 R t (SF R wf) := by
  show S R wf _ _ _ ↔ _
  rw [S_eq, Phi1, Phi1m_SF R wf tr tot]
  simp only [mem_SF]

theorem Inn_loc {Y Y' : Set ℕ} {d : ℕ} (h : ∀ m, m.unpair.1 = d → (m ∈ Y ↔ m ∈ Y')) (u s : ℕ) :
    Inn R Y d u s ↔ Inn R Y' d u s := by
  rw [Inn, Inn, h _ (by simp), h _ (by simp)]

theorem Phi1_loc (n : ℕ) (Y Y' : Set ℕ) (h : ∀ m, lt1 R m n → (m ∈ Y ↔ m ∈ Y')) : Phi1 R n Y ↔ Phi1 R n Y' := by
  have hl : ∀ d, R d n.unpair.1 → ∀ m : ℕ, m.unpair.1 = d → (m ∈ Y ↔ m ∈ Y') := by
    rintro d hd m rfl
    exact h m (.inl hd)
  have hl2 : ∀ g v, g < n.unpair.2.unpair.1 → (Nat.pair n.unpair.1 (Nat.pair g v) ∈ Y ↔ Nat.pair n.unpair.1 (Nat.pair g v) ∈ Y') := by
    intro g v hg
    exact h _ (.inr (by simpa using hg))
  unfold Phi1 Phi1m
  refine or_congr (and_congr_right fun h0 => and_congr_right fun hx => and_congr_right fun hy => exists_congr fun s =>
    exists_congr fun d => and_congr_right fun hs => and_congr ?_ (and_congr_right fun hd => and_congr_right fun _ =>
      and_congr_right fun _ => forall_congr' fun u => imp_congr_right fun hu => ?_)) (or_congr (and_congr_right fun h1 => ?_)
      (and_congr_right fun h1 => exists_congr fun s => and_congr_right fun hs => ?_))
  · exact hl _ hy _ (by simp)
  · rw [Inn_loc R (hl d hd), Inn_loc R (hl d hd)]
  · rw [hl2 _ _ (dec1 (by omega)), hl2 _ _ (dec2 (by omega))]
  · exact hl2 _ _ (dec1 (by omega))

include wf in
theorem lt1_wf : WellFounded (lt1 R) := by
  have h := InvImage.wf (fun a : ℕ => (a.unpair.1, a.unpair.2.unpair.1)) (wf.prod_lex Nat.lt_wfRel.wf)
  refine Subrelation.wf (r := InvImage (Prod.Lex R (· < ·)) (fun a : ℕ => (a.unpair.1, a.unpair.2.unpair.1))) ?_ h
  intro a b hab
  exact Prod.lex_def.2 hab

include tr in
theorem lt1_tr (a b c : ℕ) (h : lt1 R a b) (k : lt1 R b c) : lt1 R a c := by
  rcases h with h | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩
  · exact .inl (tr _ _ _ h k)
  · exact .inl (k ▸ h)
  · exact .inl (h ▸ k)
  · exact .inr ⟨h.trans k, h'.trans k'⟩

def Phi2 (B : Set ℕ) (t : ℕ) (Y : Set ℕ) : Prop :=
  (∀ w : ℕ, R w.unpair.1 t.unpair.2.unpair.1 → (Nat.pair t.unpair.2.unpair.1 (Nat.pair t.unpair.2.unpair.2.unpair.1
      (Nat.pair w t.unpair.2.unpair.2.unpair.2)) ∈ B ↔ ∃ m, m < t.unpair.1 ∧ Nat.pair m w ∈ Y)) ∧
  ∀ m, m < t.unpair.1 → ∃ w : ℕ, R w.unpair.1 t.unpair.2.unpair.1 ∧ Nat.pair m w ∈ Y ∧
    Nat.pair t.unpair.2.unpair.1 (Nat.pair t.unpair.2.unpair.2.unpair.1 (Nat.pair w t.unpair.2.unpair.2.unpair.2)) ∈ B

theorem NF_eq (t : ℕ) : t ∈ NF R wf ↔ Phi2 R (SF R wf) t (NF R wf) := by
  show I R wf _ = numeral _ ↔ _
  unfold Phi2
  simp only [mem_SF, mem_NF]
  generalize t.unpair.1 = n
  generalize t.unpair.2 = u
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun m hm => ?_⟩
    · rw [← I_mem' R wf hw, h, mem_num]
    · have h2 : numeral m ∈ I R wf u := by rw [h]; exact num_mem_num.2 hm
      obtain ⟨w, h3, h4, h5⟩ := (I_mem R wf).1 h2
      exact ⟨w, h3, h5, h4⟩
  · rintro ⟨h1, h2⟩
    ext z
    rw [mem_num]
    constructor
    · intro hz
      obtain ⟨w, h3, h4, rfl⟩ := (I_mem R wf).1 hz
      exact (h1 w h3).1 h4
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨w, h3, h4, h5⟩ := h2 m hm
      exact (I_mem R wf).2 ⟨w, h3, h5, h4⟩

theorem Phi2_loc (B : Set ℕ) (n : ℕ) (Y Y' : Set ℕ) (h : ∀ m : ℕ, m.unpair.1 < n.unpair.1 → (m ∈ Y ↔ m ∈ Y')) :
    Phi2 R B n Y ↔ Phi2 R B n Y' := by
  have h' : ∀ m w, m < n.unpair.1 → (Nat.pair m w ∈ Y ↔ Nat.pair m w ∈ Y') := fun m w hm => h _ (by simpa using hm)
  unfold Phi2
  refine and_congr (forall_congr' fun w => imp_congr_right fun _ => iff_congr Iff.rfl (exists_congr fun m =>
    and_congr_right fun hm => h' _ _ hm)) (forall_congr' fun m => imp_congr_right fun hm => exists_congr fun w =>
      and_congr_right fun _ => and_congr (h' _ _ hm) Iff.rfl)

variable {β : Ordinal.{0}} {hβ : Ordinal.omega0 < β} (hg : ∀ x ∈ Le (β + 1), x ⊆ ZFSet.omega → x ∈ Le β)
  (hR : D hβ (fun n _ => R n.unpair.1 n.unpair.2))

include hg hR in
theorem Phi1_D : D hβ (fun t Y => Phi1 R t Y) := by
  unfold Phi1 Phi1m Inn
  repeat' first
    | with_reducible apply D.and
    | with_reducible apply D.or
    | with_reducible apply D.iff
    | with_reducible apply D.ex
    | with_reducible apply D.all
    | with_reducible apply D.not
    | with_reducible apply D.imp
    | with_reducible apply D.eq
    | with_reducible apply D.lt
    | with_reducible apply D.memY
    | with_reducible refine D.pairfun (φ := R) ?_ ?_ hR
    | with_reducible exact Gr.id
    | with_reducible exact Gr.const _
    | with_reducible apply Gr.fst
    | with_reducible apply Gr.snd
    | with_reducible apply Gr.pair
    | with_reducible apply Gr.look hg

include hg hR in
theorem Phi2_D {B : Set ℕ} (hB : re B ∈ Le β) : D hβ (fun t Y => Phi2 R B t Y) := by
  unfold Phi2
  repeat' first
    | with_reducible apply D.and
    | with_reducible apply D.or
    | with_reducible apply D.iff
    | with_reducible apply D.ex
    | with_reducible apply D.all
    | with_reducible apply D.not
    | with_reducible apply D.imp
    | with_reducible apply D.eq
    | with_reducible apply D.lt
    | with_reducible apply D.memY
    | with_reducible apply D.memA hB
    | with_reducible refine D.pairfun (φ := R) ?_ ?_ hR
    | with_reducible exact Gr.id
    | with_reducible exact Gr.const _
    | with_reducible apply Gr.fst
    | with_reducible apply Gr.snd
    | with_reducible apply Gr.pair
    | with_reducible apply Gr.look hg

include tr tot hg hR in
theorem SF_mem : re (SF R wf) ∈ Le β := by
  refine recP (hβ := hβ) hg (lt1 R) (lt1_wf R wf) (lt1_tr R tr) ?_ (Phi1 R) (Phi1_D R hg hR) (Phi1_loc R) _
    (SF_eq R wf tr tot)
  unfold lt1
  exact (D.pairfun (φ := R) Gr.id.fst.fst Gr.id.snd.fst hR).or ((D.eq Gr.id.fst.fst Gr.id.snd.fst).and
    (D.lt Gr.id.fst.snd.fst Gr.id.snd.snd.fst))

include tr tot hg hR in
theorem NF_mem : re (NF R wf) ∈ Le β := by
  refine recP (hβ := hβ) hg (fun a b => a.unpair.1 < b.unpair.1) (InvImage.wf _ Nat.lt_wfRel.wf)
    (fun a b c => Nat.lt_trans) (D.lt Gr.id.fst.fst Gr.id.snd.fst) (Phi2 R (SF R wf))
    (Phi2_D R hg hR (SF_mem R wf tr tot hg hR)) (Phi2_loc R _) _ (NF_eq R wf)

def Dg : Set ℕ := {s | ¬ ∃ w : ℕ, R w.unpair.1 s.unpair.1 ∧ Nat.pair s w ∈ NF R wf ∧
    Nat.pair s.unpair.1 (Nat.pair s.unpair.2.unpair.1 (Nat.pair w s.unpair.2.unpair.2)) ∈ SF R wf}

theorem mem_Dg (s : ℕ) : s ∈ Dg R wf ↔ numeral s ∉ I R wf s := by
  show ¬ _ ↔ _
  rw [I_mem]
  simp only [mem_NF, mem_SF]
  refine not_congr (exists_congr fun w => and_congr_right fun _ => and_comm)

include tr tot hg hR in
theorem Dg_mem : re (Dg R wf) ∈ Le β := by
  refine compr (hβ := hβ) hg (φ := fun s _ => ¬ ∃ w : ℕ, R w.unpair.1 s.unpair.1 ∧ Nat.pair s w ∈ NF R wf ∧
    Nat.pair s.unpair.1 (Nat.pair s.unpair.2.unpair.1 (Nat.pair w s.unpair.2.unpair.2)) ∈ SF R wf) ?_ (re_empty (hβ := hβ))
  refine (D.ex ?_).not
  exact (D.pairfun (φ := R) Gr.id.snd.fst Gr.id.fst.fst hR).and ((D.memA (NF_mem R wf tr tot hg hR) (Gr.id.fst.pair Gr.id.snd)).and
    (D.memA (SF_mem R wf tr tot hg hR) (Gr.id.fst.fst.pair (Gr.id.fst.snd.fst.pair (Gr.id.snd.pair Gr.id.fst.snd.snd)))))

end final

theorem gap_gt {β : Ordinal.{0}} (hg : ∀ x ∈ Le (β + 1), x ⊆ ZFSet.omega → x ∈ Le β) : Ordinal.omega0 < β := by
  by_contra h
  rcases (not_lt.1 h).eq_or_lt with rfl | h
  · have h1 := hg _ (om_Le (β := Ordinal.omega0 + 1) (by simp)) (fun _ h => h)
    obtain ⟨γ, hγ, h2⟩ := mem_Le.1 h1
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hγ
    exact num_not_Le n (sub_of_def h2 (mem_omega.2 ⟨n, rfl⟩))
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 h
    refine num_not_Le n (hg _ (num_Le n) fun z hz => ?_)
    obtain ⟨m, _, rfl⟩ := mem_num.1 hz
    exact mem_omega.2 ⟨m, rfl⟩

end MS

theorem OMA.solution : type_of% @OMA.S_mo_421544_c2.main := by
  classical
  intro β hgap X hX hXo wo
  by_contra hlt
  have hlt := not_lt.1 hlt
  have hg : ∀ x ∈ MS.Le (β + 1), x ⊆ ZFSet.omega → x ∈ MS.Le β := by
    intro x h1 h2
    by_contra h3
    have : x ∈ (∅ : Set ZFSet.{0}) := hgap ▸ (⟨⟨h1, h3⟩, h2⟩ : x ∈ (MS.Le (β+1) \ MS.Le β) ∩ {x | x ⊆ ZFSet.omega})
    exact this
  have hβ := MS.gap_gt hg
  let Fld : Set ℕ := OMA.S_mo_421544_c2.codedField X
  let r := OMA.S_mo_421544_c2.codedRel X
  let R : ℕ → ℕ → Prop := fun m n => m ≠ n ∧ Nat.pair m n ∈ {k | OMA.S_mo_421544_c2.numeral k ∈ X}
  have hA : MS.re {k | OMA.S_mo_421544_c2.numeral k ∈ X} ∈ MS.Le β := by rw [← MS.eq_re hXo]; exact hX
  have fl : ∀ {m n}, R m n → m ∈ Fld := fun {m n} h => ⟨n, .inr h.2⟩
  have fr : ∀ {m n}, R m n → n ∈ Fld := fun {m n} h => ⟨m, .inl h.2⟩
  have rR : ∀ a b : Fld, r a b ↔ R a b := fun a b => and_congr (not_congr Subtype.ext_iff) Iff.rfl
  let o : ℕ → Ordinal.{0} := fun b => if h : b ∈ Fld then Ordinal.typein r ⟨b, h⟩ else 0
  have ho : ∀ b : Fld, o b = Ordinal.typein r b := fun b => dif_pos b.2
  have ho2 : ∀ a b : Fld, R a b ↔ o a < o b := fun a b => by
    rw [ho, ho, Ordinal.typein_lt_typein, rR]
  have wf : WellFounded R := by
    have h1 : ∀ x : Fld, Acc R x := by
      intro x
      induction x using wo.wf.induction with
      | _ x ih =>
      exact Acc.intro _ fun m hm => ih ⟨m, fl hm⟩ ((rR _ _).2 hm)
    exact ⟨fun n => Acc.intro _ fun m hm => h1 ⟨m, fl hm⟩⟩
  have tr : ∀ a b c, R a b → R b c → R a c := by
    intro a b c h k
    have h' := (ho2 ⟨a, fl h⟩ ⟨b, fr h⟩).1 h
    have k' := (ho2 ⟨b, fl k⟩ ⟨c, fr k⟩).1 k
    exact (ho2 ⟨a, fl h⟩ ⟨c, fr k⟩).2 (h'.trans k')
  have tot : ∀ a b x y, R a x → R b y → R a b ∨ a = b ∨ R b a := by
    intro a b x y h k
    rcases lt_trichotomy (o a) (o b) with h1 | h1 | h1
    · exact .inl ((ho2 ⟨a, fl h⟩ ⟨b, fl k⟩).2 h1)
    · right; left
      have h2 : Ordinal.typein r ⟨a, fl h⟩ = Ordinal.typein r ⟨b, fl k⟩ := by
        rw [← ho, ← ho]; exact h1
      exact congrArg Subtype.val (Ordinal.typein_injective r h2)
    · exact .inr (.inr ((ho2 ⟨b, fl k⟩ ⟨a, fl h⟩).2 h1))
  have h1 : ∀ b ∈ Fld, ∀ γ, γ < o b ↔ ∃ c, R c b ∧ o c = γ := by
    intro b hb γ
    constructor
    · intro h
      have h3 : γ < Ordinal.type r := h.trans (by rw [ho ⟨b, hb⟩]; exact Ordinal.typein_lt_type r _)
      obtain ⟨c, hc⟩ := Ordinal.typein_surj r h3
      refine ⟨c, (ho2 c ⟨b, hb⟩).2 ?_, (ho c).trans hc⟩
      rw [ho c, hc]; exact h
    · rintro ⟨c, hc, rfl⟩
      exact (ho2 ⟨c, fl hc⟩ ⟨b, hb⟩).1 hc
  have hR : MS.D hβ (fun n _ => R n.unpair.1 n.unpair.2) :=
    ((MS.D.eq MS.Gr.id.fst MS.Gr.id.snd).not).and (MS.D.memA hA (MS.Gr.id.fst.pair MS.Gr.id.snd))
  have hD := MS.Dg_mem R wf tr tot hg hR
  obtain ⟨γ, hγ, hD⟩ := MS.mem_Le.1 hD
  obtain ⟨c, hc⟩ := Ordinal.typein_surj r (hγ.trans_le hlt)
  rw [← hc, ← ho c] at hD
  obtain ⟨s, _, hs⟩ := MS.complete' R wf c (MS.levels R wf Fld o h1 (fun _ _ h => fl h) c c.2)
    (fun x hx z hz => MS.Le_trans hx hz) hD
  have h2 := MS.mem_Dg R wf s
  rw [hs, MS.num_mem_re] at h2
  tauto

